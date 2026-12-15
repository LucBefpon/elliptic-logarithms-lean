import Review.formal.GroupBitSchedule

/-!
An injective binary encoding of complete machine states with end markers
on every variable-length sequence. The encoding witnesses physical size.
The transition function uses the stacks directly.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false

structure Wire (A : Type) where
  bits : A → List Bool
  split : ∀ {a b : A} {x y : List Bool}, bits a ++ x = bits b ++ y → a=b ∧ x=y

namespace Wire
variable {A B : Type}

theorem injective (p : Wire A) {a b : A} (e : p.bits a = p.bits b) : a=b :=
  (p.split (x:=[]) (y:=[]) (congrArg (· ++ []) e)).1

def bit : Wire Bool where
  bits x := [x]
  split e := List.cons.inj e

def via (p : Wire B) (f : A → B) (inj : Function.Injective f) : Wire A where
  bits a := p.bits (f a)
  split e := ⟨inj (p.split e).1, (p.split e).2⟩

def pair (p : Wire A) (q : Wire B) : Wire (A × B) where
  bits a := p.bits a.1 ++ q.bits a.2
  split := by
    intro a b x y eq
    rw [List.append_assoc,List.append_assoc] at eq
    obtain ⟨l,e⟩ := p.split eq
    obtain ⟨r,s⟩ := q.split e
    exact ⟨Prod.ext l r,s⟩

def entries (p : Wire A) : List A → List Bool
  | [] => [false]
  | a::xs => true :: (p.bits a ++ p.entries xs)

def list (p : Wire A) : Wire (List A) where
  bits := p.entries
  split := by
    intro a b x y eq
    induction a generalizing b with
    | nil =>
      cases b <;> simp_all [entries]
    | cons c a ih =>
      cases b with
      | nil => simp [entries] at eq
      | cons d b =>
        simp only [entries,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at eq
        obtain ⟨h,r⟩ := p.split eq
        obtain ⟨g,z⟩ := ih r
        exact ⟨congrArg₂ List.cons h g,z⟩

theorem list_length {k : ℕ} (p : Wire A) (h : ∀ a, (p.bits a).length=k) (xs : List A) :
    (p.list.bits xs).length = (k+1)*xs.length+1 := by
  change (p.entries xs).length = _
  induction xs with
  | nil => simp [entries]
  | cons a xs ih => rw [entries,List.length_cons,List.length_append,List.length_cons,h,ih,Nat.mul_succ]; omega

def two := pair bit bit
def three := pair bit two

def regKey : Reg → Bool × Bool × Bool
  | .a => (false,false,false)
  | .b => (false,false,true)
  | .c => (false,true,false)
  | .d => (false,true,true)
  | .t => (true,false,false)

def gateKey : Gate → Bool × Bool × Bool
  | .add => (false,false,false)
  | .sub => (false,false,true)
  | .shift => (false,true,false)
  | .copy => (false,true,true)
  | .select => (true,false,false)
  | .clear => (true,false,true)
  | .complement => (true,true,false)
  | .any => (true,true,true)

def inputKey : Input → Bool × Bool
  | .bit x => (false,x)
  | .saved => (true,false)
  | .flipped => (true,true)

def reg : Wire Reg := three.via regKey (by intro x y; cases x <;> cases y <;> simp [regKey])
def gate : Wire Gate := three.via gateKey (by intro x y; cases x <;> cases y <;> simp [gateKey])
def input : Wire Input := two.via inputKey (by intro x y; cases x <;> cases y <;> simp [inputKey])

def sweep : Wire Sweep :=
  (gate.pair (input.pair (reg.pair (reg.pair reg)))).via
    (fun i => (i.gate,i.init,i.dst,i.left,i.right))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩; simp)

def row : Wire Row :=
  (two.pair three).via (fun x => ((x .a,x .b),x .c,x .d,x .t))
    (by
      intro x y e
      simp only [Prod.mk.injEq] at e
      funext j
      cases j <;> simp_all)

def blank : Sweep := ⟨.clear,.bit false,.a,.a,.a⟩
def modeKey : Mode → (Bool × Bool) × Sweep
  | .dispatch => ((false,false),blank)
  | .back => ((false,true),blank)
  | .forward i => ((true,false),i)

def mode : Wire Mode :=
  (two.pair sweep).via modeKey (by intro x y; cases x <;> cases y <;> simp [modeKey])

def machine : Wire Machine :=
  (mode.pair (two.list.pair (sweep.list.pair (row.list.pair (row.list.pair bit))))).via
    (fun s => (s.mode,s.input,s.todo,s.left,s.right,s.flag))
    (by rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩; simp)

theorem size (s : Machine) : (machine.bits s).length =
    21 + 3*s.input.length + 15*s.todo.length + 6*(s.left.length+s.right.length) := by
  change (mode.bits s.mode ++ (two.list.bits s.input ++ (sweep.list.bits s.todo ++
    (row.list.bits s.left ++ (row.list.bits s.right ++ bit.bits s.flag))))).length = _
  simp only [List.length_append,list_length (k:=2) two (fun _ => rfl),
    list_length (k:=14) sweep (fun _ => rfl),list_length (k:=5) row (fun _ => rfl)]
  rw [show (mode.bits s.mode).length=16 from rfl,show (bit.bits s.flag).length=1 from rfl]
  omega

end Wire

namespace Machine
variable {w k : ℕ} {p : Body}

def space (k w : ℕ) := 171+3*k+6*w

theorem live {s : Machine} (h : Shape k w s) : (Wire.machine.bits s).length ≤ space k w := by
  rw [Wire.size,h.rows,space]
  have := h.pending
  have := h.program
  omega

/-- All computation prefixes, including any padding after termination. -/
theorem live_bound (short : Short p) (s : Packed w) (x : Tape Digit k) (t : ℕ) :
    (Wire.machine.bits (run p t (start s x))).length ≤ space k w :=
  live ((start_shape s x).run short t)

end Machine
end ECDLP.GroupReduction.BitMachine

