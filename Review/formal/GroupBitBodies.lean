import Review.formal.GroupBitSpace

/-!
Fixed finite control tables for binary multiplication, Euclidean division,
and the base-four integer square root. All loops consume the input tape in
order of decreasing significance. The square root reads a pair (low,high).
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false

variable {w k x : ℕ}

def binary (k x : ℕ) : Tape Digit k := (Word.digits k x).map (fun a => (a,false))
def quaternary : (k : ℕ) → ℕ → Tape Digit k
  | 0, _ => .nil
  | k+1,x => .cons (Word.low x,Word.low (x/2)) (quaternary k (x/4))

def load (w x y z : ℕ) : File w :=
  ⟨fun i => match i with
    | .a => Word.digits w x
    | .b => Word.digits w y
    | .c => Word.digits w z
    | _ => Tape.fill false w, false⟩

def double (dst src : Reg) (u : Input) : Sweep := ⟨.shift,u,dst,src,src⟩
def plus (dst l r : Reg) : Sweep := ⟨.add,.bit false,dst,l,r⟩
def minus (dst l r : Reg) : Sweep := ⟨.sub,.bit false,dst,l,r⟩
def choose (dst l r : Reg) : Sweep := ⟨.select,.saved,dst,l,r⟩

/-- Registers a, b hold the growing product and multiplicand. -/
def times : Body := fun d =>
  [double .a .a (.bit false)] ++ if d.1 then [plus .a .a .b] else []

/-- Registers a, b, c hold the growing quotient, remainder and divisor. -/
def divide : Body := fun d =>
  [double .b .b (.bit d.1), minus .t .b .c, choose .b .b .t, double .a .a .flipped]

/-- Registers a, b, c hold the input prefix, partial root and its square.
The comparison writes a disposable subtraction result into d. -/
def root : Body := fun u =>
  [double .a .a (.bit u.2), double .a .a (.bit u.1),
   double .c .c (.bit false), double .c .c (.bit false),
   double .t .b (.bit false), double .t .t (.bit true),
   plus .t .t .c, minus .d .a .t, choose .c .c .t, double .b .b .flipped]

theorem times_short : Short times := by
  rintro ⟨(_|_),_⟩ <;> decide +revert

theorem divide_short : Short divide := fun _ => show 4 ≤ 10 by decide

theorem root_short : Short root := fun _ => le_rfl

def shifted (x : Word w) (c : Bool) := (Gate.shift.run c x x).word
def added (x y : Word w) := (Gate.add.run false x y).word
def diff (x y : Word w) := Gate.sub.run false x y

theorem shifted_read (x : Word w) (c : Bool) (h : 2*x.read+c.toNat < 2^w) :
    (shifted x c).read = 2*x.read+c.toNat := (Gate.shift_exact c x x h).1

theorem added_read (x y : Word w) (h : x.read+y.read < 2^w) :
    (added x y).read = x.read+y.read := (Gate.add_exact false x y h).1

theorem diff_borrow (x y : Word w) : (diff x y).flag = decide (x.read < y.read) :=
  Gate.borrow false x y

theorem diff_read (x y : Word w) (h : y.read ≤ x.read) :
    (diff x y).word.read = x.read-y.read := (Gate.sub_exact false x y h).1

theorem times_register (s : File w) (u : Digit) :
    let v := shifted (s.reg .a) false
    let f := code (times u) s
    f.reg .a = (if u.1 then added v (s.reg .b) else v) ∧
      f.reg .b = s.reg .b := by
  rcases u with ⟨(_|_),_⟩ <;> exact ⟨rfl,rfl⟩

theorem divide_register (s : File w) (u : Digit) :
    let v := shifted (s.reg .b) u.1
    let e := diff v (s.reg .c)
    let f := code (divide u) s
    f.reg .a = shifted (s.reg .a) (!e.flag) ∧
      f.reg .b = (if e.flag then v else e.word) ∧ f.reg .c = s.reg .c := by
  let v := shifted (s.reg .b) u.1
  let e := diff v (s.reg .c)
  let t := Gate.select.run e.flag v e.word
  have h : (code (divide u) s).reg .a = shifted (s.reg .a) (!t.flag) ∧
      (code (divide u) s).reg .b = t.word ∧ (code (divide u) s).reg .c = s.reg .c :=
    ⟨rfl,rfl,rfl⟩
  rw [show t = ⟨if e.flag then v else e.word,e.flag⟩ from Gate.select_exact ..] at h
  exact h

theorem root_register (s : File w) (u : Digit) :
    let x := shifted (shifted (s.reg .a) u.2) u.1
    let high := shifted (shifted (s.reg .b) false) true
    let square := shifted (shifted (s.reg .c) false) false
    let trial := added high square
    let e := diff x trial
    let f := code (root u) s
    f.reg .a = x ∧ f.reg .b = shifted (s.reg .b) (!e.flag) ∧
      f.reg .c = (if e.flag then square else trial) := by
  let x := shifted (shifted (s.reg .a) u.2) u.1
  let high := shifted (shifted (s.reg .b) false) true
  let square := shifted (shifted (s.reg .c) false) false
  let trial := added high square
  let e := diff x trial
  let t := Gate.select.run e.flag square trial
  have h : (code (root u) s).reg .a = x ∧
      (code (root u) s).reg .b = shifted (s.reg .b) (!t.flag) ∧
      (code (root u) s).reg .c = t.word := ⟨rfl,rfl,rfl⟩
  rw [show t = ⟨if e.flag then square else trial,e.flag⟩ from Gate.select_exact ..] at h
  exact h

end ECDLP.GroupReduction.BitMachine

