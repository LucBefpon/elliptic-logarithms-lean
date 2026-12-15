import Review.formal.GroupBitGate

/-!
Five finite registers synchronized by a common head. Sweep names a
fixed cell function, two source registers, one destination and an
initial carry. Read and write registers may coincide. The physical
representation stores five bits per column, plus a Boolean flag.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false

inductive Reg where
  | a | b | c | d | t
  deriving DecidableEq, Repr

inductive Input where
  | bit (value : Bool)
  | saved
  | flipped
  deriving DecidableEq, Repr

def Input.get : Input → Bool → Bool
  | .bit v, _ => v
  | .saved, x => x
  | .flipped, x => !x

structure Sweep where
  gate : Gate
  init : Input
  dst : Reg
  left : Reg
  right : Reg
  deriving DecidableEq, Repr

structure File (w : ℕ) where
  reg : Reg → Word w
  flag : Bool

abbrev Row := Reg → Bool
structure Packed (w : ℕ) where
  tape : Tape Row w
  flag : Bool

variable {w k : ℕ}

def Sweep.act (i : Sweep) (f : File w) : File w :=
  let r := i.gate.run (i.init.get f.flag) (f.reg i.left) (f.reg i.right)
  ⟨fun j => if j=i.dst then r.word else f.reg j,r.flag⟩

def Sweep.cell (i : Sweep) (flag : Bool) (a : Row) : Row × Bool :=
  let p := i.gate.cell flag (a i.left) (a i.right)
  ⟨fun j => if j=i.dst then p.1 else a j,p.2⟩

def Sweep.pass (i : Sweep) : {w : ℕ} → Bool → Tape Row w → Packed w
  | _, f, .nil => ⟨.nil,f⟩
  | _, f, .cons a b =>
    let h := i.cell f a
    let t := i.pass h.2 b
    ⟨.cons h.1 t.tape,t.flag⟩

def Sweep.execute (i : Sweep) (f : Packed w) : Packed w :=
  i.pass (i.init.get f.flag) f.tape

def Packed.view (f : Packed w) : File w :=
  ⟨fun j => f.tape.map (fun row => row j),f.flag⟩

namespace Tape
variable {A : Type}

def head : Tape A (w+1) → A
  | .cons x _ => x

def tail : Tape A (w+1) → Tape A w
  | .cons _ q => q

end Tape

def pack : {w : ℕ} → (Reg → Word w) → Tape Row w
  | 0, _ => .nil
  | _+1, s => .cons (fun j => (s j).head) (pack (fun j => (s j).tail))

theorem pack_project (s : Reg → Word w) (j : Reg) : (pack s).map (fun a => a j) = s j := by
  induction w with
  | zero => rw [pack,Tape.map]; cases s j; rfl
  | succ w ih =>
    rw [pack,Tape.map,ih]
    dsimp only
    cases s j
    rfl

def File.store (s : File w) : Packed w := ⟨pack s.reg,s.flag⟩

@[simp] theorem File.store_view (s : File w) : s.store.view = s := by
  simp [store,Packed.view,pack_project]

theorem Sweep.pass_data (i : Sweep) (flag : Bool) (x : Tape Row w) :
    let y := i.pass flag x
    let z := i.gate.run flag (x.map fun a => a i.left) (x.map fun a => a i.right)
    (y.tape.map fun a => a i.dst) = z.word ∧ y.flag = z.flag := by
  induction x generalizing flag with
  | nil => exact ⟨rfl,rfl⟩
  | cons a b ih =>
    have h := ih (i.cell flag a).2
    simp only [pass,Tape.map,Gate.run] at h ⊢
    exact ⟨congrArg₂ Tape.cons (by simp [cell]) h.1,h.2⟩

theorem Sweep.pass_other (i : Sweep) (flag : Bool) (x : Tape Row w)
    (j : Reg) (ne : j ≠ i.dst) :
    ((i.pass flag x).tape.map fun a => a j) = x.map (fun a => a j) := by
  induction x generalizing flag with
  | nil => rfl
  | cons a b ih =>
    rw [pass,Tape.map,Tape.map]
    exact congrArg₂ Tape.cons (by simp [cell,ne]) (ih _)

theorem Sweep.refine (i : Sweep) (f : Packed w) : (i.execute f).view = i.act f.view := by
  have h := i.pass_data (i.init.get f.flag) f.tape
  refine congrArg₂ File.mk (funext fun j => ?_) h.2
  simp only [Packed.view,execute]
  split
  · subst j; exact h.1
  · exact i.pass_other _ _ j ‹_›

abbrev Code := List Sweep

def code (p : Code) (s : File w) : File w := p.foldl (fun x i => i.act x) s
def execute (p : Code) (s : Packed w) : Packed w := p.foldl (fun x i => i.execute x) s

theorem code_refine (p : Code) (s : Packed w) : (execute p s).view = code p s.view := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    change (execute p (i.execute s)).view = code p (i.act s.view)
    rw [ih,Sweep.refine]

abbrev Digit := Bool × Bool
abbrev Body := Digit → Code

def drive (p : Body) (s : File w) : {k : ℕ} → Tape Digit k → File w
  | _, .nil => s
  | _, .cons d x => code (p d) (drive p s x)

def process (p : Body) (s : Packed w) (x : Tape Digit k) : Packed w :=
  x.toList.reverse.foldl (fun f d => execute (p d) f) s

theorem process_refine (p : Body) (s : Packed w) (x : Tape Digit k) :
    (process p s x).view = drive p s.view x := by
  induction x with
  | nil => rfl
  | cons d x ih =>
    simp only [process,Tape.toList,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,code_refine,drive] at ih ⊢
    rw [ih]

end ECDLP.GroupReduction.BitMachine

