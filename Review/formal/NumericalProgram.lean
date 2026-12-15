import Review.formal.NumericalInstruction

/-!
# Sequential scalar programs
A continuation takes the previous operation's register. The arithmetic
interpreter records every input width. A second interpreter performs
the corresponding binary scans, with no rational arithmetic oracle.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}

inductive Prog (α : Type) where
  | done (a : α)
  | issue (o : Instr) (x y : ℚ) (f : ℚ → Prog α)

namespace Prog

def read (o : Instr) (x y : ℚ) : Prog ℚ := issue o x y done

def next (p : Prog α) (f : α → Prog β) : Prog β :=
  match p with
  | .done x => f x
  | .issue o u v k => .issue o u v (fun y => (k y).next f)

instance : Bind Prog := ⟨@next⟩
instance : Pure Prog := ⟨@done⟩

def trace : Prog α → Run α
  | .done x => .step x 0 0 0
  | .issue o u v f => (trace (f (o.eval u v))).frame 1 5 (max (sizeQ u) (sizeQ v))

def scan (k : ℕ) : Prog α → Charge α
  | .done x => ⟨x,0⟩
  | .issue o u v f =>
    let z := o.execute k u v
    let y := scan k (f z.out)
    ⟨y.out,z.columns+y.columns⟩

theorem trace_live (p : Prog α) : p.trace.live = 5*p.trace.ticks := by
  induction p with
  | done => rfl
  | issue o u v f ih =>
    simp only [trace,Run.frame,ih]
    omega

theorem scan_bounds (p : Prog α) (l : p.trace.word ≤ k) :
    (p.scan k).out = p.trace.result ∧ (p.scan k).columns ≤ p.trace.ticks * opCap k := by
  induction p with
  | done => exact ⟨rfl,by simp [scan]⟩
  | issue o u v f ih =>
    change max (max (sizeQ u) (sizeQ v)) (f (o.eval u v)).trace.word ≤ k at l
    obtain ⟨w,q⟩ := max_le_iff.mp l
    obtain ⟨b₁,b₂⟩ := max_le_iff.mp w
    obtain ⟨e₁,e₂⟩ := o.binary (sized_of_word b₁) (sized_of_word b₂)
    obtain ⟨g₁,g₂⟩ := ih _ q
    simp only [scan,e₁,trace,Run.frame,g₁,true_and,Nat.add_mul,one_mul]
    exact Nat.add_le_add e₂ g₂

theorem trace_bind (p : Prog α) (f : α → Prog β) :
    (p >>= f).trace = (f p.trace.result).trace.frame p.trace.ticks p.trace.live p.trace.word := by
  induction p with
  | done x => simp [Bind.bind,next,trace,Run.step,Run.frame]
  | issue o u v g ih =>
    simp only [Bind.bind,next,trace,Run.frame] at *
    rw [ih]
    simp [Nat.add_assoc,max_assoc]

end Prog

end ECDLP.Numerics.Cost
