import Review.formal.NumericalProgram

/-!
# Compositional time and register bounds
After setting the width of a macro, the verifier needs only the
charges and this width at each operand. The compiled scan is obtained
from the program, never from a proof of its expected output.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}

open Prog

structure Check (p : Prog α) (y : α) (t a : ℕ) : Prop where
  ans : p.trace.result = y
  time : p.trace.ticks ≤ t
  width : p.trace.word ≤ 2*a+1

variable {p : Prog α} {f : α → Prog β}

theorem Check.paid (h : Check p y t a) : Paid p.trace y t (5*t) (2*a+1) :=
  ⟨h.ans,h.time,by rw [trace_live];exact Nat.mul_le_mul_left _ h.time,h.width⟩

theorem Check.binary (h : Check p y t a) :
    (p.scan (2*a+1)).out = y ∧ (p.scan (2*a+1)).columns ≤ t*opCap (2*a+1) := by
  obtain ⟨q,g⟩ := p.scan_bounds h.width
  exact ⟨q.trans h.ans,g.trans (Nat.mul_le_mul_right _ h.time)⟩

theorem Check.up (h : Check p y t a) (l : t ≤ s) (e : a ≤ b) : Check p y s b :=
  ⟨h.ans,h.time.trans l,h.width.trans (by omega)⟩

theorem Check.output (h : Check p y t a) {y' : α} (e : y = y') : Check p y' t a :=
  ⟨h.ans.trans e,h.time,h.width⟩

theorem Check.done (y : α) (a : ℕ) : Check (pure y) y 0 a :=
  ⟨rfl,le_rfl,Nat.zero_le _⟩

theorem Check.pure {y' : α} (e : y' = y) : Check (pure y') y t a := by
  subst y'
  exact (Check.done _ _).up (Nat.zero_le _) le_rfl

theorem Check.bind (h : Check p y t a) (g : Check (f y) r s a) :
    Check (p >>= f) r (t+s) a := by
  constructor <;> rw [trace_bind,h.ans]
  · exact g.ans
  · exact Nat.add_le_add h.time g.time
  · exact max_le h.width g.width

theorem Check.seq (h : Check p y t a) (g : Check (f y) r s a) (w : t+s ≤ j) :
    Check (p >>= f) r j a := (h.bind g).up w le_rfl

theorem command (o : Instr) (e : Short u a) (l : Short v a) :
    Check (read o u v) (o.eval u v) 1 a := by
  exact ⟨rfl,le_rfl,max_le (max_le e.width l.width) (Nat.zero_le _)⟩

theorem first {o : Instr} {f : ℚ → Prog α} (e : Short u a) (l : Short v a)
    (w : Check (f (o.eval u v)) y (t-1) a) (p : 0 < t) :
    Check (read o u v >>= f) y t a :=
  (command o e l).seq w (by omega)

end ECDLP.Numerics.Cost
