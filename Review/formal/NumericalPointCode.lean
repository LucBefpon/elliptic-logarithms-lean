import Review.formal.NumericalFormCode
import Review.formal.NumericalOutCost

/-!
# Binary-realizable code for the innermost summand
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar
open Matrix Finset
open scoped Matrix
variable {d s₀ : ℕ} {P : QPacket (Fin d)} {X : Fin d → ℤ}

def pointRun (P : QPacket (Fin d)) (X : Fin d → ℤ) (n : ℕ) : Prog Pair := do
  let r ← formRun P X Prod.fst
  let l ← angleRun P X
  let x ← gaussRun r (n+2)
  let y ← circleRun l (n+2)
  times (x,0) y

def pointTime (d t : ℕ) := formTime d + angleTime d+2*expTime (t+2)+6

def pointWord (d s a t : ℕ) :=
  angleWord d s a + expWord (formBits d s a) (t+2) + pointBits d s a t

theorem point_ok (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀))
    (n : ℕ) : Check (pointRun P X n) (P.approximate X n)
    (pointTime d n) (pointWord d s₀ a n) := by
  obtain ⟨r,l⟩ := form_size h e
  have g := form_ok h e (c:=Prod.fst) (fun i j => Short.fromSize (h.matrix i j).1)
  unfold pointRun pointTime pointWord
  refine Check.seq (g.up le_rfl (by unfold angleWord;omega))
    (s:=angleTime d+2*expTime (n+2)+6) ?_ (by omega)
  refine Check.seq ((angle_ok h e).up le_rfl (by omega)) (s:=2*expTime (n+2)+6) ?_ (by omega)
  refine Check.seq ((gauss_ok r (n+2)).up le_rfl (by omega)) (s:=expTime (n+2)+6) ?_ (by omega)
  refine Check.seq ((circle_ok l (n+2)).up le_rfl (by omega)) (s:=6) ?_ le_rfl
  exact (times_ok ((gauss_size r (n+2)).join (Short.zero 0))
    (circle_size l (n+2))).up le_rfl (by unfold pointBits;omega)

def termRun (P : QPacket (Fin d)) (z w : Pair) (n : ℕ) (X : Fin d → ℤ) : Prog ℚ := do
  let x ← pointRun P X n
  let y ← times w x
  let u ← times z y
  pure u.1

def termTime (d t : ℕ) := pointTime d t+12
def termWord (d s a b k t : ℕ) := pointWord d s a t + termBits d s a b k t

theorem term_ok (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀))
    (hz : Joint z b) (hw : Joint w k) (t : ℕ) :
    Check (termRun P z w t X) (realTerm P z w t X) (termTime d t) (termWord d s₀ a b k t) := by
  have r := approximate_size h e t
  unfold termRun termTime termWord termBits
  refine Check.seq ((point_ok h e t).up le_rfl (by omega)) (s:=12) ?_ le_rfl
  refine Check.seq ((times_ok hw r).up le_rfl (by omega)) (s:=6) ?_ (by decide)
  refine Check.seq ((times_ok hz (hw.times r)).up le_rfl (by omega)) (s:=0) ?_ (by decide)
  exact Check.pure rfl

theorem term_quoted (h : QPacket.Encoded P (2^a)) (e : X ∈ Fintype.piFinset (edges P s₀))
    (hz : Joint z b) (hw : Joint w k) (t : ℕ) :
    Quoted (termRun P z w t X).trace (realTerm P z w t X) (termTime d t)
      (5*termTime d t) (2*termWord d s₀ a b k t+1) (termBits d s₀ a b k t) :=
  ⟨(term_ok h e hz hw t).paid,realTerm_size h e hz hw t⟩

end Scalar
end ECDLP.Numerics.Cost
