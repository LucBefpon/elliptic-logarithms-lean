import Review.formal.GaussGrowthSearch

/-!
# LLL projection coefficients and exact rounded correction vectors

The price includes the full coordinate range even when the imported
routine skips zero entries. Dot products are evaluated in binary before
rounding to the nearest integer.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}


def coeffs (k : ℕ) (G : QMat (n+1)) : Charge (Vector ℚ n) :=
  let x := Vector.ofFn fun i : Fin n => quotient k (G 0 i.succ) (G 0 0)
  ⟨Vector.ofFn fun i => value (x.get i), ∑ i, (x.get i).columns⟩

def coeffCap (N k : ℕ) := N*(rationalCap k+frameCap k)

theorem coeff_spec {G : QMat (n+1)} (h : Range G N a e) (p : e+a ≤ k) :
    (coeffs k G).out = coefficients G ∧ (coeffs k G).columns ≤ coeffCap N k := by
  have t := fun i j => (sized (h.digit i j)).up p
  have q (i : Fin n) := quotient_bound (t 0 i.succ) (t 0 0)
  simp only [coeffs,DLog.FastMatrix.get_ofFn,coefficients]
  refine ⟨congrArg Vector.ofFn ?_,sum_le (Nat.le_of_succ_le h.rank) (fun i => (q i).2)⟩
  funext i
  exact value_eq (q i).1

def corrWidth (N a e b : ℕ) := dotWidth N (a+(e+a)) (e+(e+a)) b 0

def makeCorrection (k : ℕ) (U : Vector ℚ n) (M : ZMat n) (j : Fin n) : Charge ℤ :=
  let x := inner k U.get (fun i => (M i j:ℚ)) (List.finRange n)
  let z := rounder k x.out
  ⟨-z.out,x.columns+z.columns+frameCap k⟩

def roundCap (k : ℕ) := scanCap (k+2)+frameCap (k+2)
def makeCap (N k : ℕ) := dotCap N k+roundCap k+frameCap k

theorem correction_spec {G : QMat (n+1)} (h : Range G N a e) (l : ZLimit T (2^b))
    (p : corrWidth N a e b ≤ k) (j : Fin n) :
    (makeCorrection k (coefficients G) T j).out = (corrections (coefficients G) T).get j ∧
    (makeCorrection k (coefficients G) T j).columns ≤ makeCap N k := by
  let F := (coefficients G).get
  let Y := fun i => (T i j:ℚ)
  have f := h.coeff
  have u : ∀ i, Digit (Y i) b 0 := fun i => Digit.int (l i j)
  have r := Nat.le_of_succ_le h.rank
  obtain ⟨z,c⟩ := filled f u r p
  have m := sized (Digit.total (fun i => F i*Y i) r (fun i => (f i).mul (u i)))
  have v : Sized (F ⬝ᵥ Y) k := m.up
    ((Nat.add_le_add_right (dot_dom N le_rfl) _).trans p)
  obtain ⟨t,w⟩ := rounder_bound v
  simp only [makeCorrection,corrections_apply]
  rw [z]
  exact ⟨congrArg Neg.neg t,Nat.add_le_add_right (Nat.add_le_add c w) _⟩

def corrected (k : ℕ) (u : Vector ℚ n) (M : ZMat n) : Charge (Vector ℤ n) :=
  let z := Vector.ofFn (makeCorrection k u M)
  ⟨Vector.ofFn fun j => (z.get j).out,∑ j, (z.get j).columns⟩

theorem corrected_spec {G : QMat (n+1)} (h : Range G N a e) (l : ZLimit T (2^b))
    (p : corrWidth N a e b ≤ k) :
    (corrected k (coefficients G) T).out = corrections (coefficients G) T ∧
    (corrected k (coefficients G) T).columns ≤ N*makeCap N k := by
  have q := correction_spec h l p
  simp only [corrected,DLog.FastMatrix.get_ofFn]
  refine ⟨?_,sum_le (Nat.le_of_succ_le h.rank) (fun j => (q j).2)⟩
  ext j hj
  rw [Vector.getElem_ofFn]
  exact (q ⟨j,hj⟩).1

end ECDLP.Gauss.Quotient.Recursion.Binary
