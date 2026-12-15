import Review.formal.GaussQuotient

/-!
# Constructive integral lifts of the projected frame

Surjectivity of the transposed columns is the primitivity certificate.
Each additional coordinate is the integer floor of a rational minimizer.
We deliberately use a loose squared-length budget, so flooring suffices.
-/

namespace ECDLP.Gauss.Quotient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

abbrev Columns (n d : ℕ) := Matrix (Fin n) (Fin d) ℤ
variable {d : ℕ}
open DLog.GramShortest (normSq)

def limit (d : ℕ) : ℚ := ((d:ℚ)+1)^2*2

structure Output (s : State n) (X : Columns n d) : Prop where
  prim : Function.Surjective Xᵀ.mulVec
  iso : ∀ i j, X.col i ⬝ᵥ s.J *ᵥ X.col j = 0
  size : ∀ j, normSq s.G (X.col j) ≤ limit d

theorem Output.unturn {s : State n} {X : Columns n d} {U : ZMat n} (hu : IsUnit U)
    (h : Output (s.turn U) X) : Output s (U*X) := by
  have e (j : Fin d) : (U*X).col j = U *ᵥ X.col j := rfl
  constructor
  · rw [transpose_mul]
    have su := Matrix.mulVec_surjective_iff_isUnit.mpr
      (show IsUnit Uᵀ by rw [isUnit_iff_isUnit_det,det_transpose,← isUnit_iff_isUnit_det]; exact hu)
    intro v
    obtain ⟨x,hx⟩ := h.prim v
    obtain ⟨z,hz⟩ := su x
    exact ⟨z,by rw [← mulVec_mulVec,hz,hx]⟩
  · intro i j
    have f := h.iso i j
    rw [State.turn_J,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
      vecMul_transpose] at f
    rw [e,e]
    exact f
  · intro j
    rw [e, ← DLog.ReductionSpec.normSq_change]
    exact h.size j

def ratVec (z : Fin n → ℤ) : QV n := fun i => (z i:ℚ)

def offset (G : QMat (n+2)) (x : Fin n → ℤ) : ℤ :=
  ⌊minimizer G (head 0 (ratVec x))⌋

def raised (G : QMat (n+2)) (x : Fin n → ℤ) : Fin (n+2) → ℤ :=
  head (offset G x) (head 0 x)

def complete (G : QMat (n+2)) (X : Columns n d) : Columns (n+2) (d+1) :=
  (Matrix.of (head (Pi.single 0 (1:ℤ)) (fun j => raised G (X.col j))))ᵀ

@[simp] theorem complete_first (G : QMat (n+2)) (X : Columns n d) :
    (complete G X).col 0 = Pi.single 0 1 := rfl

@[simp] theorem complete_next (G : QMat (n+2)) (X : Columns n d) (j : Fin d) :
    (complete G X).col j.succ = raised G (X.col j) := rfl

theorem complete_prim (G : QMat (n+2)) {X : Columns n d}
    (h : Function.Surjective Xᵀ.mulVec) :
    Function.Surjective (complete G X)ᵀ.mulVec := by
  intro y
  obtain ⟨v,hv⟩ := h (fun j => y j.succ - offset G (X.col j) * y 0)
  refine ⟨head (y 0) (head 0 v),?_⟩
  funext j
  change (complete G X).col j ⬝ᵥ head (y 0) (head 0 v) = _
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    have a : X.col j ⬝ᵥ v = y j.succ - offset G (X.col j)*y 0 := congrFun hv j
    rw [complete_next, raised, dot_head,dot_head]
    simp [a]

variable {s : State (n+2)} {X : Columns n d}

theorem Paired.complete_iso (h : Paired s)
    (iso : ∀ i j, X.col i ⬝ᵥ s.child.J *ᵥ X.col j = 0) (i j : Fin (d+1)) :
    (complete s.G X).col i ⬝ᵥ s.J *ᵥ (complete s.G X).col j = 0 := by
  have partner (i : Fin (d+1)) : (complete s.G X).col i 1 = 0 := by
    cases i using Fin.cases with
    | zero => rw [complete_first, Pi.single_eq_of_ne one_ne_zero]
    | succ k => rfl
  cases i using Fin.cases with
  | zero => rw [complete_first,single_dotProduct,h.first,partner,mul_zero]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [dotProduct_mulVec, ← mulVec_transpose, h.regular.skew, neg_mulVec,
        dotProduct_comm, complete_first,single_dotProduct,Pi.neg_apply,h.first,
        partner,neg_zero,mul_zero]
    | succ j =>
      rw [complete_next,complete_next,raised,raised,h.remove_int,iso]

theorem raised_size (h : Regular s) (x : Fin n → ℤ) :
    normSq s.G (raised s.G x) ≤ normSq s.child.G x + s.G 0 0 := by
  let y := head (0:ℚ) (ratVec x)
  let u := minimizer s.G y
  let a := (offset s.G x:ℚ)
  have err : (a-u)^2 ≤ 1 := by
    have lo : u-1 < a := by
      change u-1 < (⌊u⌋:ℚ)
      linarith [Int.lt_floor_add_one u]
    have hi : a ≤ u := Int.floor_le u
    nlinarith
  have e : ratVec (raised s.G x) = head a y := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Int.cast_zero
      | succ j => rfl
  change ratVec (raised s.G x) ⬝ᵥ s.G *ᵥ ratVec (raised s.G x) ≤
    ratVec x ⬝ᵥ s.child.G *ᵥ ratVec x + _
  rw [e,splitting h.valid,State.child_G,
    show y ⬝ᵥ project s.G *ᵥ y = _ from embed _ (ratVec x) (ratVec x)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (SVP.pos h.valid).diag_pos.le err)

theorem Paired.complete (h : Paired s) (bound : s.G 0 0 ≤ 2*((d:ℚ)+1))
    (hX : Output s.child X) : Output s (Quotient.complete s.G X) := by
  refine ⟨complete_prim _ hX.prim,h.complete_iso hX.iso,?_⟩
  intro j
  have grow : limit d + s.G 0 0 ≤ limit (d+1) := by
    unfold limit
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) d]
  cases j using Fin.cases with
  | zero =>
    have identity : (Pi.single 0 1 : Fin (n+2) → ℤ) = DLog.GramShortest.first (n+2) := by
      funext i
      by_cases zero : i = 0
      · simp [zero,DLog.GramShortest.first]
      · have ne : i.val ≠ 0 := fun e => zero (Fin.ext e)
        simp [zero,ne,DLog.GramShortest.first]
    rw [complete_first,identity,DLog.GramShortest.normSq_first]
    exact (le_add_of_nonneg_left (by unfold limit; positivity : 0 ≤ limit d)).trans grow
  | succ j =>
    rw [complete_next]
    exact (raised_size h.regular _).trans ((add_le_add (hX.size j) le_rfl).trans grow)

end ECDLP.Gauss.Quotient

