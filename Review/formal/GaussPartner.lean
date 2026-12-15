import Review.formal.GaussRegular

/-!
# Selecting a partner for the shortest column

Once HKZ has put a shortest vector in position zero, the first pairing
row is primitive. A single Bezout completion makes the next vector a
partner with pairing one and makes all later vectors pair to zero.
-/

namespace ECDLP.Gauss.Quotient
open Matrix DLog.RationalGeometry
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

open DLog.FastMatrix (integerDet integerAdjugate)

/-- Exact integer inverse on unimodular inputs, by rational elimination. -/
def unitInv (U : ZMat n) : ZMat n :=
  tabulate (integerDet U • integerAdjugate U)

theorem unitInv_eq {U : ZMat n} (hu : IsUnit U) : unitInv U = U⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [unitInv,tabulate_eq,DLog.FastMatrix.integerDet_eq,DLog.FastMatrix.integerAdjugate_eq,
    Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,Int.isUnit_mul_self (U.isUnit_iff_isUnit_det.mp hu),
    one_smul]

theorem Regular.self {s : State n} (h : Regular s) (i : Fin n) : s.J i i = 0 := by
  have e : s.J i i = -s.J i i := congrArg (fun A : ZMat n => A i i) h.skew
  omega

def State.row (s : State (n+1)) (i : Fin n) := s.J 0 i.succ

theorem Regular.row_primitive {s : State (n+1)} (h : Regular s) :
    ∀ d : ℤ, (∀ k, d ∣ s.row k) → IsUnit d := by
  intro d hd
  apply isUnit_of_dvd_one
  have e := congrArg (fun A : ZMat (n+1) => A 0 0)
    (mul_nonsing_inv s.J (s.J.isUnit_iff_isUnit_det.mp h.unit))
  change (s.J*s.J⁻¹) 0 0 = (1 : ZMat (n+1)) 0 0 at e
  rw [Matrix.mul_apply,Fin.sum_univ_succ,h.self 0,zero_mul,zero_add,Matrix.one_apply_eq] at e
  rw [← e]
  exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_left (hd k) _)

def State.adjust (s : State (n+1)) : ZMat n :=
  (unitInv (DLog.PrimitiveColumn.extend s.row))ᵀ

def State.arrange (s : State (n+1)) := s.turn (onTail s.adjust)

theorem State.adjust_unit (s : State (n+1)) : IsUnit s.adjust := by
  have hu := DLog.PrimitiveColumn.extend_unit s.row
  rw [adjust,unitInv_eq hu,isUnit_iff_isUnit_det,det_transpose,← isUnit_iff_isUnit_det,
    isUnit_nonsing_inv_iff]
  exact hu

theorem Regular.arrange {s : State (n+1)} (h : Regular s) : Regular s.arrange :=
  h.turn (DLog.Kannan.onTail_unit s.adjust_unit)

theorem State.arrange_first (s : State (n+1)) : s.arrange.G 0 0 = s.G 0 0 := by
  rw [arrange,turn_G,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [asQ,onTail,Matrix.mul_apply,Fin.sum_univ_succ]

theorem State.arrange_row (s : State (n+1)) (j : Fin n) :
    s.arrange.J 0 j.succ = (s.row ᵥ* s.adjust) j := by
  rw [arrange,turn_J,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [onTail,Matrix.mul_apply,Fin.sum_univ_succ,vecMul,dotProduct,row,Function.swap]

structure Paired (s : State (n+2)) : Prop where
  regular : Regular s
  partner : s.J 0 1 = 1
  zero : ∀ i : Fin n, s.J 0 i.succ.succ = 0

theorem Regular.paired {s : State (n+2)} (h : Regular s) : Paired s.arrange := by
  let U := DLog.PrimitiveColumn.extend s.row
  have hu : IsUnit U := DLog.PrimitiveColumn.extend_unit _
  have col : U.col 0 = s.row := DLog.PrimitiveColumn.extend_col_zero h.row_primitive
  have e : s.row ᵥ* s.adjust = Pi.single 0 1 := by
    change s.row ᵥ* (unitInv U)ᵀ = _
    rw [unitInv_eq hu,vecMul_transpose,← col,← mulVec_single_one,
      mulVec_mulVec, nonsing_inv_mul _ (U.isUnit_iff_isUnit_det.mp hu),one_mulVec]
  constructor
  · exact h.arrange
  · change s.arrange.J 0 (0 : Fin (n+1)).succ = _
    rw [State.arrange_row,e,Pi.single_eq_same]
  · intro i
    rw [State.arrange_row,e,Pi.single_eq_of_ne (Fin.succ_ne_zero _)]

/-- Materialize the first reduction before reading its pairing row. -/
def State.prepare (s : State (n+2)) : ZMat (n+2) :=
  let B := SVP.basis s.G
  let t := s.turn B
  tabulate (B * onTail t.adjust)

theorem Regular.prepare_unit {s : State (n+2)} (h : Regular s) : IsUnit s.prepare := by
  rw [State.prepare,tabulate_eq]
  exact (SVP.basis_unit h.valid).mul (DLog.Kannan.onTail_unit (State.adjust_unit _))

theorem Regular.prepare {s : State (n+2)} (h : Regular s) :
    Paired (s.turn s.prepare) ∧ (s.turn s.prepare).G 0 0 ≤ ((n+2:ℕ):ℚ) := by
  rw [State.prepare, tabulate_eq, ← State.turn_mul]
  exact ⟨(h.turn (SVP.basis_unit h.valid)).paired,
    (State.arrange_first _).trans_le (h.short (by omega) 0 rfl)⟩

end ECDLP.Gauss.Quotient

