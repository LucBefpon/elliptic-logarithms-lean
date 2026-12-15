import Review.formal.GaussCompletion
import Review.formal.GaussReduced

/-!
# Cofactor and inverse bounds

The integer completion has determinant ±1. The rational metric has
positive determinant with a bounded denominator. Both give elementary
bounds on inverse entries through the row-replacement formula.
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

variable {k m D L : ℕ}

variable {N P A B : ℕ}

def cofactorCap (N A : ℕ) := N.factorial * (A+1)^N

theorem QLimit.det {G : QMat n} (h : QLimit G A) :
    |G.det| ≤ (n.factorial:ℚ)*(A:ℚ)^n := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have term (σ : Equiv.Perm (Fin n)) :
      |((Equiv.Perm.sign σ : ℤ):ℚ) * ∏ i, G (σ i) i| ≤ (A:ℚ)^n := by
    rw [abs_mul, Finset.abs_prod]
    have e : |((Equiv.Perm.sign σ : ℤ):ℚ)| = 1 := by
      exact_mod_cast (Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit)
    rw [e,one_mul]
    calc
      _ ≤ ∏ _i : Fin n, (A:ℚ) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h _ i)
      _ = _ := by simp
  have b := Finset.sum_le_card_nsmul Finset.univ
    (fun σ : Equiv.Perm (Fin n) => |((Equiv.Perm.sign σ : ℤ):ℚ) * ∏ i, G (σ i) i|)
    ((A:ℚ)^n) (fun σ _ => term σ)
  rwa [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at b

theorem QLimit.adjugate {G : QMat n} (h : QLimit G A) (hn : n ≤ N) :
    QLimit G.adjugate (cofactorCap N A) := by
  intro i j
  rw [Matrix.adjugate_apply]
  have u : QLimit (G.updateRow j (Pi.single i 1)) (A+1) := by
    intro k l
    by_cases e : k=j
    · rw [e,updateRow_self,Pi.single_apply]
      split <;> simp
      positivity
    rw [updateRow_ne e]
    exact h.mono (Nat.le_succ A) k l
  apply u.det.trans
  rw [cofactorCap,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hn))
    (pow_le_pow_right₀ (by simp) hn) (by positivity) (Nat.cast_nonneg _)

theorem ZLimit.unitInv {X : ZMat n} (h : ZLimit X A) (hu : IsUnit X) (hn : n ≤ N) :
    ZLimit (Quotient.unitInv X) (cofactorCap N A) := by
  have adj : ZLimit X.adjugate (cofactorCap N A) := by
    apply QLimit.toZ
    rw [show liftQ X.adjugate = (liftQ X).adjugate from (Int.castRingHom ℚ).map_adjugate X]
    exact h.toQ.adjugate hn
  rw [Quotient.unitInv,tabulate_eq,DLog.FastMatrix.integerDet_eq,DLog.FastMatrix.integerAdjugate_eq]
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,
    Int.isUnit_iff_abs_eq.mp (X.isUnit_iff_isUnit_det.mp hu),one_mul]
  exact adj i j

theorem Volume.det_inverse {G : QMat n} (h : Volume G D L) (hd : 0 < D) (hl : 0 < L)
    (hv : Valid G) (hp : L*D^n ≤ P) :
    G.det⁻¹ ≤ (P:ℚ) := by
  have pos := (SVP.pos hv).det_pos
  have e : (L:ℚ)*D^n ≤ P := by exact_mod_cast hp
  exact ((inv_le_iff_one_le_mul₀ pos).mpr (h.det.one_le (by positivity))).trans e

theorem Volume.inverse {G : QMat n} (h : Volume G D L) (hd : 0 < D) (hl : 0 < L)
    (hv : Valid G) (hp : L*D^n ≤ P) (hn : n ≤ N) (hg : QLimit G A) :
    QLimit G⁻¹ (P*cofactorCap N A) := by
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr (SVP.pos hv).det_pos),Nat.cast_mul]
  exact mul_le_mul (h.det_inverse hd hl hv hp) (hg.adjugate hn i j)
    (abs_nonneg _) (Nat.cast_nonneg _)

end ECDLP.Gauss.Quotient
