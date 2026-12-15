import Review.formal.GaussScaling

/-!
# Shared denominator and height conventions for actual calls of the frame recursion

The parameter L controls *all* mixed minors simultaneously. In a call
of rank n reached from rank N it never exceeds (D*(N+1))^(N-n).
The entry and determinant bounds also hold after an arbitrary integral
unimodular change of basis.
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


variable {N A B : ℕ}

def QLimit (G : QCols n k) (B : ℕ) : Prop := ∀ i j, |G i j| ≤ (B:ℚ)
def ZLimit (X : Columns n k) (B : ℕ) : Prop := ∀ i j, |X i j| ≤ (B:ℤ)

theorem QLimit.mono {G : QCols n k} (h : QLimit G A) (ab : A ≤ B) : QLimit G B :=
  fun i j => (h i j).trans (Nat.cast_le.mpr ab)

theorem QLimit.transpose {G : QCols n k} (h : QLimit G A) : QLimit Gᵀ A :=
  fun i j => h j i

theorem QLimit.mul {F : QCols n m} {G : QCols m k} (hf : QLimit F A) (hg : QLimit G B) :
    QLimit (F*G) (m*(A*B)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [Nat.cast_mul,Nat.cast_mul,← Fintype.card_fin m,← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro l _
  rw [abs_mul]
  exact mul_le_mul (hf i l) (hg l j) (abs_nonneg _) (Nat.cast_nonneg _)

theorem ZLimit.toQ {X : Columns n k} (h : ZLimit X B) : QLimit (liftQ X) B := by
  intro i j
  change |(X i j:ℚ)| ≤ _
  exact_mod_cast h i j

theorem QLimit.toZ {X : Columns n k} (h : QLimit (liftQ X) B) : ZLimit X B := by
  intro i j
  have e : |(X i j:ℚ)| ≤ (B:ℚ) := h i j
  exact_mod_cast e

theorem Whole.den_dvd {q : ℚ} (h : Whole ((D:ℚ)*q)) (hd : 0 < D) : q.den ∣ D := by
  obtain ⟨a,ha⟩ := h
  have ne : (D:ℚ) ≠ 0 := by positivity
  have e : q = Rat.divInt a D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← ha,mul_div_cancel_left₀ _ ne]
  rw [e,← Int.natCast_dvd_natCast]
  exact Rat.den_dvd _ _

theorem Whole.sizes {q : ℚ} (h : Whole ((D:ℚ)*q)) (hd : 0 < D) (hb : |q| ≤ (B:ℚ)) :
    q.den ≤ D ∧ |q.num| ≤ ((D*B:ℕ):ℤ) := by
  have e := Nat.le_of_dvd hd (h.den_dvd hd)
  refine ⟨e,?_⟩
  have m : |(q.num:ℚ)| ≤ (D:ℚ)*B := by
    rw [← Rat.den_mul_eq_num,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr e) hb (abs_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast m

theorem Clears.sizes {G : QCols n k} (h : Clears D G) (hd : 0 < D) (hg : QLimit G B)
    (i : Fin n) (j : Fin k) :
    (G i j).den ≤ D ∧ |(G i j).num| ≤ ((D*B:ℕ):ℤ) :=
  (h i j).sizes hd (hg i j)

/-- Traces the actual state changes, excluding the pairing helper's intermediate states. -/
inductive Reached (s : State N) : (n : ℕ) → State n → Prop where
  | start : Reached s N s
  | step {n : ℕ} {t : State (n+2)} : Reached s (n+2) t → Reached s n (nextState t)

def budget (N D : ℕ) := D*(N+1)

theorem Reached.invariant {s : State N} {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) :
    n ≤ N ∧ Regular t ∧
      ∃ L, 0 < L ∧ L ≤ (budget N D)^(N-n) ∧ Volume t.G D L := by
  induction r with
  | start => exact ⟨le_rfl,hs,1,one_pos,by simp,hi.volume⟩
  | @step n t r ih =>
    obtain ⟨dim,ht,L,hl,hu,hv⟩ := ih
    obtain ⟨T,hT,he,vol⟩ := hv.nextState hd hl ht
    refine ⟨by omega,ht.nextState,T,hT,he.trans ?_,vol⟩
    rw [Nat.mul_assoc]
    have p : 0 < budget N D := by unfold budget; positivity
    apply (Nat.mul_le_mul hu (Nat.mul_le_mul_left D (by omega : n+2 ≤ N+1))).trans
    change (budget N D)^(N-(n+2)) * budget N D ≤ _
    rw [← pow_succ]
    exact Nat.pow_le_pow_right p (by omega)

theorem Reached.common {s : State N} {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) :
    ∃ E, 0 < E ∧ E ≤ budget N D ^ (N+1) ∧
    Clears E t.G ∧ ∀ U, Clears E (t.turn U).G := by
  obtain ⟨_,_,L,hl,hu,hv⟩ := r.invariant hs hd hi
  refine ⟨L*D, by positivity, ?_, hv.clears,fun U => (hv.turn U).clears⟩
  rw [pow_succ]
  have p : 0 < budget N D := by unfold budget; positivity
  exact Nat.mul_le_mul (hu.trans (Nat.pow_le_pow_right p (Nat.sub_le _ _)))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end ECDLP.Gauss.Quotient
