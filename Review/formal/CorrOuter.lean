import Review.formal.CorrPath

/-!
# The signed combination of the recovered values

Extend all sums by zero to a common finite set for the proof only. The
actual formula for the estimate needs no enumeration of that set.
-/
noncomputable section
namespace Correlation.Reduction
open Finset
set_option autoImplicit false

variable {d p R L : ℕ} {B : Fin d → ℕ}

def packet (p : ℕ) (B : Fin d → ℕ) (a : Vec d) (v : Fin d → ℚ) (c : ℚ)
    (q : Window.BoxIndex p B) : Packet d where
  scale i := (Window.target p (B i) (a i) (q i)).scale
  len i := (Window.target p (B i) (a i) (q i)).length
  start i := (Window.target p (B i) (a i) (q i)).origin
  linear := v
  constant := c

theorem packet_bound (a : Vec d) (v : Fin d → ℚ) (c : ℚ)
    (hp : 0 < p) (hb : ∀ i, 0 < B i) (hl : ∀ i, Nat.clog 2 (B i) ≤ L)
    (hR : (∏ i, 16*p*2^Nat.clog 2 (B i)) ≤ 2^R)
    (haxis : ∀ i, 16*p*2^Nat.clog 2 (B i) ≤ 2^(2*Nat.sqrt R)) (q : Window.BoxIndex p B) :
    Allowed p R (packet p B a v c q) ∧ (∀ i, (packet p B a v c q).scale i ≤ 2^L) := by
  refine ⟨⟨fun i => (Window.target_scale (a i) (q i)).1,
    fun i => Window.target_length hp (hb i) (a i) (q i),?_,?_⟩,?_⟩
  · exact le_trans (prod_le_prod fun i _ =>
      Nat.mul_le_mul_left _ (Window.target_scale (a i) (q i)).2) hR
  · exact fun i => (Nat.mul_le_mul_left _ (Window.target_scale (a i) (q i)).2).trans (haxis i)
  · exact fun i => (Window.target_scale (a i) (q i)).2.trans
      (Nat.pow_le_pow_right (by decide) (hl i))

theorem packet_support (hp : 0 < p) (hb : ∀ i, 0 < B i) (a : Vec d)
    (v : Fin d → ℚ) (c : ℚ) (q : Window.BoxIndex p B) (x : Vec d)
    (h : Window.boxMask p B a q x ≠ 0) :
    x ∈ domain p (packet p B a v c q) := by
  rw [Window.boxMask, prod_ne_zero_iff] at h
  exact Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr
    (Window.mask_compact (Window.target_length hp (hb i) (a i) (q i)).2 (h i (mem_univ i)))

theorem sharp_sum (p : ℕ) (A : Form d) (a : Vec d) (B : Fin d → ℕ)
    (v : Fin d → ℚ) (c : ℚ) (hp : 0 < p) (hb : ∀ i, 0 < B i) :
    SharpQuadraticSum.exactValue A v c a (fun i => B i) =
      ∑ q : Window.BoxIndex p B, (Window.boxFactorSigned p B a q : ℂ) *
        value p A (packet p B a v c q) := by
  classical
  let I := Fintype.piFinset fun i => Ico (a i) (a i + B i)
  let J := fun q : Window.BoxIndex p B => domain p (packet p B a v c q)
  let D := I ∪ univ.biUnion J
  have hi : I ⊆ D := subset_union_left
  have hj (q : Window.BoxIndex p B) : J q ⊆ D :=
    Subset.trans (subset_biUnion_of_mem J (mem_univ q)) subset_union_right
  let f := Polar.chirp A v c
  have hh : (∑ x ∈ I, f x) =
      ∑ x ∈ D, ((∏ i, Window.sharp (B i) (a i) (x i) : ℝ) : ℂ) * f x := by
    calc
      _ = ∑ x ∈ I, ((∏ i, Window.sharp (B i) (a i) (x i) : ℝ) : ℂ) * f x := by
        refine sum_congr rfl fun x hx => ?_
        have ht : ∏ i, Window.sharp (B i) (a i) (x i) = 1 := by
          exact prod_eq_one (fun i _ => ite_eq_left (mem_Ico.mp (Fintype.mem_piFinset.mp hx i)))
        rw [ht, Complex.ofReal_one, one_mul]
      _ = _ := by
        refine sum_subset hi fun x _ hx => ?_
        rw [show I = _ from rfl, Fintype.mem_piFinset] at hx
        obtain ⟨i,hn⟩ := not_forall.mp hx
        have hz : Window.sharp (B i) (a i) (x i) = 0 := ite_eq_right (mt mem_Ico.mpr hn)
        rw [prod_eq_zero (mem_univ i) hz, Complex.ofReal_zero, zero_mul]
  rw [Polar.sharp_chirps]
  change ∑ x ∈ I, f x = _
  rw [hh, Window.sharp_weighted_sum p]
  refine sum_congr rfl fun q _ => congrArg ((Window.boxFactorSigned p B a q : ℂ) * ·) ?_
  have eq : value p A (packet p B a v c q) =
      ∑ x ∈ J q, (Window.boxMask p B a q x : ℂ) * f x := by
    simp only [value, term, Polar.productMask, weights, Window.boxMask, Complex.ofReal_prod, J,
      packet, f]
  rw [eq]
  symm
  refine sum_subset (hj q) fun x _ hx => ?_
  have hz : Window.boxMask p B a q x = 0 := by
    by_contra h
    exact hx (packet_support hp hb a v c q x h)
  rw [hz, Complex.ofReal_zero, zero_mul]

def combine (p L : ℕ) (o : Estimator d) (a : Vec d) (B : Fin d → ℕ)
    (v : Fin d → ℚ) (c : ℚ) : ℂ :=
  ∑ q : Window.BoxIndex p B, (Window.boxFactorSigned p B a q : ℂ) *
    recovered p L o (packet p B a v c q)

theorem combine_error {A : Form d} {o : Estimator d} (hp : 0 < p) (ho : Reliable p R A o)
    (hl : L+1 ≤ R) (a : Vec d) (v : Fin d → ℚ) (c : ℚ)
    (hb : ∀ i, 0 < B i) (hd : ∀ i, Nat.clog 2 (B i) ≤ L)
    (hR : (∏ i, 16*p*2^Nat.clog 2 (B i)) ≤ 2^R)
    (haxis : ∀ i, 16*p*2^Nat.clog 2 (B i) ≤ 2^(2*Nat.sqrt R)) :
    ‖combine p L o a B v c - SharpQuadraticSum.exactValue A v c a (fun i => B i)‖ ≤
      ((1 + 2 * p * L : ℕ) : ℝ) ^ d * stageError R L := by
  have hs : 0 ≤ stageError R L := by
    have h := Twist.tolerance_pos R
    unfold stageError
    positivity
  rw [sharp_sum p A a B v c hp hb, combine, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : Window.BoxIndex p B, stageError R L)
  · refine sum_le_sum fun q _ => ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx := packet_bound a v c hp hb hd hR haxis q
    exact (mul_le_of_le_one_left (norm_nonneg _) (Window.boxFactorSigned_bound p B a q)).trans
      (recover_target hp ho hl hx.1 hx.2).2
  · rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Window.boxIndex_bound p hd) hs

end Correlation.Reduction
end
