import Review.formal.CorrAccuracy
import Review.formal.CorrPolarOracle
import Review.formal.CorrWindowGeometric
import Review.formal.CorrWindowPrecisionBits

/-!
# Construct every coefficient from the same restricted numerical oracle

At charged length L the order is 20*(L+32)^2. Two ordinary dyadic
bilinear calls suffice for each Fourier coefficient. Both blocks have
dimension d+1, even when one active variable is enough.
-/
noncomputable section
namespace Correlation.Reduction
open Finset Window
set_option autoImplicit false

abbrev Oracle (d p : ℕ) := Polar.DyadicOracle (Option (Fin d)) p

variable {d p L R : ℕ}

/-- The side exponent may be taken to be twice the height. -/
def side (R : ℕ) := 2 * Nat.sqrt R

structure Budget (d p R : ℕ) : Prop where
  ord : p = 20*R
  pos : 0 < R
  dim : 4*d ≤ R
  width : 0 < side R
  small : side R ≤ R
  fits : side R*(d+1) ≤ 4*p
  count : 2^d * (32*p+1)^(2*d) ≤ 2^(3*R)

theorem scheduled (hd : d ≤ L) : Budget d (order L) (budget L) := by
  have hm := (sizes hd).2.2.1
  refine ⟨rfl,?_,(sizes hd).2.1,?_,?_,?_,query_budget hd⟩
  · unfold budget height
    positivity
  · rw [side,budget,Nat.sqrt_eq']
    unfold height
    positivity
  · rw [side,budget,Nat.sqrt_eq']
    unfold height
    nlinarith
  · rw [side,budget,Nat.sqrt_eq',order,budget]
    unfold budget height at hm
    unfold height
    nlinarith

def geom (O : Oracle d p) (i : Fin d) (s B : ℕ) (a k : ℤ) : Cq :=
  Polar.rationalBox p O (geometricInterval i B) (geometricInterval i 1)
    (geometricMatrix i p s a k)

theorem geom_error (b : Budget d p R) (O : Oracle d p) (i : Fin d)
    {s B : ℕ} (hB : B ≤ 2^side R) (a k : ℤ) :
    ‖pairVal (geom O i s B a k) - ∑ j ∈ range B, wave (period p s) (-k) (a+j)‖ ≤
      (1/2:ℝ)^(2*p) := by
  obtain ⟨hX,hY,hx,hy⟩ := geometric_bounds i b.width hB b.small
  have hd : Fintype.card (Option (Fin d)) ≤ 2^R := by
    rw [Fintype.card_option,Fintype.card_fin]
    have := b.dim
    have := Nat.lt_two_pow_self (n := R)
    omega
  have hn : side R * Fintype.card (Option (Fin d)) ≤ 4*p := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact b.fits
  rw [norm_sub_rev, ← geometric_query i]
  exact Polar.rationalBox_error b.ord b.pos hd b.small hn O _ _ hX hY hx hy _

def coeffs (O : Oracle d p) (X : Packet d) (i : Fin d) (k : ℤ) : Cq :=
  roundedCoefficient p (X.scale i)
    (geom O i (X.scale i) (X.len i) (X.start i) k)
    (geom O i (X.scale i) (X.scale i) 0 k)

def asMasks (O : Oracle d p) (X : Packet d) : Polar.Masks (Fin d) :=
  fun i k => pairVal (coeffs O X i k)

theorem coeffs_accurate (b : Budget d p R) (O : Oracle d p) {X : Packet d}
    (hx : Allowed p R X) :
    Polar.CoeffAccurate (Polar.windowModes p X.scale X.len X.start) (asMasks O X) ((1/2:ℝ)^p) := by
  intro i k _
  have hp : 8 ≤ p := by have := b.ord; have := b.pos; omega
  have hc : p * X.scale i ≤ 2^side R :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (show 0 < 16 by decide))).trans
      (hx.2.2.2 i)
  have hs : X.scale i ≤ 2^side R := (Nat.le_mul_of_pos_left _ (by omega : 0 < p)).trans hc
  have hz := geom_error (s := X.scale i) b O i ((hx.2.1 i).2.trans hc) (X.start i) k
  have hw := geom_error (s := X.scale i) b O i hs 0 k
  simp only [zero_add] at hw
  rw [norm_sub_rev]
  exact roundedCoefficient_error hp (hx.1 i) (hx.2.1 i).2 hz hw

end Correlation.Reduction
end
