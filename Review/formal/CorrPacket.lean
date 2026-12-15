import Review.formal.CorrWindow
import Review.formal.CorrPolarSharp
import Review.formal.CorrTwistReference

/-!
# A common input for the finite correlation identities

The phase matrix is fixed throughout. A packet gives the short masks and the
linear and constant terms. A request for a product specifies the exponents
of the powers of two restricting the coordinate differences.
-/
noncomputable section
namespace Correlation.Reduction
open Finset
open scoped ComplexConjugate
set_option autoImplicit false

structure Packet (d : ℕ) where
  scale : Fin d → ℕ
  len : Fin d → ℕ
  start : Fin d → ℤ
  linear : Fin d → ℚ
  constant : ℚ

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Form (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
variable {d p R : ℕ}

def Allowed (p R : ℕ) (X : Packet d) : Prop :=
  (∀ i, 0 < X.scale i) ∧ (∀ i, 0 < X.len i ∧ X.len i ≤ p * X.scale i) ∧
  (∏ i, 16 * p * X.scale i) ≤ 2^R ∧ ∀ i, 16 * p * X.scale i ≤ 2^(2*Nat.sqrt R)

def Near (X Y : Packet d) : Prop :=
  ∀ i, Y.scale i ≤ 2*X.scale i ∧ X.scale i ≤ 2*Y.scale i

theorem self_near (X : Packet d) : Near X X :=
  fun i => by omega

def domain (p : ℕ) (X : Packet d) : Finset (Vec d) :=
  Fintype.piFinset fun i => Ico (X.start i) (X.start i + (↑(2*p*X.scale i) : ℤ))

def weights (p : ℕ) (X : Packet d) (i : Fin d) (x : ℤ) : ℂ :=
  (Window.mask p (X.scale i) (X.len i) (X.start i) x : ℂ)

def term (p : ℕ) (A : Form d) (X : Packet d) (x : Vec d) : ℂ :=
  Polar.productMask (weights p X) x * Polar.chirp A X.linear X.constant x

def value (p : ℕ) (A : Form d) (X : Packet d) : ℂ := ∑ x ∈ domain p X, term p A X x

def restricted (p : ℕ) (A : Form d) (X Y : Packet d) (e : Fin d → ℕ) : ℂ :=
  ∑ x ∈ domain p X, ∑ y ∈ domain p Y,
    if ∀ i, (2:ℤ)^e i ∣ x i - y i then term p A X x * conj (term p A Y y) else 0

theorem unrestricted (p : ℕ) (A : Form d) (X Y : Packet d) :
    restricted p A X Y 0 = value p A X * conj (value p A Y) := by
  simp only [restricted, Pi.zero_apply, pow_zero, one_dvd, implies_true, ite_true, value,
    map_sum, sum_mul, mul_sum]
  rw [sum_comm]

theorem norm_weights (p : ℕ) (X : Packet d) (i : Fin d) (x : ℤ) :
    ‖weights p X i x‖ ≤ 1 := by
  have h := Window.mask_mem p (X.scale i) (X.len i) (X.start i) x
  rw [weights, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem norm_term (p : ℕ) (A : Form d) (X : Packet d) (x : Vec d) : ‖term p A X x‖ ≤ 1 := by
  rw [term, norm_mul, Polar.chirp_norm, mul_one, Polar.productMask, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_weights _ _ i _)

theorem norm_value (A : Form d) {X : Packet d} (hX : Allowed p R X) :
    ‖value p A X‖ ≤ (2:ℝ)^R := by
  have hv : (domain p X).card ≤ 2^R := by
    rw [domain, Fintype.card_piFinset]
    apply le_trans _ hX.2.2.1
    apply prod_le_prod
    intro i _
    simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  unfold value
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun x _ => norm_term p A X x)).trans
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hv

def axes (e : Fin d → ℕ) (hp : 0 < p) {X Y : Packet d} (hx : Allowed p R X)
    (hy : Allowed p R Y) (hn : Near X Y) (i : Fin d) : Polar.Axis :=
  Polar.Axis.ofScales (X.start i) (Y.start i) p (X.scale i) (Y.scale i) (e i)
    (by exact_mod_cast hp) (by exact_mod_cast hx.1 i) (by exact_mod_cast hy.1 i)
    (by exact_mod_cast (hn i).1) (by exact_mod_cast (hn i).2)

theorem to_polar (A : Form d) (e : Fin d → ℕ) (hp : 0 < p) {X Y : Packet d}
    (hx : Allowed p R X) (hy : Allowed p R Y) (hn : Near X Y) :
    restricted p A X Y e =
    Polar.corr (axes e hp hx hy hn) (Polar.paired (weights p X) (weights p Y))
      A X.linear Y.linear X.constant Y.constant := by
  have hl : Polar.leftBox (axes e hp hx hy hn) = domain p X := by
    simp only [Polar.leftBox, Polar.Axis.left, axes, Polar.Axis.ofScales, domain, Nat.cast_mul,
      Nat.cast_ofNat, mul_assoc]
  have hr : Polar.rightBox (axes e hp hx hy hn) = domain p Y := by
    simp only [Polar.rightBox, Polar.Axis.right, axes, Polar.Axis.ofScales, domain, Nat.cast_mul,
      Nat.cast_ofNat, mul_assoc]
  rw [Polar.corr, Polar.pairs, hl, hr, sum_filter, sum_product]
  unfold restricted
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> split
  · rw [term, term, Polar.paired, map_mul]
    ring
  · rename_i h k
    exact False.elim (k h)
  · rename_i h k
    exact False.elim (h k)
  · rfl

/-- A correlation estimator consumes only rational input and returns two rationals. -/
abbrev Estimator (d : ℕ) := Packet d → Packet d → (Fin d → ℕ) → ℚ × ℚ

def asComplex (z : ℚ × ℚ) := (z.1:ℂ) + z.2 * Complex.I

def Reliable (p R : ℕ) (A : Form d) (o : Estimator d) : Prop :=
  ∀ X Y, Allowed p R X → Allowed p R Y → Near X Y →
    ∀ e : Fin d → ℕ, (∀ i, e i ≤ R) →
      ‖asComplex (o X Y e) - restricted p A X Y e‖ ≤ (Twist.tolerance R : ℝ)

theorem reliable_pair {A : Form d} {o : Estimator d} (ho : Reliable p R A o)
    {X Y : Packet d} (hx : Allowed p R X) (hy : Allowed p R Y) (hn : Near X Y) :
    ‖asComplex (o X Y 0) - value p A X * conj (value p A Y)‖ ≤ (Twist.tolerance R : ℝ) := by
  rw [← unrestricted]
  exact ho X Y hx hy hn 0 (fun i => Nat.zero_le _)

end Correlation.Reduction
end
