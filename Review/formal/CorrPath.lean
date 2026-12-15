import Review.formal.CorrReference
import Review.formal.CorrChain

/-!
# From estimates of restricted correlations to a value with absolute error

At stage j clip each target scale to 2^j. Every change is by at most a
factor of two in each axis. The first packet is concentrated at zero and
we append the requested packet, without a lower bound on its magnitude.
-/
noncomputable section
namespace Correlation.Reduction
open Finset
set_option autoImplicit false

variable {d p R L : ℕ} {X : Packet d}

def stage (X : Packet d) (j : ℕ) (i : Fin d) : ℕ := min (2^j) (X.scale i)
def path (p L : ℕ) (o : Estimator d) (X : Packet d) (j : ℕ) :=
  if j ≤ L then selected p o (stage X j) else X

theorem stage_fits (hx : Allowed p R X) (j : ℕ) : Fits p R (stage X j) := by
  refine ⟨fun i => lt_min (by positivity) (hx.1 i), le_trans ?_ hx.2.2.1,
    fun i => (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (hx.2.2.2 i)⟩
  apply prod_le_prod
  exact fun i _ => Nat.mul_le_mul_left _ (min_le_right _ _)

theorem stage_near (X : Packet d) (i : Fin d) (j : ℕ) :
    stage X j i ≤ 2 * stage X (j+1) i ∧ stage X (j+1) i ≤ 2 * stage X j i := by
  simp only [stage, pow_succ]
  omega

theorem path_last (p L : ℕ) (o : Estimator d) (X : Packet d) :
    path p L o X (L+1) = X := by simp [path]

theorem path_allowed (hp : 0 < p) (hx : Allowed p R X) (L : ℕ) (o : Estimator d) (j : ℕ) :
    Allowed p R (path p L o X j) := by
  rw [path]
  split
  · exact allowed_reference hp (stage_fits hx j) _
  · exact hx

theorem path_near (hsc : ∀ i, X.scale i ≤ 2^L) (p : ℕ) (o : Estimator d) (j : ℕ) (hj : j ≤ L) :
    Near (path p L o X (j+1)) (path p L o X j) := by
  rw [path, path, ite_eq_left hj]
  intro i
  by_cases h : j+1 ≤ L
  · rw [ite_eq_left h]
    exact stage_near X i j
  · have he : j = L := by omega
    subst j
    rw [ite_eq_right h]
    change stage X L i ≤ 2*X.scale i ∧ X.scale i ≤ 2*stage X L i
    rw [stage,min_eq_right (hsc i)]
    omega

theorem path_first (hp : 0 < p) (hx : Allowed p R X) (A : Form d) (L : ℕ)
    (o : Estimator d) : value p A (path p L o X 0) = 1 := by
  have he : stage X 0 = 1 := funext fun i => by
    rw [stage, pow_zero, min_eq_left (hx.1 i)]
    rfl
  rw [path, ite_eq_left (Nat.zero_le _),he]
  exact unit_reference hp A _

def numerators (p L : ℕ) (o : Estimator d) (X : Packet d) (j : ℕ) :=
  asComplex (o (path p L o X (j+1)) (path p L o X j) 0)

def denominators (p L : ℕ) (o : Estimator d) (X : Packet d) (j : ℕ) :=
  asComplex (o (path p L o X (j+1)) (path p L o X (j+1)) 0)

def recovered (p L : ℕ) (o : Estimator d) (X : Packet d) :=
  numerators p L o X L * Chain.ratios (numerators p L o X) (denominators p L o X) L

def stageError (R L : ℕ) : ℝ :=
  (4 + 8 * (L : ℝ) * 2^R) * (Twist.tolerance R : ℝ)

theorem recover_target {A : Form d} {o : Estimator d} (hp : 0 < p) (ho : Reliable p R A o)
    (hl : L+1 ≤ R) (hx : Allowed p R X) (hsc : ∀ i, X.scale i ≤ 2^L) :
    (∀ j < L, denominators p L o X j ≠ 0) ∧
    ‖recovered p L o X - value p A X‖ ≤ stageError R L := by
  let S := fun j => value p A (path p L o X j)
  have hs : ∀ i ≤ L, 3/4 ≤ ‖S i‖^2 := by
    intro i hi
    dsimp only [S]
    rw [path, ite_eq_left hi]
    exact (selection hp ho (stage_fits hx i)).2.2
  have he := Twist.tolerance_pos R
  have ha : 8*((L:ℝ)+1)*(Twist.tolerance R : ℝ) ≤ 1 := by
    have h : (L:ℝ)+1 ≤ R := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_right h he.le, Twist.tolerance_bound R]
  have hreq := path_allowed hp hx L o
  have h := Chain.recover S (numerators p L o X) (denominators p L o X)
    (path_first hp hx A L o) L hs he.le ha
    (fun j hj => reliable_pair ho (hreq (j+1)) (hreq j) (path_near hsc p o j hj))
    (fun j _ => reliable_pair ho (hreq (j+1)) (hreq (j+1)) (self_near _))
  have hx' : S (L+1) = value p A X := by simp only [S, path_last]
  rw [hx'] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (norm_value A hx) (by positivity)) _) he.le)⟩

end Correlation.Reduction
end
