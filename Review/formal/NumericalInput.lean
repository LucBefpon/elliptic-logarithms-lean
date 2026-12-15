import Review.formal.NumericalCube
import Review.formal.GaussEncoding
import Review.formal.GaussTables

/-!
# Rational input packets and the two numerical guards
The frame selector receives an explicit bound on the metric. The
multiplier receives a separate bit allowance from the actual common
denominator of the packet.
-/
namespace ECDLP.Numerics
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Poisson DLog.RationalInput
open Complex Matrix Finset
open scoped Matrix Real

variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℚ
abbrev Phi (d : ℕ) := Quadratic (Fin d)

def axisLimit (w : Vec d) (i : Fin d) := ⌈(w i^2:ℚ)⌉₊ + ⌈(w i^2:ℚ)⁻¹⌉₊
def control (w : Vec d) := 2 + ∑ i, axisLimit w i

theorem axis_control (w : Vec d) (i : Fin d) :
    (w i:ℝ)^2 ≤ control w ∧ ((w i:ℝ)^2)⁻¹ ≤ control w := by
  have b : axisLimit w i ≤ control w :=
    (single_le_sum (f:=axisLimit w) (fun j _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left ..)
  have f : w i^2 ≤ (control w:ℚ) := (Nat.le_ceil _).trans (by
    apply Nat.cast_le.mpr
    unfold axisLimit at b
    omega)
  have g : (w i^2)⁻¹ ≤ (control w:ℚ) := (Nat.le_ceil _).trans (by
    apply Nat.cast_le.mpr
    unfold axisLimit at b
    omega)
  exact ⟨by exact_mod_cast f,by exact_mod_cast g⟩

def initial (p : Phi d) (w x : Vec d) : QPacket (Fin d) :=
  let h := tabQ (p.A *ᵥ x)
  QPacket.cache ⟨Matrix.of (fun i j => ((Matrix.diagonal (fun i => (w i^2)⁻¹)) i j,-p.A i j)),
    x,p.b+h,x ⬝ᵥ h / 2 + p.b ⬝ᵥ x + p.c⟩
where tabQ (v : Vec d) := (QPacket.storeVec v).get

theorem initial_eq (p : Phi d) (w x : Vec d) :
    (initial p w x).val = p.packet (fun i => (w i:ℝ)) (fun i => (x i:ℝ)) := by
  have tab (v : Vec d) : initial.tabQ v = v := by
    funext i
    simp [initial.tabQ,QPacket.storeVec]
  rw [initial,tab,QPacket.cache_eq,QPacket.val,Quadratic.packet]
  congr 1
  · ext i j : 1
    apply Complex.ext <;>
      simp [value,Quadratic.gramian,Quadratic.mat,Matrix.diagonal_apply,apply_ite Rat.cast]
  · funext i
    simp [Quadratic.lin,Quadratic.mat,mulVec,dotProduct]
  · simp [Quadratic.eval,Quadratic.mat,Quadratic.lin,mulVec,dotProduct]

theorem aligned (p : Phi d) (w x : Vec d) :
    Quotient.Ambient.Matches (initial p w x).val w (-p.A) := by
  rw [initial_eq]
  constructor
  · rw [Quadratic.packet,p.real]
    simp [inv_pow]
  · rw [Quadratic.packet,p.imag]
    ext i j
    simp [DLog.RationalGeometry.castMatrix,Quadratic.mat]

theorem controlled (p : Phi d) (w x : Vec d) (nz : ∀ i, w i ≠ 0) (small : ∀ i j, |p.A i j| ≤ 2) :
    (initial p w x).val.Controls (control w) := by
  rw [initial_eq]
  constructor
  · intro i
    rw [Quadratic.packet,p.real,diagonal_apply_eq]
    exact (axis_control w i).2
  · intro i
    have eq : (Matrix.diagonal (fun i => ((w i:ℝ)^2)⁻¹))⁻¹ =
        Matrix.diagonal (fun i => (w i:ℝ)^2) := by
      apply Matrix.inv_eq_right_inv
      rw [diagonal_mul_diagonal]
      have u (i) : ((w i:ℝ)^2)⁻¹ * (w i:ℝ)^2 = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast nz i))
      simp [u]
    rw [Quadratic.packet,p.real,eq,diagonal_apply_eq]
    exact (axis_control w i).1
  · intro i j
    rw [Quadratic.packet,p.imag,Matrix.neg_apply,abs_neg]
    have a : |p.mat i j| ≤ (2:ℝ) := by
      simp only [Quadratic.mat,Matrix.map_apply]
      exact_mod_cast small i j
    exact a.trans (by exact_mod_cast (Nat.le_add_right 2 (∑ i, axisLimit w i)))

def gain (p : QPacket (Fin d)) := d * Parameters.bits p.common

theorem clears (p : QPacket (Fin d)) : Packet.Clears p.common p.val.H := by
  intro i j
  exact (QPacket.pair_clean (p.H i j) _).mpr
    ⟨p.scaled_entry (.inl (.inl (i,j))),p.scaled_entry (.inl (.inr (i,j)))⟩

theorem gain_bound (p : QPacket (Fin d)) (h : p.val.Valid)
    {F : Frame (Fin d)} {l : QPacket.Word d} (hq : (F.walk l).q = 0)
    (hu : IsUnit (F.walk l).p.det) :
    ‖(p.val.transform l).1‖ ≤ (2:ℝ)^(gain p) := by
  have z := Packet.bounded_multiplier h hq hu p.common_pos (clears p)
  rw [Fintype.card_fin] at z
  unfold gain
  rw [mul_comm,pow_mul]
  exact z.trans (pow_le_pow_left₀ (by positivity) (power_bound _) _)

end ECDLP.Numerics
