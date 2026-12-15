import Review.formal.NumericalTile
import Review.formal.TateLaurentOracle

/-!
# The numerical interface, discharged
Every call is a finite calculation over integers and rational pairs.
The component estimates combine in absolute error, uniformly over all
histogram frequencies and all integral origins of the box.
-/
namespace ECDLP.Numerics
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Poisson DLog.Precision
open Complex Matrix Finset
open DLog.FastMatrix (tabulate tabulate_eq)

variable {d : ℕ}

def inputSize (B : Fin d → ℤ) := d + Parameters.bits (∑ i, (B i).natAbs)

theorem input_bounds (B : Fin d → ℤ) :
    Fintype.card (Fin d) ≤ inputSize B ∧ ∀ i, B i ≤ (2:ℤ)^(inputSize B) := by
  constructor
  · rw [Fintype.card_fin]
    exact Nat.le_add_right .. 
  · intro i
    have h : (B i).natAbs ≤ ∑ j, (B j).natAbs :=
      single_le_sum (f:=fun j => (B j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have t := (h.trans (Nat.le_succ _)).trans (Parameters.floor _)
    have u : (B i).natAbs ≤ 2^inputSize B := t.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    apply (le_abs_self _).trans
    rw [←Int.natCast_natAbs]
    exact_mod_cast u

def materialize (p : Phi d) : Phi d where
  A := tabulate p.A
  symm := by rw [tabulate_eq,p.symm]
  b := (QPacket.storeVec p.b).get
  c := p.c

theorem materialize_eq (p : Phi d) : materialize p = p := by
  have h : (QPacket.storeVec p.b).get = p.b := by funext i;simp [QPacket.storeVec]
  simp [materialize,h]

def sharp : FourierBox.TableOracle :=
  fun lo B _ p => Stream.pack 4 (mixture (materialize p) (inputSize B) lo B 6)

theorem sharp_error (lo B : Fin d → ℤ) (T : ℕ) (p : Phi d)
    (hb : ∀ i, 0 < B i) (small : ∀ i j, |p.A i j| ≤ 2) :
    |(sharp lo B T p:ℝ)-16*(∑ y ∈ Poisson.box lo B, p.twist y).re| ≤ 4 := by
  let s := (∑ y ∈ Poisson.box lo B, p.twist y).re
  let a := (p.approximation (inputSize B) lo B).re
  let b := mixture p (inputSize B) lo B 6
  have h := p.sharp_box (inputSize B) lo B (input_bounds B).1 hb (input_bounds B).2
  have h₁ : |s-a| ≤ eps 8 := by
    unfold s a
    rw [←sub_re]
    exact (abs_re_le_norm _).trans (h.trans (by
      rw [←eps_eq]; exact eps_anti (by omega)))
  have h₂ : |a-(b:ℝ)| ≤ eps 6 := mixture_error p (inputSize B) lo B 6 hb small
  have h₃ := Stream.pack_error 4 b
  rw [sharp,materialize_eq]
  change |(Stream.pack 4 b:ℝ) - 16*s| ≤ 4
  norm_num [eps,abs_le] at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith

def compute : FourierBox.Oracle := FourierBox.asOracle sharp

theorem accurate : FourierBox.Accurate compute := by
  intro d lo B T F j a pos size
  apply sharp_error lo B T (Polar.phase F T j a) size
  intro i k
  have h := (Polar.small (Polar.twisted F j a) pos).1 i k
  rw [Polar.phase,abs_of_nonneg h.1]
  exact h.2.le

end ECDLP.Numerics
