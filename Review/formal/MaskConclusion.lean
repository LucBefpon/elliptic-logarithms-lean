import Review.formal.MaskBilinear

/-!
# Lower bound for a fixed bilinear mask, with symmetric input phases

The test phases vary over all symmetric quadratic probes on a common
grid. No assumption is made on the coefficients of the fixed mask
summands, beyond their separate affinity and rectangular support. A
one-sided test with arbitrary dependence of the mask on the first copy
is in `ECDLP.Mask.real_obstruction`.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Complex

variable {D T : Type} {B M k : ℕ} [Fintype D] [DecidableEq D] [Fintype T]
variable (A : T → Bilinear D B) (base : Pairs D B → ℂ)

theorem symmetric_obstruction (hk : 0 < k) (hB : 16*k^2 ≤ B) (hM : 2*B^2 ≤ M)
    (unit : ∀ p, ‖base p‖ = 1) (hs : ∀ p, base p.swap = base p)
    (good : ∀ a : Cube (Coordinates D) M,
      ‖doubled (fun j => (A j).atom) base symProbe a - diagonal base symProbe a‖ ≤ 1/2) :
    k^Fintype.card D ≤ 4*Fintype.card T := by
  have r := symmetric_bound (reflect A) base hk hB hM unit hs (reflect_symmetric A)
    (fun a => by rw [reflect_doubled A base hs a]; exact good a)
  rw [Fintype.card_sum] at r
  omega

theorem symmetric_real_obstruction (hk : 0 < k) (hB : 16*k^2 ≤ B) (hM : 2*B^2 ≤ M)
    (unit : ∀ p, ‖base p‖ = 1) (hs : ∀ p, base p.swap = base p)
    (good : ∀ a : Cube (Coordinates D) M, ∀ w ∈ ({1,I} : Finset ℂ),
      |(w * (doubled (fun j => (A j).atom) base symProbe a -
        diagonal base symProbe a)).re| ≤ 1/4) :
    k^Fintype.card D ≤ 4*Fintype.card T := by
  apply symmetric_obstruction A base hk hB hM unit hs
  intro a
  have r := good a 1 (by simp)
  have s := good a I (by simp)
  rw [one_mul] at r
  rw [I_mul_re,abs_neg] at s
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

end ECDLP.Mask
end
