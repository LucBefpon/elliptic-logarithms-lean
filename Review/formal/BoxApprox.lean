import Review.formal.BoxPhase

/-!
# Arbitrary absolute precision for both components
The materialized input table is shared conceptually. Reconstructing it
for the second call is also charged in the compiled program.
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open Complex Matrix Finset ECDLP.Numerics DLog.Precision
open scoped Real
variable {d : ℕ}


def sizeArg (B : Fin d → ℤ) (t : ℕ) := inputSize B + t

def realPart (p : Phi d) (lo B : Fin d → ℤ) (t : ℕ) : ℚ :=
  mixture p (sizeArg B t) lo B (t+2)

def evaluate (p : Phi d) (lo B : Fin d → ℤ) (t : ℕ) : ℚ × ℚ :=
  (realPart (reduce p) lo B t,realPart (shifted (reduce p)) lo B t)

noncomputable def value (z : ℚ × ℚ) : ℂ := (z.1:ℂ) + (z.2:ℂ)*I

theorem realPart_error (p : Phi d) (lo B : Fin d → ℤ) (t : ℕ)
    (hb : ∀ i, 0 < B i) (small : ∀ i j, |p.A i j| ≤ 2) :
    |(exactSum p lo B).re - (realPart p lo B t:ℝ)| ≤ eps (t+1) := by
  let n := sizeArg B t
  have s : inputSize B ≤ n := Nat.le_add_right .. 
  have e := p.sharp_box n lo B ((input_bounds B).1.trans s) hb
    (fun i => ((input_bounds B).2 i).trans (pow_le_pow_right₀ (by norm_num) s))
  have a : |(exactSum p lo B).re - (p.approximation n lo B).re| ≤ eps (t+2) := by
    rw [←sub_re]
    apply (abs_re_le_norm _).trans
    apply e.trans
    rw [←eps_eq]
    exact eps_anti (by unfold n sizeArg; omega)
  have z := mixture_error p n lo B (t+2) hb small
  exact (abs_sub_le _ _ _).trans ((add_le_add a z).trans_eq (half_eps (t+1)))

theorem verified (p : Phi d) (lo B : Fin d → ℤ) (t : ℕ)
    (hb : ∀ i, 0 < B i) :
    ‖exactSum p lo B - value (evaluate p lo B t)‖ ≤ 1/(2:ℝ)^t := by
  have a := realPart_error (reduce p) lo B t hb (reduced p)
  have b := realPart_error (shifted (reduce p)) lo B t hb (reduced p)
  rw [exact_real] at a
  rw [exact_imag] at b
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [←eps_eq]
  simp [evaluate,value]
  exact (add_le_add a b).trans_eq (half_eps t)

#print axioms verified

end ECDLP.BoxSum

