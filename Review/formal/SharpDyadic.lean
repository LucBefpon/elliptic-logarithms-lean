import Review.formal.SharpStatement

/-!
# Both phase conventions with dyadic outputs and arbitrary sides

A nonpositive length makes the box empty. With no axes there is one
point. The output is given as the same pair of rationals as before.
They are dyadic with an explicitly bounded common denominator exponent.
-/
namespace SharpQuadraticSum
set_option autoImplicit false
open EllipticLogarithm Turing

variable {d : ℕ}

noncomputable def phaseSum (half : Bool) (A : Matrix (Fin d) (Fin d) ℚ)
    (v : Fin d → ℚ) (c : ℚ) (a B : Fin d → ℤ) : ℂ :=
  ∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + B i)),
    let square : ℝ := ∑ i, (x i:ℝ) * ∑ j, (A i j:ℝ) * (x j:ℝ)
    let phase : ℝ := (if half then square / 2 else square) + (∑ i, (v i:ℝ) * (x i:ℝ)) + c
    Complex.exp (2 * (Real.pi:ℂ) * Complex.I * phase)

theorem phaseSum_true (A : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ)
    (c : ℚ) (a B : Fin d → ℤ) :
    phaseSum true A v c a B = exactValue A v c a B := rfl

def dyadicStatement (half : Bool) : Prop :=
  ∃ (m n : ℕ) (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D E : ℕ),
  ∀ (d t : ℕ) (A : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ) (c : ℚ)
    (a B : Fin d → ℤ), (∀ i j, A i j = A j i) →
  let x := request t A v c a B
  let L := x.length + t + 2
  ∃ (u w : ℚ) (steps S k : ℕ) (s r : ℤ),
    u = (s:ℚ)/2^k ∧ w = (r:ℚ)/2^k ∧ k ≤ L^E ∧
    ‖phaseSum half A v c a B - ((u:ℂ) + (w:ℂ)*Complex.I)‖ ≤ 1/(2:ℝ)^t ∧
    steps ≤ L^(C*(d+1)) ∧ S+1 ≤ L^D ∧
    run M x (pair (rational u) (rational w)) steps S

/-- A separate finite machine is allowed for each convention. -/
def Dyadic.statement : Prop := ∀ half : Bool, dyadicStatement half

end SharpQuadraticSum
