import Review.formal.ProblemStatement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Independent statement for sharp quadratic exponential sums
Use only Mathlib and the pair, natural and Turing machine definitions of
the Mathlib-only problem. In particular the sum below has no dependency
on any implementation of a Gaussian approximation.
-/
namespace SharpQuadraticSum
set_option autoImplicit false
open EllipticLogarithm Turing

def integer (z : ℤ) := pair (nat z.toNat) (nat (-z).toNat)
def rational (a : ℚ) := pair (integer a.num) (nat a.den)
def vec {α : Type} {d : ℕ} (f : α → List Bool) (v : Fin d → α) :=
  (List.ofFn v).foldr (fun a s => pair (f a) s) (nat 0)

variable {d : ℕ}
def request (t : ℕ) (A : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ)
    (c : ℚ) (a B : Fin d → ℤ) :=
  pair (nat d) (pair (nat t) (pair (vec (vec rational) A) (pair (vec rational v)
    (pair (rational c) (pair (vec integer a) (vec integer B))))))

noncomputable def exactValue (A : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ)
    (c : ℚ) (a B : Fin d → ℤ) : ℂ :=
  ∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + B i)),
    let phase : ℝ := (∑ i, (x i:ℝ) * ∑ j, (A i j:ℝ) * (x j:ℝ)) / 2 +
      (∑ i, (v i:ℝ) * (x i:ℝ)) + c
    Complex.exp (2 * (Real.pi:ℂ) * Complex.I * phase)

/-- The precision exponent t is charged by value. The axes are arbitrary
integer intervals. Both rational components must meet a joint error bound. -/
def statement : Prop :=
  ∃ (m n : ℕ) (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D : ℕ),
  ∀ (d t : ℕ) (A : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ) (c : ℚ)
    (a B : Fin d → ℤ), (∀ i j, A i j = A j i) → (∀ i, 0 < B i) →
  let x := request t A v c a B
  let L := x.length + t + 2
  ∃ (u w : ℚ) (steps S : ℕ),
    ‖exactValue A v c a B - ((u:ℂ) + (w:ℂ)*Complex.I)‖ ≤ 1/(2:ℝ)^t ∧
    steps ≤ L^(C*(d+1)) ∧ S+1 ≤ L^D ∧
    run M x (pair (rational u) (rational w)) steps S

end SharpQuadraticSum
