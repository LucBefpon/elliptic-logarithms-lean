import Review.formal.GroupGuarded
import Review.formal.GroupMillerSolver

/-!
The rank-two logarithm backend need only be correct on member inputs.
All other cases are settled by a direct point-group verification. The
large-characteristic digit computation is fully discharged here.
-/
namespace ECDLP.GroupReduction.Miller.Guarded

open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

section AnyBasis
variable {K : Type*} [Field K] [Finite K] [DecidableEq K] [CharP K p]
  {a b : K} [(curve a b).IsElliptic]

theorem solve_contract {B n : ℕ} (hB : 0 < B) (pos : 0 < n) (size : n ≤ 2^B)
    {P Q : (curve a b).Point} (killP : n • P = 0) (killQ : n • Q = 0)
    {decode : K → ℕ} (hd : ∀ k < p, decode (k : K) = k)
    {backend : Backend (curve a b).Point} (ok : Signed.Guarded.MarkerSpec B p backend) :
    let answer := Signed.Guarded.solve B p n (digit slope decode p) backend P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  Signed.Guarded.solve_contract (pDigit := digit slope decode p) hB hp.out pos size killP killQ
    (fun h => digit_spec (large_characteristic h) decode hd) ok

end AnyBasis

noncomputable section
variable {f : (ZMod p)[X]}

variable [irr : Fact (Irreducible f)]

/-- The only algorithmic input beyond a common annihilator and the
ordinary curve instance is the two-query marker backend. -/
theorem polynomial_basis_contract {a b : AdjoinRoot f} [(curve a b).IsElliptic]
    (monic : f.Monic) {B n : ℕ} (hB : 0 < B) (pos : 0 < n) (size : n ≤ 2^B)
    {P Q : (curve a b).Point} (killP : n • P = 0) (killQ : n • Q = 0)
    {backend : Backend (curve a b).Point} (ok : Signed.Guarded.MarkerSpec B p backend) :
    let answer := Signed.Guarded.solve B p n (digit slope (constantTerm monic) p) backend P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) := by
  let : CharP (AdjoinRoot f) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) p hp.out.ne_zero
  let : Finite (AdjoinRoot f) := Finite.of_injective _
    (AdjoinRoot.powerBasisAux' monic).equivFun.injective
  exact solve_contract (decode := constantTerm monic) hB pos size killP killQ (constantTerm_correct monic) ok

/-- For the prime field even the coordinate projection is immediate. -/
theorem prime_field_contract {a b : ZMod p} [(curve a b).IsElliptic]
    {B n : ℕ} (hB : 0 < B) (pos : 0 < n) (size : n ≤ 2^B)
    {P Q : (curve a b).Point} (killP : n • P = 0) (killQ : n • Q = 0)
    {backend : Backend (curve a b).Point} (ok : Signed.Guarded.MarkerSpec B p backend) :
    let answer := Signed.Guarded.solve B p n (digit slope ZMod.val p) backend P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  solve_contract (decode := ZMod.val) hB pos size killP killQ (fun _ h => ZMod.val_natCast_of_lt h) ok

end
end ECDLP.GroupReduction.Miller.Guarded
