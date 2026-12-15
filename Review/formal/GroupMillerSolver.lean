import Review.formal.GroupMillerPoint
import Review.formal.GroupSignedSolver

/-!
Closing the characteristic-digit interface on short elliptic curves.
The prime-field coordinate is read as the constant coefficient of the
ordinary polynomial representative. Its use on arbitrary field elements
is harmless because candidate logarithms are verified in the point group.
-/

namespace ECDLP.GroupReduction.Miller

open Polynomial
variable {p : ℕ}

/-- The size threshold used before calling the characteristic-p chain
excludes characteristics two and three. -/
lemma large_characteristic {B : ℕ} (h : Signed.threshold B (horizon B) < p) :
    3 < p := by
  have pos : 0 < (B+2)^2 := Nat.pow_pos (by omega)
  unfold Signed.threshold cutoff at h
  omega

variable [hp : Fact p.Prime]

section AnyBasis
variable {K : Type*} [Field K] [Finite K] [DecidableEq K] [CharP K p]
  {a b : K} [(curve a b).IsElliptic]

theorem solve_contract {B n : ℕ} (hB : 0 < B) (pos : 0 < n) (size : n ≤ 2^B)
    {P Q : (curve a b).Point} (killP : n • P = 0) (killQ : n • Q = 0)
    {decode : K → ℕ} (hd : ∀ k < p, decode (k : K) = k)
    {backend : Backend (curve a b).Point} (ok : Signed.MarkerSpec B p backend) :
    let answer := Signed.solve B p n (digit slope decode p) backend P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  Signed.solve_contract (pDigit := digit slope decode p) hB hp.out pos size killP killQ
    (fun h => digit_spec (large_characteristic h) decode hd) ok

end AnyBasis

noncomputable section
variable {f : (ZMod p)[X]}

/-- Reading the constant term of the polynomial-basis representative. -/
def constantTerm (monic : f.Monic) (x : AdjoinRoot f) : ℕ :=
  ((AdjoinRoot.modByMonicHom monic x).coeff 0).val

variable [irr : Fact (Irreducible f)]

theorem constantTerm_correct (monic : f.Monic) (k : ℕ) (hk : k < p) :
    constantTerm monic (k : AdjoinRoot f) = k := by
  have d : (C (k : ZMod p)).degree < f.degree := by
    apply degree_lt_degree
    rw [natDegree_C]
    exact irr.out.natDegree_pos
  rw [constantTerm, ← map_natCast (AdjoinRoot.of f), ← AdjoinRoot.mk_C,
    AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff monic).mpr d,
    coeff_C_zero, ZMod.val_natCast_of_lt hk]

/-- The only algorithmic input beyond a common annihilator and the
ordinary curve instance is the two-query marker backend. -/
theorem polynomial_basis_contract {a b : AdjoinRoot f} [(curve a b).IsElliptic]
    (monic : f.Monic) {B n : ℕ} (hB : 0 < B) (pos : 0 < n) (size : n ≤ 2^B)
    {P Q : (curve a b).Point} (killP : n • P = 0) (killQ : n • Q = 0)
    {backend : Backend (curve a b).Point} (ok : Signed.MarkerSpec B p backend) :
    let answer := Signed.solve B p n (digit slope (constantTerm monic) p) backend P Q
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
    {backend : Backend (curve a b).Point} (ok : Signed.MarkerSpec B p backend) :
    let answer := Signed.solve B p n (digit slope ZMod.val p) backend P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  solve_contract (decode := ZMod.val) hB pos size killP killQ (fun _ h => ZMod.val_natCast_of_lt h) ok

end
end ECDLP.GroupReduction.Miller
