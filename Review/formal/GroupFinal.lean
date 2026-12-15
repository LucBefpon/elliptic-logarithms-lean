import Review.formal.GroupTateBackend
import Review.formal.GroupDenseSchoof
import Review.formal.GroupLongDigit

/-!
Unrestricted base point, target point and finite field, with a general
Weierstrass equation. Only the supplied bounded box evaluator remains
as a mathematical interface in the polynomial-basis theorem.
-/
namespace ECDLP.GroupReduction
open WeierstrassCurve

namespace RadixBox

variable {K : Type} [Field K] [DecidableEq K] {b p q : ℕ}
  {W : Affine K} [W.IsElliptic]

/-- Compute a common annihilator, split off small factors and the
characteristic, then issue only the prescribed box queries. -/
def solve (p q : ℕ) (decode : K → ℕ) (B : BoxBackend b W) (P Q : W.Point) : Answer :=
  Signed.Guarded.solve b p (Trace.Dense.schoof W p q b) (Miller.longDigit W decode p) B.queries P Q

/-- The order and least logarithm specification, including a complete
nonmembership decision. -/
def Solved (P Q : W.Point) (answer : Answer) : Prop :=
  answer.order = addOrderOf P ∧
  (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
  (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
  (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j)

theorem solve_contract [Finite K] [CharP K p] {decode : K → ℕ}
    (size : Nat.card K = q) (room : 2*(q+1) ≤ 2^b)
    (constants : ∀ k < p, decode (k:K) = k)
    {B : BoxBackend b W} (ok : ExactBoxes p B) (P Q : W.Point) :
    Solved P Q (solve p q decode B P Q) := by
  obtain ⟨pos,small,kill⟩ := Trace.Dense.schoof_correct (p:=p) W size room
  have hb : 0 < b := by
    by_contra! h
    rw [show b=0 by omega, pow_zero] at room
    omega
  let : Fintype K := Fintype.ofFinite K
  have prime := (Trace.characteristic_size K p).1
  let : Fact p.Prime := ⟨prime⟩
  exact box_contract (pDigit:=Miller.longDigit W decode p) hb prime pos small
    (kill P) (kill Q) (fun h => Miller.long_digit_spec W (Miller.large_characteristic h)
      decode constants) ok

open Polynomial
variable [prime : Fact p.Prime]

theorem solve_prime {W : Affine (ZMod p)} [W.IsElliptic]
    (room : 2*(p+1) ≤ 2^b) {B : BoxBackend b W} (ok : ExactBoxes p B)
    (P Q : W.Point) : Solved P Q (solve p p ZMod.val B P Q) :=
  solve_contract (Nat.card_zmod p) room (fun _ h => ZMod.val_natCast_of_lt h) ok P Q

variable {f : (ZMod p)[X]} [Fact (Irreducible f)]

theorem solve_polynomial_basis {W : Affine (AdjoinRoot f)} [W.IsElliptic]
    (monic : f.Monic) (room : 2*(p^f.natDegree+1) ≤ 2^b)
    {B : BoxBackend b W} (ok : ExactBoxes p B) (P Q : W.Point) :
    Solved P Q (solve p (p^f.natDegree) (Miller.constantTerm monic) B P Q) := by
  let : CharP (AdjoinRoot f) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) p prime.out.ne_zero
  let : Finite (AdjoinRoot f) := Finite.of_injective _
    (AdjoinRoot.powerBasisAux' monic).equivFun.injective
  have size : Nat.card (AdjoinRoot f) = p^f.natDegree := by
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux' monic).equivFun.toEquiv, Nat.card_fun,
      Nat.card_zmod, Nat.card_fin]
  exact solve_contract size room (Miller.constantTerm_correct monic) ok P Q

end RadixBox
end ECDLP.GroupReduction
