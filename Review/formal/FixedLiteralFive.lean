import Review.formal.FixedLiteralEncoding

/-!
# A sign-sensitive field description

Over 𝔽₅ the modulus X - 4 has constant coefficient 1. The request must
carry 4 in its place and use a marker above three residue bits. On the curve
y² = x³ + x take both points to be (2,0), of order two and logarithm one.
-/

namespace EllipticLogarithm.FixedLiteral
set_option autoImplicit false
open ECDLP.Wire (Record Canonical)
open ECDLP.Literal (eOne)
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

def small5 : Record :=
  ⟨5,1,[4],[0],[0],[0],[1],[0],some ([2],[0]),some ([2],[0])⟩

instance : Fact small5.p.Prime := ⟨by change Nat.Prime 5; decide⟩

theorem modulus5 : small5.modulus = X - C 4 := by
  change X^1 - ECDLP.Wire.polynomial small5.p [4] = X - C 4
  simp [ECDLP.Wire.polynomial]

theorem signed5 : small5.modulus.coeff 0 = 1 ∧ -small5.modulus.coeff 0 = 4 := by
  rw [modulus5,coeff_sub,coeff_X_zero,coeff_C_zero]
  decide

instance : Fact (Irreducible small5.modulus) := by
  constructor
  rw [modulus5]
  exact irreducible_X_sub_C _

instance : CharP small5.K 5 :=
  CharP.of_ringHom_of_ne_zero (AdjoinRoot.of small5.modulus) 5 (by decide)

theorem zero5 : small5.element [0] = 0 := by simpa using eOne small5 0
theorem one5 : small5.element [1] = 1 := by simpa using eOne small5 1

theorem smooth5 : small5.curve.Δ ≠ 0 := by
  have a : small5.curve.a₁ = 0 := zero5
  have b : small5.curve.a₂ = 0 := zero5
  have c : small5.curve.a₃ = 0 := zero5
  have d : small5.curve.a₄ = 1 := one5
  have e : small5.curve.a₆ = 0 := zero5
  have ne : (64 : small5.K) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff small5.K 5 64).not.mpr (by decide)
  norm_num [Δ,b₂,b₄,b₆,a,b,c,d,e,ne]

theorem on5 : small5.OnCurve small5.P := by
  change small5.OnCurve (some ([2],[0]))
  rw [Record.OnCurve]
  refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
  have b : small5.element small5.a₂ = 0 := zero5
  have d : small5.element small5.a₄ = 1 := one5
  have e : small5.element small5.a₆ = 0 := zero5
  have x : small5.element [2] = 2 := eOne small5 2
  have t : (10 : small5.K) = 0 := by
    simpa using (CharP.cast_eq_zero_iff small5.K 5 10).mpr (by decide)
  norm_num [zero5,x,b,d,e]
  exact t.symm

theorem valid5 : small5.Valid where
  prime := Fact.out
  positive := by decide
  relation := by unfold Canonical; decide
  irreducible := Fact.out
  a₁ := by unfold Canonical; decide
  a₂ := by unfold Canonical; decide
  a₃ := by unfold Canonical; decide
  a₄ := by unfold Canonical; decide
  a₆ := by unfold Canonical; decide
  smooth := smooth5
  base := on5
  target := on5

noncomputable def P5 := valid5.actual small5.P valid5.base

theorem order5 : addOrderOf P5 = 2 := by
  apply addOrderOf_eq_prime _ (Point.some_ne_zero _)
  rw [two_smul ℕ P5]
  apply Point.add_self_of_Y_eq
  have a : small5.curve.a₁ = 0 := zero5
  have c : small5.curve.a₃ = 0 := zero5
  simp [Affine.negY,a,c,zero5]

end EllipticLogarithm.FixedLiteral
