import Review.formal.FixedLiteralEncoding

/-!
# A genuine quadratic extension

Let α satisfy α² = 1 + α over 𝔽₂. On y² + y = x³ + αx the point P = (0,0)
doubles to Q = (1 + α,0). The sum P + Q is -Q, so P has order five.
-/

namespace EllipticLogarithm.FixedLiteral
set_option autoImplicit false
open ECDLP.Wire (Record Canonical)
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

def small4 : Record :=
  ⟨2,2,[1,1],[0,0],[0,0],[1,0],[0,1],[0,0],some ([0,0],[0,0]),some ([1,1],[0,0])⟩

instance : Fact small4.p.Prime := ⟨by change Nat.Prime 2; decide⟩

theorem degree4 : small4.modulus.natDegree = 2 :=
  Record.degree_eq (r:=small4) (by decide) rfl

theorem irreducible4 : Irreducible small4.modulus := by
  have ne : small4.modulus ≠ 1 := by
    intro h
    have d := degree4
    rw [h,natDegree_one] at d
    contradiction
  have noRoot (x : ZMod 2) : ¬ (X^2 - ECDLP.Wire.polynomial 2 [1,1]).IsRoot x := by
    simp [IsRoot,ECDLP.Wire.polynomial]
  rw [(Record.monic (r:=small4) rfl).irreducible_iff_lt_natDegree_lt ne]
  intro g hg hd
  rw [degree4,Finset.mem_Ioc] at hd
  rw [hg.eq_X_add_C (by omega),←sub_neg_eq_add,←C_neg,dvd_iff_isRoot]
  exact noRoot _

instance : Fact (Irreducible small4.modulus) := ⟨irreducible4⟩

instance : CharP small4.K 2 :=
  CharP.of_ringHom_of_ne_zero (AdjoinRoot.of small4.modulus) 2 (by decide)

noncomputable def α : small4.K := AdjoinRoot.root small4.modulus

theorem square4 : α^2 = 1 + α := by
  have z := AdjoinRoot.mk_self (f:=small4.modulus)
  change AdjoinRoot.mk small4.modulus (X^2 - ECDLP.Wire.polynomial small4.p [1,1]) = 0 at z
  simp only [ECDLP.Wire.polynomial,Nat.cast_one,map_one,mul_zero,add_zero,mul_one,
    map_sub,map_pow,map_add,AdjoinRoot.mk_X,sub_eq_zero] at z
  exact z

theorem add4 (x : small4.K) : x + x = 0 := by
  rw [←two_mul,show (2 : small4.K) = 0 by simpa using CharP.cast_eq_zero small4.K 2,zero_mul]

theorem neg4 (x : small4.K) : -x = x := (eq_neg_iff_add_eq_zero.mpr (add4 x)).symm

theorem cube4 : α^3 = 1 := by
  rw [pow_succ,square4,add_mul,one_mul,←pow_two,square4,add_left_comm,add4,add_zero]

theorem extension4 : α ≠ 0 ∧ α ≠ 1 := by
  constructor
  · intro eq
    have h := cube4
    simp [eq] at h
  · intro eq
    have h := square4
    simp [eq,add4] at h

theorem zero4 : small4.element [0,0] = 0 := by
  simp [Record.element,ECDLP.Wire.polynomial]

theorem one4 : small4.element [1,0] = 1 := by
  simp [Record.element,ECDLP.Wire.polynomial]

theorem root4 : small4.element [0,1] = α := by
  simp [Record.element,ECDLP.Wire.polynomial,α]

theorem x4 : small4.element [1,1] = α^2 := by
  rw [square4]
  simp [Record.element,ECDLP.Wire.polynomial,α]

/-- Both the curve coefficient and the target's x-coordinate use the extension. -/
theorem outside4 (x : ZMod small4.p) :
    AdjoinRoot.of small4.modulus x ≠ small4.curve.a₄ ∧
    AdjoinRoot.of small4.modulus x ≠ small4.element [1,1] := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x
  have ne : (1 : small4.K) ≠ α^2 := by
    rw [square4]
    intro e
    exact extension4.1 (add_left_cancel (e.symm.trans (add_zero 1).symm))
  rw [show small4.curve.a₄ = α from root4,x4]
  rcases h with rfl | rfl
  · rw [map_zero]
    exact ⟨extension4.1.symm,(pow_ne_zero _ extension4.1).symm⟩
  · rw [map_one]
    exact ⟨extension4.2.symm,ne⟩

theorem smooth4 : small4.curve.Δ ≠ 0 := by
  rw [Δ_of_char_two]
  have a : small4.curve.a₁ = 0 := zero4
  have b : small4.curve.a₃ = 1 := one4
  simp [a,b]

theorem valid4 : small4.Valid where
  prime := Fact.out
  positive := by decide
  relation := by unfold Canonical; decide
  irreducible := irreducible4
  a₁ := by unfold Canonical; decide
  a₂ := by unfold Canonical; decide
  a₃ := by unfold Canonical; decide
  a₄ := by unfold Canonical; decide
  a₆ := by unfold Canonical; decide
  smooth := smooth4
  base := by
    change small4.OnCurve (some ([0,0],[0,0]))
    rw [Record.OnCurve]
    refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
    have a : small4.element small4.a₆ = 0 := zero4
    simp [zero4,a]
  target := by
    change small4.OnCurve (some ([1,1],[0,0]))
    rw [Record.OnCurve]
    refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
    have b : small4.element small4.a₂ = 0 := zero4
    have d : small4.element small4.a₄ = α := root4
    have e : small4.element small4.a₆ = 0 := zero4
    have u : (α^2)^3 = 1 := by rw [←pow_mul, Nat.mul_comm,pow_mul,cube4,one_pow]
    have v : α*α^2 = 1 := by rw [mul_comm,←pow_succ,cube4]
    simp [zero4,x4,b,d,e,u,v,add4]

theorem card4 : Nat.card small4.K = 4 := valid4.card

noncomputable def P4 := valid4.actual small4.P valid4.base
noncomputable def Q4 := valid4.actual small4.Q valid4.target

theorem pk4 : 2 • P4 = Q4 := by
  obtain ⟨_,hp⟩ := valid4.affine [0,0] [0,0] valid4.base
  obtain ⟨_,hq⟩ := valid4.affine [1,1] [0,0] valid4.target
  have a : small4.curve.a₁ = 0 := zero4
  have b : small4.curve.a₂ = 0 := zero4
  have c : small4.curve.a₃ = 1 := one4
  have d : small4.curve.a₄ = α := root4
  have y : small4.element [0,0] ≠ small4.curve.negY (small4.element [0,0])
      (small4.element [0,0]) := by simp [Affine.negY,a,c,zero4]
  rw [two_smul ℕ P4,show P4 = _ from hp,show Q4 = _ from hq,
    Point.add_self_of_Y_ne y,Point.some.injEq]
  have v : α*α^2 = 1 := by rw [mul_comm,←pow_succ,cube4]
  simp [Affine.addX,Affine.addY,Affine.slope,Affine.negAddY,Affine.negY,
    a,b,c,d,zero4,x4,v,neg4]

theorem plus4 : P4 + Q4 = -Q4 := by
  obtain ⟨_,hp⟩ := valid4.affine [0,0] [0,0] valid4.base
  obtain ⟨_,hq⟩ := valid4.affine [1,1] [0,0] valid4.target
  have a : small4.curve.a₁ = 0 := zero4
  have b : small4.curve.a₂ = 0 := zero4
  have n : small4.element [0,0] ≠ small4.element [1,1] := by
    rw [zero4,x4]
    exact (pow_ne_zero _ extension4.1).symm
  rw [show P4 = _ from hp,show Q4 = _ from hq,Point.add_of_X_ne n,Point.neg_some,
    Point.some.injEq,Affine.slope_of_X_ne n]
  simp [Affine.addX,Affine.addY,Affine.negAddY,Affine.negY,a,b,zero4,neg4]

theorem order4 : addOrderOf P4 = 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply addOrderOf_eq_prime _ (Point.some_ne_zero _)
  rw [show (5 : ℕ) = (1+2)+2 by rfl,add_nsmul,add_nsmul,one_smul ℕ P4,pk4,
    plus4]
  exact neg_add_cancel Q4

end EllipticLogarithm.FixedLiteral
