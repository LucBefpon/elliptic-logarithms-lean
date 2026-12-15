import Review.formal.GroupWireLists

/-!
# The ordinary mathematical interpretation of a list record

The polynomial of a list [a,b,c,...] is a + bX + cX² + ... . The relation
in the record gives X^degree minus this polynomial. All coefficients are
reduced residues in [0,p). The long equation and the two affine point
tests are in the ordinary quotient by this monic irreducible.
-/
namespace ECDLP.Wire
set_option autoImplicit false
open Polynomial WeierstrassCurve

noncomputable def polynomial (p : ℕ) : Coefficients → (ZMod p)[X]
  | [] => 0
  | a::l => C (a : ZMod p) + X * polynomial p l

theorem coeff (p : ℕ) (l : Coefficients) (i : ℕ) :
    (polynomial p l).coeff i = (l.getD i 0 : ZMod p) := by
  induction l generalizing i with
  | nil => simp [polynomial]
  | cons a l ih =>
    cases i with
    | zero =>
      rw [polynomial,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
      rfl
    | succ i =>
      rw [polynomial,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,ih]
      rfl

theorem degree_lt (p : ℕ) (l : Coefficients) : (polynomial p l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro i h
  rw [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none h,Option.getD_none,Nat.cast_zero]

theorem degree_bound {e : ℕ} (p : ℕ) {l : Coefficients} (pos : 0<e) (len : l.length=e) :
    (polynomial p l).natDegree < e := by
  by_cases z : polynomial p l = 0
  · rwa [z,natDegree_zero]
  rw [natDegree_lt_iff_degree_lt z,←len]
  exact degree_lt _ _

theorem coeff_residues {p e : ℕ} [NeZero p] (v : Fin e → ZMod p) (i : Fin e) :
    (polynomial p (residues v)).coeff i.val = v i := by
  rw [coeff,residues,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn,ZMod.natCast_zmod_val]

theorem residues_coeff {p e : ℕ} {l : Coefficients} (h : Canonical p e l) :
    residues (fun i : Fin e => (polynomial p l).coeff i.val) = l := by
  apply List.ext_getElem
  · rw [residues,List.length_ofFn,h.1]
  intro i a b
  simp only [residues,List.getElem_ofFn,coeff,List.getD_eq_getElem _ _ b]
  exact ZMod.val_natCast_of_lt (h.2 _ (List.getElem_mem _))

namespace Record

noncomputable def modulus (r : Record) : (ZMod r.p)[X] :=
  X^r.degree - polynomial r.p r.relation

abbrev K (r : Record) := AdjoinRoot r.modulus

noncomputable def element (r : Record) (l : Coefficients) : r.K :=
  AdjoinRoot.mk r.modulus (polynomial r.p l)

noncomputable def curve (r : Record) : Affine r.K :=
  ⟨r.element r.a₁,r.element r.a₂,r.element r.a₃,r.element r.a₄,r.element r.a₆⟩

def OnCurve (r : Record) : Coordinates → Prop
  | none => True
  | some (u,v) =>
    Canonical r.p r.degree u ∧ Canonical r.p r.degree v ∧
    let x := r.element u
    let y := r.element v
    y^2 + r.element r.a₁*x*y + r.element r.a₃*y =
      x^3 + r.element r.a₂*x^2 + r.element r.a₄*x + r.element r.a₆

structure Valid (r : Record) : Prop where
  prime : r.p.Prime
  positive : 0 < r.degree
  relation : Canonical r.p r.degree r.relation
  irreducible : Irreducible r.modulus
  a₁ : Canonical r.p r.degree r.a₁
  a₂ : Canonical r.p r.degree r.a₂
  a₃ : Canonical r.p r.degree r.a₃
  a₄ : Canonical r.p r.degree r.a₄
  a₆ : Canonical r.p r.degree r.a₆
  smooth : r.curve.Δ ≠ 0
  base : r.OnCurve r.P
  target : r.OnCurve r.Q

variable {r : Record}

theorem equation (u v : Coefficients) :
    r.OnCurve (some (u,v)) ↔ Canonical r.p r.degree u ∧ Canonical r.p r.degree v ∧
      r.curve.Equation (r.element u) (r.element v) := by
  rw [Affine.equation_iff]
  rfl

theorem monic (h : r.relation.length = r.degree) : r.modulus.Monic := by
  apply monic_X_pow_sub
  rw [←h]
  exact degree_lt _ _

theorem degree_eq [Fact r.p.Prime] (pos : 0<r.degree) (h : r.relation.length = r.degree) :
    r.modulus.natDegree = r.degree := by
  have lt := degree_bound r.p pos h
  rw [modulus,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rwa [natDegree_X_pow]

theorem coeff_below {i : ℕ} (hi : i < r.degree) :
    -r.modulus.coeff i = (polynomial r.p r.relation).coeff i := by
  rw [modulus,coeff_sub,coeff_X_pow,ite_eq_right hi.ne,zero_sub,neg_neg]

end Record
end ECDLP.Wire
