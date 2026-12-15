import Review.formal.GroupWireSound

/-!
# Exact coverage of the raw record grammar

The promises on the ordinary lists suffice to construct a unique typed
problem with that bit string. The isomorphism is the coefficient map for
the prescribed polynomial, without any freedom to change the basis.
-/
namespace ECDLP.Wire.Record.Valid
set_option autoImplicit false
open RAM WeierstrassCurve
variable {r : Record} (h : Valid r)

noncomputable def field : Extension :=
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  Extension.fromMonic r.modulus (monic h.relation.1) h.irreducible

theorem degree : h.field.degree = r.degree := by
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  change r.modulus.natDegree-1+1 = r.degree
  rw [degree_eq h.positive h.relation.1,Nat.sub_add_cancel h.positive]

theorem size : h.field.q = r.p^r.degree := by
  rw [Extension.q,h.degree]
  rfl

noncomputable def iso : r.K ≃+* h.field.K :=
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  Extension.fromMonic_equiv r.modulus (monic h.relation.1) h.irreducible

include h in
theorem card : Nat.card r.K = r.p^r.degree := by
  rw [Nat.card_congr h.iso.toEquiv,←h.size]
  exact GroupReduction.PolynomialField.size _

theorem coefficient (l : Coefficients) (ok : Canonical r.p r.degree l)
    (i : Fin h.field.degree) :
    (h.iso (r.element l)).get i = (polynomial r.p l).coeff i.val := by
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  have small : (polynomial r.p l).natDegree < h.field.degree := by
    rw [h.degree]
    exact degree_bound _ h.positive ok.1
  exact (Extension.presents r.modulus (monic h.relation.1) h.irreducible).coeff _ small i

theorem element_list (l : Coefficients) (ok : Canonical r.p r.degree l) :
    vectorOf (h.iso (r.element l)) = l := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans (h.degree.trans ok.1.symm)
  intro i a b
  simp only [vectorOf,residues,List.getElem_ofFn,h.coefficient _ ok,coeff,
    List.getD_eq_getElem _ _ b]
  exact ZMod.val_natCast_of_lt (ok.2 _ (List.getElem_mem _))

theorem relation_list : relationOf h.field = r.relation := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans (h.degree.trans h.relation.1.symm)
  intro i a b
  have lt : i < r.degree := b.trans_eq h.relation.1
  simp only [relationOf,residues,List.getElem_ofFn]
  simp only [field,Extension.fromMonic,Extension.coefficients,Vector.getElem_ofFn]
  rw [coeff_below lt,coeff,List.getD_eq_getElem _ _ b]
  exact ZMod.val_natCast_of_lt (h.relation.2 _ (List.getElem_mem _))

noncomputable def point :
    (P : Coordinates) → r.OnCurve P → (r.curve.map h.iso.toRingHom).Point
  | none, _ => .zero
  | some (x,y), ok =>
    .some (h.iso (r.element x)) (h.iso (r.element y))
      ((r.curve.map_nonsingular (f:=h.iso.toRingHom) h.iso.injective _ _).mpr
        ((Affine.equation_iff_nonsingular_of_Δ_ne_zero h.smooth).mp
          ((equation x y).mp ok).2.2))

theorem point_list (P : Coordinates) (ok : r.OnCurve P) : pointOf (h.point P ok) = P := by
  rcases P with _ | ⟨x,y⟩
  · rfl
  · obtain ⟨a,b,_⟩ := (equation x y).mp ok
    simp only [point,pointOf,h.element_list x a,h.element_list y b]

theorem elliptic : (r.curve.map h.iso.toRingHom).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,WeierstrassCurve.map_Δ,isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ h.iso.injective).mpr h.smooth

noncomputable def problem : Problem :=
  ⟨h.field,r.curve.map h.iso.toRingHom,h.elliptic,h.point r.P h.base,h.point r.Q h.target⟩

theorem recovers : record h.problem = r := by
  change Record.mk r.p h.field.degree (relationOf h.field)
    (vectorOf (h.iso (r.element r.a₁))) (vectorOf (h.iso (r.element r.a₂)))
    (vectorOf (h.iso (r.element r.a₃))) (vectorOf (h.iso (r.element r.a₄)))
    (vectorOf (h.iso (r.element r.a₆))) (pointOf (h.point r.P h.base))
    (pointOf (h.point r.Q h.target)) = _
  rw [h.degree,h.relation_list,h.element_list _ h.a₁,h.element_list _ h.a₂,
    h.element_list _ h.a₃,h.element_list _ h.a₄,h.element_list _ h.a₆,h.point_list,h.point_list]

theorem query : BitStacks.binaryWord h.problem.input = input r := by
  rw [←record_bits,h.recovers]

end ECDLP.Wire.Record.Valid

namespace ECDLP.Wire
set_option autoImplicit false
open RAM

theorem coverage (r : Record) :
    r.Valid ↔ ∃! i : Problem, BitStacks.binaryWord i.input = input r := by
  constructor
  · intro h
    exact ⟨h.problem,h.query,fun _ e => Problem.compact_injective (e.trans h.query.symm)⟩
  · rintro ⟨i,e,_⟩
    rw [←record_bits] at e
    exact input_injective e ▸ record_valid i

#print axioms coverage
#print axioms Record.Valid.coefficient

end ECDLP.Wire
