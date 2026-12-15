import Review.formal.GroupWirePolynomial

/-!
# From a typed problem to the ordinary equation

No irreducible polynomial beyond the recorded relation can affect the
problem. Each coordinate list maps back to the precise original field
element. Every typed point gives a valid equation solution or infinity.
-/
namespace ECDLP.Wire
set_option autoImplicit false
open Polynomial WeierstrassCurve RAM GroupReduction GroupReduction.Trace

variable (i : Problem)

theorem defining_unique (f : (ZMod i.F.p)[X])
    (h : PolynomialField.Presentation i.F.c f) : f = (record i).modulus := by
  let r := record i
  let _ : Fact r.p.Prime := ⟨i.F.prime⟩
  have len : r.relation.length = r.degree := List.length_ofFn
  have deg : r.modulus.natDegree = r.degree := Record.degree_eq (Nat.succ_pos _) len
  have fd : f.natDegree = r.degree := h.degree
  ext j
  rcases lt_trichotomy j r.degree with lt | eq | gt
  · have u := Record.coeff_below (r:=r) lt
    have v := coeff_residues (fun k : Fin i.F.degree => i.F.c[k.val]) ⟨j,lt⟩
    have w : -r.modulus.coeff j = -f.coeff j :=
      u.trans (v.trans (h.rule ⟨j,lt⟩))
    exact (neg_injective w).symm
  · have a : f.coeff j = 1 := by rw [eq,←fd,coeff_natDegree,h.monic.leadingCoeff]
    have b : r.modulus.coeff j = 1 := by
      rw [eq,←deg,coeff_natDegree,(Record.monic len).leadingCoeff]
    exact a.trans b.symm
  · exact (coeff_eq_zero_of_natDegree_lt (fd.trans_lt gt)).trans
      (coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt)).symm

theorem presentation : PolynomialField.Presentation i.F.c (record i).modulus := by
  obtain ⟨f,h⟩ := i.F.valid
  rw [←defining_unique i f h]
  exact h

noncomputable def identify : (record i).K ≃+* i.F.K := (presentation i).equiv

theorem identify_element (x : i.F.K) :
    identify i ((record i).element (vectorOf x)) = x := by
  apply Block.ext
  intro j
  have d := degree_bound i.F.p (Nat.succ_pos i.F.n) (canonical x).1
  exact ((presentation i).coeff _ d j).trans (coeff_residues x.get j)

theorem identify_curve : (record i).curve.map (identify i).toRingHom = i.W := by
  exact WeierstrassCurve.ext (identify_element i i.W.a₁) (identify_element i i.W.a₂)
    (identify_element i i.W.a₃) (identify_element i i.W.a₄) (identify_element i i.W.a₆)

theorem identify_smooth : (record i).curve.Δ ≠ 0 := by
  intro z
  apply i.W.isUnit_Δ.ne_zero
  have eq := congrArg WeierstrassCurve.Δ (identify_curve i)
  rw [WeierstrassCurve.map_Δ,z,map_zero] at eq
  exact eq.symm

theorem identify_point (P : i.W.Point) : (record i).OnCurve (pointOf P) := by
  cases P with
  | zero => trivial
  | some x y h =>
    refine (Record.equation ..).mpr ⟨canonical x,canonical y,?_⟩
    apply ((record i).curve.map_equation (f:=(identify i).toRingHom)
      (identify i).injective _ _).mp
    change ((record i).curve.map (identify i).toRingHom).Equation
      (identify i ((record i).element (vectorOf x)))
      (identify i ((record i).element (vectorOf y)))
    rw [identify_curve,identify_element,identify_element]
    exact h.1

theorem record_valid : (record i).Valid where
  prime := i.F.prime
  positive := Nat.succ_pos _
  relation := residues_canonical (fun j : Fin i.F.degree => i.F.c[j.val])
  irreducible := (presentation i).irreducible
  a₁ := canonical i.W.a₁
  a₂ := canonical i.W.a₂
  a₃ := canonical i.W.a₃
  a₄ := canonical i.W.a₄
  a₆ := canonical i.W.a₆
  smooth := identify_smooth i
  base := identify_point i i.P
  target := identify_point i i.Q

#print axioms record_valid
#print axioms identify_element

end ECDLP.Wire
