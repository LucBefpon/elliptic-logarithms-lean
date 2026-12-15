import Review.formal.GroupWireComplete
import Review.formal.GroupRAMCoverage

/-!
# Mathematical points in the quotient and the exact input language
-/
namespace ECDLP.Wire.Record.Valid
set_option autoImplicit false
open RAM Verified WeierstrassCurve
variable {r : Record} (h : Valid r)

noncomputable def actual : (P : Coordinates) → r.OnCurve P → r.curve.Point
  | none, _ => .zero
  | some (x,y), ok =>
    .some (r.element x) (r.element y)
      ((Affine.equation_iff_nonsingular_of_Δ_ne_zero h.smooth).mp
        ((equation x y).mp ok).2.2)

theorem infinity : h.actual none trivial = .zero := rfl

theorem affine (x y : Coefficients) (ok : r.OnCurve (some (x,y))) :
    ∃ valid, h.actual (some (x,y)) ok = .some (r.element x) (r.element y) valid := ⟨_,rfl⟩

include h in
theorem finite : Finite r.K := Finite.of_equiv h.field.K h.iso.symm.toEquiv

include h in
theorem nonsingular : r.curve.IsElliptic := by
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
  exact (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr h.smooth)

theorem actual_map (P : Coordinates) (ok : r.OnCurve P) :
    let _ : Fact r.p.Prime := ⟨h.prime⟩
    let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
    Presentation.points h.iso.toRingHom r.curve (h.actual P ok) = h.point P ok := by
  rcases P with _ | ⟨x,y⟩ <;> rfl

theorem presented :
    let _ : Fact r.p.Prime := ⟨h.prime⟩
    let _ : Fact (Irreducible r.modulus) := ⟨h.irreducible⟩
    let _ : r.curve.IsElliptic := h.nonsingular
    Presentation.instanceOf (F:=h.field) h.iso (h.actual r.P h.base)
      (h.actual r.Q h.target) = h.problem := by
  dsimp only [Presentation.instanceOf,problem]
  rw [h.actual_map,h.actual_map]

include h in
theorem lengths :
    Parameters.bits (r.p^r.degree) ≤ (input r).length^2 ∧
      (input r).length ≤ 128*Parameters.bits (r.p^r.degree) := by
  have a := h.problem.compact_length
  rw [h.query] at a
  rw [←h.size]
  exact a

end ECDLP.Wire.Record.Valid

namespace ECDLP.Wire
set_option autoImplicit false
open RAM

theorem language (s : List Bool) :
    (∃ r : Record, r.Valid ∧ input r = s) ↔
    (∃ i : Problem, BitStacks.binaryWord i.input = s) := by
  constructor
  · rintro ⟨r,h,rfl⟩
    exact ⟨h.problem,h.query⟩
  · rintro ⟨i,rfl⟩
    exact ⟨record i,record_valid i,record_bits i⟩

theorem unique_output {a b : ℕ} {x y : Option ℕ} :
    output a x = output b y ↔ a=b ∧ x=y := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩;rfl⟩
  obtain ⟨e,v,_⟩ := output_prefix (s:=[]) (t:=[]) (congrArg (· ++ []) h)
  exact ⟨e,v⟩

#print axioms language
#print axioms Record.Valid.presented
#print axioms Record.Valid.lengths

end ECDLP.Wire
