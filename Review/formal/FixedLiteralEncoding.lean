import Review.formal.ProblemProof
import Review.formal.ProblemSanity
import Review.formal.LiteralExamples

/-!
# Independent fixed-width encoding of concrete records

Reduce the Mathlib polynomial quotient in the statement directly on coefficients.
The auxiliary list expression is computable, so the kernel can check literal bits.
The two point arguments can independently be the point at infinity.
-/

namespace EllipticLogarithm.FixedLiteral
set_option autoImplicit false
open Polynomial
open ECDLP.Wire (Record Coefficients Coordinates Canonical)

def vector (p : ℕ) (l : Coefficients) : List Bool :=
  l.foldr (fun a tail => pair (nat (a + 2^(p.log2+1))) tail) (nat 0)

def coordinates (r : Record) : Coordinates → List Bool
  | none =>
    let z := vector r.p (List.replicate r.degree 0)
    pair (nat 0) (pair z z)
  | some (x,y) => pair (nat 1) (pair (vector r.p x) (vector r.p y))

def encode (r : Record) (P Q : Coordinates) : List Bool :=
  let v := vector r.p
  let F := pair (nat r.p) (pair (nat r.degree) (v r.relation))
  let E := pair (v r.a₁) (pair (v r.a₂) (pair (v r.a₃) (pair (v r.a₄) (v r.a₆))))
  pair F (pair E (pair (coordinates r P) (coordinates r Q)))

private theorem block_eq {p e : ℕ} (c : ℕ → ZMod p) {l : Coefficients}
    (ok : Canonical p e l)
    (coeff : ∀ i < e, c i = (ECDLP.Wire.polynomial p l).coeff i) :
    block e c = vector p l := by
  have eq : (List.range e).map (fun i => (c i).val) = l := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,ok.1]
    intro i _ hi
    rw [List.getElem_map,List.getElem_range,coeff i (hi.trans_eq ok.1),ECDLP.Wire.coeff,
      List.getD_eq_getElem _ _ hi]
    exact ZMod.val_natCast_of_lt (ok.2 _ (List.getElem_mem _))
  rw [vector,←eq,List.foldr_map]
  rfl

variable {r : Record} (h : r.Valid)

abbrev monic : r.modulus.Monic := Record.monic h.relation.1

include h in
theorem degree_eq : r.modulus.natDegree = r.degree := by
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  exact Record.degree_eq h.positive h.relation.1

theorem element_eq (l : Coefficients) (ok : Canonical r.p r.degree l) :
    fieldElement (monic h) (r.element l) = vector r.p l := by
  let _ : Fact r.p.Prime := ⟨h.prime⟩
  have lt : (ECDLP.Wire.polynomial r.p l).degree < r.modulus.degree := by
    rw [degree_eq_natDegree (monic h).ne_zero,degree_eq h,←ok.1]
    exact ECDLP.Wire.degree_lt _ _
  rw [fieldElement,Record.element,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (monic h)).mpr lt,degree_eq h]
  exact block_eq _ ok (fun _ _ => rfl)

theorem point_eq (P : Coordinates) (ok : r.OnCurve P) :
    point (monic h) (h.actual P ok) = coordinates r P := by
  rcases P with _ | ⟨x,y⟩
  · have z : fieldElement (monic h) 0 = vector r.p (List.replicate r.degree 0) := by
      rw [fieldElement,map_zero,degree_eq h]
      have eq : (List.range r.degree).map (fun _ => 0) = List.replicate r.degree (0 : ℕ) := by
        rw [List.map_const',List.length_range]
      rw [vector,←eq,List.foldr_map,block]
      simp only [coeff_zero,ZMod.val_zero]
    rw [Record.Valid.infinity,point,coordinates,z]
  · obtain ⟨a,b,_⟩ := (Record.equation x y).mp ok
    obtain ⟨_,heq⟩ := h.affine x y ok
    rw [heq,point,coordinates,element_eq h x a,element_eq h y b]

theorem input_record (P Q : Coordinates) (hp : r.OnCurve P) (hq : r.OnCurve Q) :
    input (monic h) r.curve (h.actual P hp) (h.actual Q hq) = encode r P Q := by
  have rel := block_eq (fun i => -r.modulus.coeff i) h.relation
    (fun _ hi => Record.coeff_below hi)
  simp only [input,encode,degree_eq h,rel,point_eq h]
  simp only [Record.curve,
    element_eq h _ h.a₁,element_eq h _ h.a₂,element_eq h _ h.a₃,
    element_eq h _ h.a₄,element_eq h _ h.a₆]

end EllipticLogarithm.FixedLiteral
