import Review.formal.GroupRAMEncoding
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Finite.GaloisField

/-!
Coverage of the finite-field input promise. Existence of a presentation
or an isomorphism is a mathematical statement. Neither construction is
required of a program which receives power-basis coefficients.
-/
namespace ECDLP.RAM.Extension
set_option autoImplicit false
open GroupReduction Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def coefficients (f : (ZMod p)[X]) : Vector (ZMod p) (f.natDegree-1+1) :=
  Vector.ofFn fun i => -f.coeff i.val

theorem presents (f : (ZMod p)[X]) (monic : f.Monic) (irr : Irreducible f) :
    PolynomialField.Presentation (coefficients f) f :=
  ⟨monic,irr,(Nat.sub_add_cancel irr.natDegree_pos).symm,fun _ => Vector.getElem_ofFn _⟩

def fromMonic (f : (ZMod p)[X]) (monic : f.Monic) (irr : Irreducible f) : Extension :=
  ⟨p,f.natDegree-1,coefficients f,hp.out,⟨f,presents f monic irr⟩⟩

theorem fromMonic_card (f : (ZMod p)[X]) (monic : f.Monic) (irr : Irreducible f) :
    (fromMonic f monic irr).q = p^f.natDegree := by
  change p^(f.natDegree-1+1)=_
  rw [Nat.sub_add_cancel irr.natDegree_pos]

noncomputable def fromMonic_equiv (f : (ZMod p)[X]) (monic : f.Monic) (irr : Irreducible f) :
    AdjoinRoot f ≃+* (fromMonic f monic irr).K :=
  (presents f monic irr).equiv

theorem every_degree (p n : ℕ) [Fact p.Prime] (h : 0 < n) :
    ∃ f : (ZMod p)[X], f.Monic ∧ Irreducible f ∧ f.natDegree=n := by
  let u := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p n)
  exact ⟨minpoly (ZMod p) u.gen,minpoly.monic u.isIntegral_gen,minpoly.irreducible u.isIntegral_gen,
    u.natDegree_minpoly.trans (u.finrank.symm.trans (GaloisField.finrank p h.ne'))⟩

theorem represents (K : Type*) [Field K] [Finite K] :
    ∃ F : Extension, Nat.card K = F.q ∧ Nonempty (K ≃+* F.K) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨p,_,n,prime,size⟩ := FiniteField.card' K
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨f,h,g,m⟩ := every_degree p n n.pos
  let F := fromMonic f h g
  have a : Nat.card K = F.q := by
    rw [Nat.card_eq_fintype_card,size,← m]
    exact (fromMonic_card f h g).symm
  let : Fintype F.K := Fintype.ofFinite F.K
  refine ⟨F,a,⟨FiniteField.ringEquivOfCardEq ?_⟩⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,a]
  exact (PolynomialField.size F.c).symm

end ECDLP.RAM.Extension
