import Review.formal.GroupBlockEval
import Review.formal.GroupTraceTrial
import Review.formal.GroupLongDigit

/-!
A coefficient-vector realization of the input field. A vector c gives
the relation X^(n+1) = sum c[i] X^i. Irreducibility is an input promise
and does not have to be decided by the solver. No polynomial quotient
operation or enumeration of the field is used by the inverse.
-/
namespace ECDLP.GroupReduction.PolynomialField
open Trace Polynomial

variable {p n : ℕ} [hp : Fact p.Prime] {c : Vector (ZMod p) (n+1)}
  {f : (ZMod p)[X]}

/-- The promise about the defining polynomial is a proposition. -/
structure Presentation (c : Vector (ZMod p) (n+1)) (f : (ZMod p)[X]) : Prop where
  monic : f.Monic
  irreducible : Irreducible f
  degree : f.natDegree = n+1
  rule : ∀ i : Fin (n+1), c[i.val] = -f.coeff i.val

def Valid (c : Vector (ZMod p) (n+1)) : Prop := ∃ f, Presentation c f

def words (c : Vector (ZMod p) (n+1)) : Block c ≃ (Fin (n+1) → ZMod p) where
  toFun := Block.get
  invFun := Block.make
  left_inv _ := Block.ext (fun i => Block.get_make _ i)
  right_inv _ := funext (Block.get_make _)

lemma finite (c : Vector (ZMod p) (n+1)) : Finite (Block c) :=
  Finite.of_injective _ (words c).injective

omit hp in
lemma size (c : Vector (ZMod p) (n+1)) : Nat.card (Block c) = p^(n+1) := by
  rw [Nat.card_congr (words c),Nat.card_fun,Nat.card_zmod,Nat.card_fin]

lemma characteristic (c : Vector (ZMod p) (n+1)) : CharP (Block c) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (Block c)) p hp.out.ne_zero

namespace Presentation
variable (h : Presentation c f)
include h

lemma root : f.eval₂ (algebraMap (ZMod p) (Block c)) (Block.root c) = 0 := by
  apply Block.annihilation h.degree
  intro i
  have top : f.coeff (n+1) = 1 := by rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]
  rw [h.rule,top,div_one]

noncomputable def hom : AdjoinRoot f →+* Block c :=
  AdjoinRoot.lift _ _ h.root

lemma hom_bijective : Function.Bijective h.hom := by
  let : Fact (Irreducible f) := ⟨h.irreducible⟩
  let : Finite (Block c) := finite c
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨h.hom.injective,?_⟩
  rw [size,Nat.card_congr (AdjoinRoot.powerBasisAux' h.monic).equivFun.toEquiv,
    Nat.card_fun,Nat.card_zmod,Nat.card_fin,h.degree]

noncomputable def equiv : AdjoinRoot f ≃+* Block c :=
  RingEquiv.ofBijective h.hom h.hom_bijective

lemma coeff (g : (ZMod p)[X]) (small : g.natDegree < n+1) (i : Fin (n+1)) :
    (h.hom (AdjoinRoot.mk f g)).get i = g.coeff i.val := by
  rw [hom,AdjoinRoot.lift_mk]
  exact Block.get_eval small i

lemma pow_nonzero (x : Block c) (nz : x≠0) : x^(p^(n+1)-1) = 1 := by
  let : Fact (Irreducible f) := ⟨h.irreducible⟩
  let : Finite (Block c) := finite c
  let : Finite (AdjoinRoot f) := Finite.of_injective _ h.hom_bijective.1
  let : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  obtain ⟨y,rfl⟩ := h.hom_bijective.2 x
  have ynz : y≠0 := fun e => nz (by rw [e,map_zero])
  have card : Fintype.card (AdjoinRoot f) = p^(n+1) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr h.equiv.toEquiv,size]
  rw [← map_pow,← card,FiniteField.pow_card_sub_one_eq_one y ynz,map_one]

end Presentation

def inv (x : Block c) : Block c :=
  if x=0 then 0 else
  let k := p^(n+1)-2
  Raw.squareMultiply x (Raw.bits k) k

omit hp in
lemma inv_zero (c : Vector (ZMod p) (n+1)) : inv (0 : Block c) = 0 := by simp [inv]

lemma inv_mul (ok : Valid c) (x : Block c) (nz : x≠0) : x * inv x = 1 := by
  obtain ⟨f,h⟩ := ok
  have low : 2 ≤ p^(n+1) := hp.out.two_le.trans (Nat.le_self_pow (by omega) _)
  have room : p^(n+1)-2 < 2^Raw.bits (p^(n+1)-2) := Nat.lt_log2_self
  rw [inv,ite_eq_right nz]
  dsimp only
  rw [Raw.squareMultiply_eq x room, ← pow_succ', show p^(n+1)-2+1=p^(n+1)-1 by omega]
  exact h.pow_nonzero x nz

/-- The field operations use the existing dense ring and the explicit
inverse. Its correctness evidence is erased. -/
@[instance_reducible] def field (ok : Valid c) : Field (Block c) where
  inv := inv
  mul_inv_cancel := inv_mul ok
  inv_zero := inv_zero c
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

def decode (x : Block c) : ℕ := (x.get 0).val

lemma decode_lt (x : Block c) : decode x < p := ZMod.val_lt _

lemma decode_constants (k : ℕ) (small : k<p) : decode (k : Block c) = k := by
  rw [decode,← map_natCast (algebraMap (ZMod p) (Block c)),Algebra.algebraMap_eq_smul_one,
    Block.get_smul,Block.get_one,ite_eq_left rfl,smul_eq_mul,mul_one,
    ZMod.val_natCast_of_lt small]

lemma exponent_positive {b : ℕ} (room : 2*(p^(n+1)+1) ≤ 2^b) :
    0 < n+1 ∧ n+1 ≤ b ∧ p ≤ 2^b := by
  have exp := Nat.pow_le_pow_left hp.out.two_le (n+1)
  have base : p ≤ p^(n+1) := Nat.le_self_pow (by omega) _
  refine ⟨by omega,?_,by omega⟩
  by_contra! bad
  have := Nat.pow_lt_pow_right (by decide : 1<2) bad
  omega

end ECDLP.GroupReduction.PolynomialField
