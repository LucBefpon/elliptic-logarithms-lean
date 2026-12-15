import Review.formal.ProblemStatement
import Review.formal.GroupFixedMachine
import Review.formal.GroupWireCode

/-! Agreement of the external Mathlib specification with the actual fixed-width tape. -/
namespace EllipticLogarithm
set_option autoImplicit false
open Polynomial WeierstrassCurve Turing
open ECDLP ECDLP.RAM
open ECDLP.BitStacks (binaryWord)
open ECDLP.Verified

theorem digits (x : ℕ) :
    x.bits.flatMap (fun b => [true,b]) ++ [false] = Wire.magnitude x := by
  induction x using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits,Wire.magnitude];rfl
  | bit b x nz ih =>
    rw [Nat.bits_append_bit _ _ nz,List.flatMap_cons,List.append_assoc,ih]
    cases b with
    | false =>
      have ne : x ≠ 0 := fun h => Bool.noConfusion (nz h)
      change _ = Wire.magnitude (2*x)
      conv_rhs => rw [Wire.magnitude]
      rw [ite_eq_right (by omega),show 2*x/2=x by omega,
        show 2*x%2=0 by omega]
      rfl
    | true =>
      change _ = Wire.magnitude (2*x+1)
      conv_rhs => rw [Wire.magnitude]
      rw [ite_eq_right (by omega),show (2*x+1)/2=x by omega,
        show (2*x+1)%2=1 by omega]
      rfl

theorem number (x : ℕ) : binaryWord (.n x) = nat x := by
  rw [Wire.number_eq,nat,digits]
  rfl

theorem joined (x y : Data) :
    binaryWord (.pair x y) = pair (binaryWord x) (binaryWord y) := Wire.pair_eq x y

theorem block_digits (F : Extension) (x : Fin F.degree → ZMod F.p)
    (y : ℕ → ZMod F.p) (e : ℕ) (degree : F.degree = e)
    (same : ∀ i, x i = y i.val) :
    binaryWord (Fixed.block F x) = block e y := by
  let v := fun j => Fixed.code F.p (y j).val
  have u : Fixed.block F x = Wire.vectorTree ((List.range e).map v) := by
    unfold Fixed.block table Wire.vectorTree
    apply congrArg pack
    apply List.ext_getElem
    · simp [degree]
    · intro i _ _
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,same,v]
  rw [u,Wire.vector_eq,block]
  generalize List.range e = l
  induction l with
  | nil => exact (Wire.number_eq 0).symm.trans (number 0)
  | cons a l ih =>
    rw [List.map_cons,Wire.vector,List.foldr_cons,ih,
      ← Wire.number_eq,number]
    rfl

variable {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (h : f.Monic) [hf : Fact (Irreducible f)]

abbrev model := Extension.fromMonic f h hf.out

noncomputable abbrev coord : AdjoinRoot f ≃+* (model h).K :=
  Extension.fromMonic_equiv f h hf.out

theorem degree : (model h).degree = f.natDegree :=
  Nat.sub_add_cancel hf.out.natDegree_pos

theorem relation :
    binaryWord (Fixed.relation (model h)) =
      block f.natDegree (fun i => -f.coeff i) :=
  block_digits _ _ _ _ (degree h) (Extension.presents f h hf.out).rule

theorem coefficient (x : AdjoinRoot f) (i : Fin (model h).degree) :
    ((coord h) x).get i = (AdjoinRoot.modByMonicHom h x).coeff i.val := by
  have small : (AdjoinRoot.modByMonicHom h x).natDegree < (model h).degree := by
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.modByMonicHom_mk,degree]
    exact natDegree_modByMonic_lt _ h hf.out.ne_one
  have u := (Extension.presents f h hf.out).coeff _ small i
  rw [AdjoinRoot.mk_leftInverse h x] at u
  exact u

theorem value (x : AdjoinRoot f) :
    binaryWord (Fixed.value (F:=model h) (coord h x)) = fieldElement h x :=
  block_digits _ _ _ _ (degree h) (coefficient h x)

theorem curve (W : Affine (AdjoinRoot f)) :
    binaryWord (Fixed.curve (F:=model h) (W.map (coord h).toRingHom)) =
      pair (fieldElement h W.a₁) (pair (fieldElement h W.a₂) (pair (fieldElement h W.a₃)
        (pair (fieldElement h W.a₄) (fieldElement h W.a₆)))) := by
  unfold Fixed.curve
  simp only [joined,←value]
  rfl

variable {W : Affine (AdjoinRoot f)}

theorem atPoint (P : W.Point) :
    binaryWord (Fixed.point (F:=model h) (Presentation.points (coord h).toRingHom W P)) =
      point h P := by
  cases P with
  | zero =>
    change binaryWord (Data.pair (.n 0) (.pair (Fixed.value (F:=model h) 0)
      (Fixed.value (F:=model h) 0))) = _
    rw [joined,joined,number,point,←value,map_zero]
  | some x y _ =>
    change binaryWord (Data.pair (.n 1) (.pair (Fixed.value (F:=model h) (coord h x))
      (Fixed.value (F:=model h) (coord h y)))) = _
    rw [joined,joined,number,value,value,point]

theorem input_eq [W.IsElliptic] (P Q : W.Point) :
    Conclusion.query Fixed.input (Presentation.instanceOf (F:=model h) (coord h) P Q) =
      input h W P Q := by
  unfold Conclusion.query Fixed.input Presentation.instanceOf
  simp only [joined,number,degree,relation,curve,atPoint]
  rfl

end EllipticLogarithm
