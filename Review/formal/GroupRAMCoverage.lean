import Review.formal.GroupRAMPresentation
import Review.formal.Uniform

/-!
# Coverage of finite-field Weierstrass inputs

Transport from any field with a given power-basis presentation applies
the same embedding to each coefficient and coordinate. In particular
points at infinity and every nonsingular affine point are included.
This is a statement about representation. Converting an unspecified
black-box field into such a basis is outside the machine's task.
-/
namespace ECDLP.Verified
set_option autoImplicit false
open ECDLP.RAM ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open ECDLP.BitStacks.FiniteControl WeierstrassCurve WeierstrassCurve.Affine

namespace Presentation
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
  {W : Affine K} {F : Extension}

noncomputable def points (f : K →+* L) (W : Affine K) : W.Point →+ (W.map f).Point :=
  let _ : Algebra K L := f.toAlgebra
  Point.baseChange (W':=W) K L

theorem points_injective (f : K →+* L) (W : Affine K) :
    Function.Injective (points f W) := by
  let _ : Algebra K L := f.toAlgebra
  exact Point.map_injective (W':=W) (Algebra.ofId K L)

theorem finite_point (f : K →+* L) {x y : K} (h : W.Nonsingular x y) :
    points f W (.some x y h) =
      .some (f x) (f y) ((W.map_nonsingular f.injective x y).mpr h) := rfl

theorem infinity (f : K →+* L) (W : Affine K) : points f W 0 = 0 := rfl

def Statement {G : Type*} [AddCommGroup G] (P Q : G) (a : Answer) : Prop :=
  a.order = addOrderOf P ∧
  (a.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
  (∀ k, a.log? = some k ↔ k < a.order ∧ k • P = Q) ∧
  (∀ k, a.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j)

theorem reflect {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) (P Q : G) (a : Answer) :
    Statement (f P) (f Q) a ↔ Statement P Q a := by
  simp only [Statement,addOrderOf_injective f inj,AddSubgroup.mem_zmultiples_iff,
    ← map_zsmul,← map_nsmul,inj.eq_iff]

variable [W.IsElliptic]

noncomputable def instanceOf (φ : K ≃+* F.K) (P Q : W.Point) : Problem :=
  ⟨F,W.map φ.toRingHom,inferInstance,points φ.toRingHom W P,points φ.toRingHom W Q⟩

theorem iff_solved (φ : K ≃+* F.K) (P Q : W.Point) (a : Answer) :
    Solved (instanceOf (F:=F) φ P Q).P (instanceOf (F:=F) φ P Q).Q a ↔ Statement P Q a :=
  reflect (points φ.toRingHom W) (points_injective _ _) P Q a

theorem bits_eq (φ : K ≃+* F.K) (P Q : W.Point) :
    b (instanceOf (F:=F) φ P Q) = Parameters.bits (Nat.card K) := by
  rw [field_bits]
  exact congrArg Parameters.bits (Nat.card_congr φ.symm.toEquiv)

theorem transfer {record : Problem → RAM.Data} {T : Machine} {C A : ℕ}
    (h : Meets record T C A) (φ : K ≃+* F.K) (P Q : W.Point) :
    ∃ a : Answer, Statement P Q a ∧
      T.Realizes (input record (instanceOf (F:=F) φ P Q)) (output a)
        (2^(C*Parameters.width (Parameters.bits (Nat.card K))))
        ((Parameters.bits (Nat.card K)+1)^A/5) := by
  obtain ⟨a,ok,run⟩ := h (instanceOf (F:=F) φ P Q)
  rw [bits_eq φ P Q] at run
  exact ⟨a,(iff_solved φ P Q a).mp ok,run⟩

end Presentation

theorem input_injective : Function.Injective (input Problem.input) := by
  intro x y h
  simp only [input,BitStacks.binary_wire] at h
  exact Problem.input_injective (BitStacks.wire_injective h)

theorem header_injective : Function.Injective (input Problem.header) := by
  intro x y h
  simp only [input,BitStacks.binary_wire] at h
  exact Problem.header_injective (BitStacks.wire_injective h)

universe u

/-- One fixed finite machine on power-basis encodings of every finite field.
The field isomorphism in the statement specifies the interpretation of
the input digits. It is absent from the algorithm's input tape. -/
theorem every_presented_curve :
    ∃ (T : Machine) (C A : ℕ),
      ∀ (K : Type u) [Field K] [DecidableEq K] (F : Extension) (φ : K ≃+* F.K)
        (W : Affine K) [W.IsElliptic] (P Q : W.Point),
      ∃ a : Answer, Presentation.Statement P Q a ∧
        T.Realizes (input Problem.input (Presentation.instanceOf (F:=F) φ P Q)) (output a)
          (2^(C*Parameters.width (Parameters.bits (Nat.card K))))
          ((Parameters.bits (Nat.card K)+1)^A/5) := by
  obtain ⟨T,C,A,h⟩ := deterministic
  refine ⟨T,C,A,?_⟩
  intro K _ _ F φ W _ P Q
  exact Presentation.transfer (F:=F) h φ P Q

end ECDLP.Verified
