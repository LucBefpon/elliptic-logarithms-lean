import Review.formal.GroupRAMBase
import Review.formal.GroupRAMAll

/-!
Uniform field operations on a valid polynomial-basis input, including
total division and equality. There is no scan of field elements.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Trace Parameters
variable {ι : Type} {e : Env ι} {F : ι → Extension} {x y : ∀ i, (F i).K}

theorem Extension.inv_spec {F : Extension} (x : F.K) :
    (if x=0 then 0 else x^(F.q-2))=x⁻¹ := by
  change _ = PolynomialField.inv x
  have a : F.q-2 < 2^Raw.bits (F.q-2) := Nat.lt_log2_self
  unfold PolynomialField.inv
  dsimp only
  rw [Raw.squareMultiply_eq x a]

theorem FieldE.decode (a : FieldE e (F:=F) x) :
    NatE e (fun i => PolynomialField.decode (x i)) :=
  a.get (fun _ => 0) (NatE.lit _ 0)

namespace BankE
variable (B : BankE e F)
include B

theorem ofGet (x : ∀ i, (F i).K)
    (read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ a : ∀ j, Fin (F (r j)).degree, NatE d (fun j => (a j).val) →
      NatE d (fun j => ((x (r j)).get (a j)).val)) :
    FieldE e (F:=F) x := B.tower.ofGet x read

theorem root : FieldE e (F:=F) (fun i => Block.root (F i).c) := B.shift B.one

theorem two : FieldE e (F:=F) (fun _ => 2) :=
  (B.add B.one B.one).change fun _ => one_add_one_eq_two

theorem three : FieldE e (F:=F) (fun _ => 3) :=
  (B.add B.two B.one).change fun _ => by norm_num

theorem eq (a : FieldE e (F:=F) x) (b : FieldE e y) :
    BoolE e (fun i => decide (x i=y i)) := by
  let p := fun i j => ((x i).get j).val = ((y i).get j).val
  refine (BoolE.allFin B.degree B.length.time p ?_).congr ?_
  · intro κ d r w j hj
    exact ((a.over w).get j hj).eq ((b.over w).get j hj)
  · intro i
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun h => Block.ext fun j => ZMod.val_injective _ (h j),
      fun h j => by unfold p; rw [h]⟩

theorem inv (a : FieldE e (F:=F) x) :
    FieldE e (F:=F) (fun i => (x i)⁻¹) :=
  (FieldE.ite (fun i => x i=0) (B.eq a B.zero) B.zero
    (B.pow a (B.q.sub (NatE.lit _ 2)))).change fun _ => Extension.inv_spec _

theorem div (a : FieldE e (F:=F) x) (b : FieldE e y) :
    FieldE e (F:=F) (fun i => x i/y i) :=
  (B.mul a (B.inv b)).change fun _ => (div_eq_mul_inv ..).symm

end BankE

end ECDLP.RAM

