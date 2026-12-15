import Review.formal.GroupRAMTrial
import Review.formal.GroupDenseSchoof

/-! The two nested dense power bases for one auxiliary trial. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

variable {ι : Type} {e : Env ι} {A : RingCode ι} {n : ι → ℕ}

namespace BlockPlan
variable {c : ∀ i, Vector (A.R i) (n i+1)} (P : BlockPlan e A c)
include P

theorem constant {x : ∀ i, A.R i} (a : ElemE e A x) :
    ElemE e (A.block c) (fun i => algebraMap (A.R i) (Block (c i)) (x i)) :=
  (P.smul a P.one).change fun _ => (Algebra.algebraMap_eq_smul_one _).symm

theorem model {W : ∀ i, Affine (A.R i)} (w : ModelE e A W) :
    ModelE e (A.block c) (fun i => (W i).map (algebraMap (A.R i) (Block (c i)))) :=
  ⟨P.constant w.a₁,P.constant w.a₂,P.constant w.a₃,P.constant w.a₄,P.constant w.a₆⟩

end BlockPlan

namespace Tower
variable {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {c : ∀ i, Vector (F i).K (n i+1)}

abbrev top (F : ι → Extension) (W : ∀ i, Affine (F i).K)
    {n : ι → ℕ} (c : ∀ i, Vector (F i).K (n i+1)) :=
  ((vectors F).block c).block (n:=fun _ => 1) (fun i => Dense.ordinateRule (W i) (c i))

theorem quadratic (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W) :
    BlockPlan e ((vectors F).block c) (n:=fun _ => 1) (fun i => Dense.ordinateRule (W i) (c i)) := by
  let B := P.ring
  let V := P.model w.model
  let z := P.root
  have u := B.add (B.add (B.add (B.pow z (NatE.lit _ 3))
    (B.mul V.a₂ (B.pow z (NatE.lit _ 2)))) (B.mul V.a₄ z)) V.a₆
  have v := B.neg (B.add (B.mul V.a₁ z) V.a₃)
  refine ⟨B,NatE.lit _ 2,Bound.lit _ 2,?_⟩
  exact u.pair (v.pair (NatE.lit _ 0))

theorem constant (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W)
    {x : ∀ i, (F i).K} (a : FieldE e (F:=F) x) :
    ElemE e (top F W c) (fun i =>
      algebraMap (F i).K (Dense.Extension (W i) (c i)) (x i)) :=
  ((quadratic P w).constant (P.constant a)).change fun _ => (Block.tower _).symm

theorem model (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W) :
    ModelE e (top F W c) (fun i => (W i)⁄(Dense.Extension (W i) (c i))) :=
  ⟨constant P w w.a₁,constant P w w.a₂,constant P w w.a₃,
   constant P w w.a₄,constant P w w.a₆⟩

theorem point (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W) :
    RawE e (top F W c) (fun i => .xy (Dense.T (W i) (c i)) (Dense.Y (W i) (c i))) :=
  RawE.xy ((quadratic P w).constant P.root) (quadratic P w).root

theorem scale (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W)
    {x : ∀ i, (F i).K} {y : ∀ i, Dense.Extension (W i) (c i)}
    (a : FieldE e (F:=F) x) (b : ElemE e (top F W c) y) :
    ElemE e (top F W c) (fun i => x i • y i) :=
  ((quadratic P w).smul (P.constant a) b).change fun _ => (Block.lift_smul ..).symm

end Tower
end ECDLP.RAM
