import Review.formal.GroupRAMCurve

/-! Complete long-model group law with a uniform binary scalar loop. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction WeierstrassCurve WeierstrassCurve.Affine

namespace Extension
variable {F : Extension} {W : Affine F.K}

def affinePair (u v : F.K) := Data.pair (.n 1) (.pair (value u) (value v))

theorem neg_data (P : W.Point) :
    (if P=0 then point P else affinePair (x P) (W.negY (x P) (y P))) = point (-P) := by
  cases P <;> rfl

theorem slope_data (P Q : W.Point) :
    (if P=0 then 0 else if Q=0 then 0 else W.slope (x P) (x Q) (y P) (y Q)) =
      Miller.affineSlope W P Q := by
  cases P <;> cases Q <;> rfl

theorem add_data (P Q : W.Point) :
    let m := W.slope (x P) (x Q) (y P) (y Q)
    (if P=0 then point Q else if Q=0 then point P
    else if x P=x Q ∧ y P=W.negY (x Q) (y Q) then point (0 : W.Point)
    else affinePair (W.addX (x P) (x Q) m) (W.addY (x P) (x Q) (y P) m)) =
      point (P+Q) := by
  cases P with
  | zero => rfl
  | some a b ha =>
    cases Q with
    | zero => rfl
    | some c d hc =>
      change (if a=c ∧ b=W.negY c d then _ else _) = _
      split
      · rename_i h
        rw [Point.add_of_Y_eq h.1 h.2]
      · rename_i h
        rw [Point.add_some h]
        rfl

end Extension

variable {ι : Type} {e : Env ι} {F : ι → Extension}
    {W : ∀ i, Affine (F i).K} {P Q : ∀ i, (W i).Point}

theorem FieldE.affinePair {x y : ∀ i, (F i).K} (a : FieldE e (F:=F) x) (b : FieldE e y) :
    Build e (fun i => Extension.affinePair (x i) (y i)) :=
  (NatE.lit e 1).pair (a.pair b)

namespace BankE
variable (B : BankE e F)
include B

theorem pointNeg (w : CurveE e (F:=F) W) (a : PointE e (F:=F) (W:=W) P) :
    PointE e (F:=F) (W:=W) (fun i => -P i) :=
  (Build.ite (fun i => P i=0) a.isZero a
    (a.x.affinePair (B.negY w a.x a.y))).congr fun _ => Extension.neg_data _

theorem pointSlope (w : CurveE e (F:=F) W) (a : PointE e (F:=F) (W:=W) P)
    (b : PointE e (F:=F) (W:=W) Q) :
    FieldE e (F:=F) (fun i => Miller.affineSlope (W i) (P i) (Q i)) :=
  (FieldE.ite (fun i => P i=0) a.isZero B.zero
    (FieldE.ite (fun i => Q i=0) b.isZero B.zero
      (B.slope w a.x b.x a.y b.y))).change fun _ => Extension.slope_data _ _

theorem pointAdd (w : CurveE e (F:=F) W) (a : PointE e (F:=F) (W:=W) P)
    (b : PointE e (F:=F) (W:=W) Q) :
    PointE e (F:=F) (W:=W) (fun i => P i+Q i) := by
  let p := fun i => Extension.x (P i)=Extension.x (Q i) ∧
    Extension.y (P i)=(W i).negY (Extension.x (Q i)) (Extension.y (Q i))
  have vertical : BoolE e (fun i => decide (p i)) :=
    ((B.eq a.x b.x).and (B.eq a.y (B.negY w b.x b.y))).congr
      fun _ => (Bool.decide_and ..).symm
  have s := B.slope w a.x b.x a.y b.y
  have finite := (B.addX w a.x b.x s).affinePair (B.addY w a.x b.x a.y s)
  exact (Build.ite (fun i => P i=0) a.isZero b
    (Build.ite (fun i => Q i=0) b.isZero a
      (Build.ite p vertical (B.origin W) finite))).congr fun _ => Extension.add_data _ _

theorem pointSub (w : CurveE e (F:=F) W) (a : PointE e (F:=F) (W:=W) P)
    (b : PointE e (F:=F) (W:=W) Q) :
    PointE e (F:=F) (W:=W) (fun i => P i-Q i) :=
  B.pointAdd w a (B.pointNeg w b)

theorem pointMul (w : CurveE e (F:=F) W) {n : ι → ℕ} (h : NatE e n)
    (a : PointE e (F:=F) (W:=W) P) :
    PointE e (F:=F) (W:=W) (fun i => n i • P i) := by
  refine Build.binaryChain h (fun i _ m => Extension.point (m • P i)) ?_ ?_ ?_
  · exact (B.origin W).congr fun _ => by rw [zero_nsmul]
  · intro κ d r v k m _ _
    exact (B.lift v).pointRoom (W:=fun j => W (r j)) _
  · intro κ d r v k m _ hm _ _ old
    have t : PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => (m j/2) • P (r j)) := old
    have u := (B.lift v).pointAdd (w.over v) t t
    have q := (B.lift v).pointAdd (w.over v) u (a.over v)
    refine (PointE.ite (fun j => m j%2=0) ((hm.mod (NatE.lit _ 2)).eq (NatE.lit _ 0))
      u q).congr ?_
    intro j
    apply congrArg Extension.point
    simp only [← add_smul,← succ_nsmul]
    split <;> congr 1 <;> omega

theorem pointZMul (w : CurveE e (F:=F) W) {z : ι → ℤ} (h : IntE e z)
    (a : PointE e (F:=F) (W:=W) P) :
    PointE e (F:=F) (W:=W) (fun i => z i • P i) := by
  refine (B.pointSub w (B.pointMul w h.toNat a) (B.pointMul w h.negNat a)).change ?_
  intro i
  rw [← natCast_zsmul,← natCast_zsmul,← sub_smul,
    show ((z i).toNat:ℤ)-(-z i).toNat=z i by omega]

end BankE
end ECDLP.RAM

