import Review.formal.GroupRAMPrimePower

/-! Construction of the translated model for the characteristic digit. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters WeierstrassCurve

variable {ι : Type} {e : Env ι} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P : ∀ i, (W i).Point} {u : ∀ i, Translation (F i).K}

structure TranslationE (e : Env ι) {F : ι → Extension}
    (u : ∀ i, Translation (F i).K) : Prop where
  r : FieldE e (F:=F) (fun i => (u i).r)
  s : FieldE e (F:=F) (fun i => (u i).s)
  t : FieldE e (F:=F) (fun i => (u i).t)

def Extension.target {F : Extension} (W : Affine F.K) (u : Translation F.K) : Affine F.K :=
  ⟨W.a₁+2*u.s,
   W.a₂-u.s*W.a₁+3*u.r-u.s^2,
   W.a₃+u.r*W.a₁+2*u.t,
   W.a₄-u.s*W.a₃+2*u.r*W.a₂-(u.t+u.r*u.s)*W.a₁+3*u.r^2-2*u.s*u.t,
   W.a₆+u.r*W.a₄+u.r^2*W.a₂+u.r^3-u.t*W.a₃-u.t^2-u.r*u.t*W.a₁⟩

theorem Extension.target_eq {F : Extension} (W : Affine F.K) (u : Translation F.K) :
    Extension.target W u=u.target W := by
  simp only [target,Translation.target,Translation.change,variableChange_def,
    inv_one,Units.val_one,one_pow,one_mul]

theorem Extension.image_eq {F : Extension} {W : Affine F.K} [W.IsElliptic]
    (u : Translation F.K) (P : W.Point) :
    (if P=0 then point (0 : (u.target W).Point)
    else affinePair (x P-u.r) (y P-u.s*(x P-u.r)-u.t))=point (u.hom P) := by
  cases P <;> rfl

namespace BankE
variable (B : BankE e F)
include B

theorem translation (w : CurveE e (F:=F) W) :
    TranslationE e (F:=F) (fun i => Miller.simplifyModel (W i)) := by
  have s := B.div (B.neg w.a₁) B.two
  have r := B.div (B.neg (B.sub (B.sub w.a₂ (B.mul s w.a₁)) (B.pow s (NatE.lit e 2)))) B.three
  have t := B.div (B.neg (B.add w.a₃ (B.mul r w.a₁))) B.two
  exact ⟨r,s,t⟩

theorem target (w : CurveE e (F:=F) W) (a : TranslationE e (F:=F) u) :
    CurveE e (F:=F) (fun i => (u i).target (W i)) := by
  have first := B.add w.a₁ (B.mul B.two a.s)
  have second := B.sub (B.add (B.sub w.a₂ (B.mul a.s w.a₁)) (B.mul B.three a.r))
    (B.pow a.s (NatE.lit _ 2))
  have third := B.add (B.add w.a₃ (B.mul a.r w.a₁)) (B.mul B.two a.t)
  have d := B.add (B.sub w.a₄ (B.mul a.s w.a₃)) (B.mul (B.mul B.two a.r) w.a₂)
  have f := B.sub d (B.mul (B.add a.t (B.mul a.r a.s)) w.a₁)
  have fourth := B.sub (B.add f (B.mul B.three (B.pow a.r (NatE.lit _ 2))))
    (B.mul (B.mul B.two a.s) a.t)
  have g := B.add (B.add w.a₆ (B.mul a.r w.a₄)) (B.mul (B.pow a.r (NatE.lit _ 2)) w.a₂)
  have t := B.sub (B.add g (B.pow a.r (NatE.lit _ 3))) (B.mul a.t w.a₃)
  have sixth := B.sub (B.sub t (B.pow a.t (NatE.lit _ 2))) (B.mul (B.mul a.r a.t) w.a₁)
  have z : CurveE e (F:=F) (fun i => Extension.target (W i) (u i)) :=
    first.pair (second.pair (third.pair (fourth.pair sixth)))
  exact z.congr fun i => congrArg Extension.curve (Extension.target_eq _ _)

theorem image [∀ i, (W i).IsElliptic] (a : TranslationE e (F:=F) u)
    (p : PointE e (F:=F) (W:=W) P) :
    PointE e (F:=F) (W:=fun i => (u i).target (W i)) (fun i => (u i).hom (P i)) := by
  have x := B.sub p.x a.r
  have y := B.sub (B.sub p.y (B.mul a.s x)) a.t
  exact (Build.ite _ p.isZero (B.origin (fun i => (u i).target (W i))) (x.affinePair y)).congr
    fun _ => Extension.image_eq _ _

end BankE
end ECDLP.RAM

