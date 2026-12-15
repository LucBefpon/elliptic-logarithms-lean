import Review.formal.GroupRAMPublic
import Review.formal.GroupRAMPoint

/-! All four homogeneous coordinate operations for the public ladder. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth Tate WeierstrassCurve

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P : ∀ i, (W i).Point} {u v t : ∀ i, Coordinate (F i).K}

def Extension.coord {F : Extension} (x : Coordinate F.K) :=
  Data.pair (value x.e) (value x.h)

abbrev CoordE (e : Env ι) {F : ι → Extension} (x : ∀ i, Coordinate (F i).K) :=
  Build e (fun i => Extension.coord (x i))

theorem CoordE.of (a : FieldE e (F:=F) (fun i => (u i).e))
    (b : FieldE e (F:=F) (fun i => (u i).h)) : CoordE e (F:=F) u := a.pair b

theorem CoordE.den (a : CoordE e (F:=F) u) :
    FieldE e (F:=F) (fun i => (u i).e) := a.fst
theorem CoordE.h (a : CoordE e (F:=F) u) :
    FieldE e (F:=F) (fun i => (u i).h) := a.snd

theorem CoordE.over (a : CoordE e (F:=F) u) (w : Over e d r) :
    CoordE d (F:=fun j => F (r j)) (fun j => u (r j)) := a.lift w

theorem CoordE.ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : CoordE e (F:=F) u) (b : CoordE e (F:=F) v) :
    CoordE e (F:=F) (fun i => if p i then u i else v i) :=
  (Build.ite p h a b).congr fun i => by by_cases z : p i <;> simp [z]

namespace BankE
variable (B : BankE e F)
include B

theorem coordRoom (u : ∀ i, Coordinate (F i).K) :
    Poly e.s (fun i => (Extension.coord (u i)).size) :=
  ((B.room (fun i => (u i).e)).add (B.room (fun i => (u i).h))).add (Bound.lit _ 1)

theorem coordZero : CoordE e (F:=F) (fun _ => .zero) := B.zero.pair B.one

theorem coords (a : PointE e (F:=F) (W:=W) P) :
    CoordE e (F:=F) (fun i => Curve.coords (P i)) := by
  refine (Build.ite (fun i => P i=0) a.isZero B.coordZero (B.one.pair a.x)).congr ?_
  intro i
  dsimp only
  cases P i <;> rfl

theorem four : FieldE e (F:=F) (fun _ => 4) :=
  (B.add B.two B.two).change fun _ => by norm_num

theorem lam (w : CurveE e (F:=F) W) :
    FieldE e (F:=F) (fun i => (Curve.cubic (W i)).lam) :=
  B.neg (B.add (B.pow w.a₁ (NatE.lit e 2)) (B.mul B.four w.a₂))

theorem mu (w : CurveE e (F:=F) W) :
    FieldE e (F:=F) (fun i => (Curve.cubic (W i)).mu) :=
  B.neg (B.add (B.mul B.two w.a₄) (B.mul w.a₁ w.a₃))

theorem nu (w : CurveE e (F:=F) W) :
    FieldE e (F:=F) (fun i => (Curve.cubic (W i)).nu) :=
  B.neg (B.add (B.pow w.a₃ (NatE.lit e 2)) (B.mul B.four w.a₆))

theorem rho (w : CurveE e (F:=F) W) :
    FieldE e (F:=F) (fun i => (Curve.cubic (W i)).rho) := by
  have a := B.mul (B.pow w.a₁ (NatE.lit e 2)) w.a₆
  have b := B.mul (B.mul B.four w.a₂) w.a₆
  have c := B.mul (B.mul w.a₁ w.a₃) w.a₄
  have f := B.mul w.a₂ (B.pow w.a₃ (NatE.lit e 2))
  exact B.neg (B.sub (B.add (B.sub (B.add a b) c) f) (B.pow w.a₄ (NatE.lit e 2)))

theorem coordNorm (w : CurveE e (F:=F) W) (a : CoordE e (F:=F) u) :
    FieldE e (F:=F) (fun i => (Curve.cubic (W i)).norm (u i)) := by
  have p := B.mul B.four (B.pow a.h (NatE.lit e 3))
  have q := B.mul (B.mul (B.lam w) (B.pow a.h (NatE.lit e 2))) a.den
  have s := B.mul (B.mul (B.mul B.two (B.mu w)) a.h) (B.pow a.den (NatE.lit e 2))
  have z := B.mul (B.nu w) (B.pow a.den (NatE.lit e 3))
  exact B.sub (B.sub (B.sub p q) s) z

theorem coordDbl (w : CurveE e (F:=F) W) (a : CoordE e (F:=F) u) :
    CoordE e (F:=F) (fun i => (Curve.cubic (W i)).dbl (u i)) := by
  have p := B.pow a.h (NatE.lit e 4)
  have q := B.mul (B.mul (B.mu w) (B.pow a.h (NatE.lit e 2))) (B.pow a.den (NatE.lit e 2))
  have s := B.mul (B.mul (B.mul B.two (B.nu w)) a.h) (B.pow a.den (NatE.lit e 3))
  have z := B.mul (B.rho w) (B.pow a.den (NatE.lit e 4))
  exact (B.mul a.den (B.coordNorm w a)).pair (B.add (B.add (B.add p q) s) z)

theorem coordMixed (w : CurveE e (F:=F) W) (a : CoordE e (F:=F) u)
    (b : CoordE e (F:=F) v) :
    FieldE e (F:=F) (fun i => (Curve.cubic (W i)).mixed (u i) (v i)) := by
  have p := B.mul (B.mul (B.mul B.two a.h) b.h) (B.add (B.mul a.h b.den) (B.mul b.h a.den))
  have q := B.mul (B.mul (B.mul (B.mul (B.lam w) a.h) b.h) a.den) b.den
  have s := B.mul (B.mu w) (B.add
    (B.mul (B.mul a.h a.den) (B.pow b.den (NatE.lit e 2)))
    (B.mul (B.mul b.h b.den) (B.pow a.den (NatE.lit e 2))))
  have z := B.mul (B.mul (B.nu w) (B.pow a.den (NatE.lit e 2))) (B.pow b.den (NatE.lit e 2))
  exact B.sub (B.sub (B.sub p q) s) z

theorem coordAdd (w : CurveE e (F:=F) W) (a : CoordE e (F:=F) u)
    (b : CoordE e (F:=F) v) (c : CoordE e (F:=F) t) :
    CoordE e (F:=F) (fun i =>
      (Curve.cubic (W i)).addition (u i) (v i) (t i) ((t i).e)⁻¹) := by
  have det := B.sub (B.mul a.den b.h) (B.mul a.h b.den)
  have z := B.mul (B.pow det (NatE.lit e 2)) (B.inv c.den)
  exact z.pair (B.mul (B.sub (B.coordMixed w a b) (B.mul z c.h)) (B.inv c.den))

end BankE
end ECDLP.RAM

