import Review.formal.GroupRAMField

/-!
The long Weierstrass tuple and tagged point encoding. Operations in this
module are independent of the characteristic and discriminant.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction WeierstrassCurve

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {F : ι → Extension} {W : ∀ i, Affine (F i).K} {P Q : ∀ i, (W i).Point}

namespace CurveE

theorem «over» (h : CurveE e (F:=F) W) (w : Over e d r) :
    CurveE d (F:=fun j => F (r j)) (fun j => W (r j)) := h.lift w

theorem a₁ (h : CurveE e (F:=F) W) : FieldE e (F:=F) (fun i => (W i).a₁) := h.fst
theorem a₂ (h : CurveE e (F:=F) W) : FieldE e (F:=F) (fun i => (W i).a₂) := h.snd.fst
theorem a₃ (h : CurveE e (F:=F) W) : FieldE e (F:=F) (fun i => (W i).a₃) := h.snd.snd.fst
theorem a₄ (h : CurveE e (F:=F) W) : FieldE e (F:=F) (fun i => (W i).a₄) := h.snd.snd.snd.fst
theorem a₆ (h : CurveE e (F:=F) W) : FieldE e (F:=F) (fun i => (W i).a₆) := h.snd.snd.snd.snd

theorem ofCoeffs (a : FieldE e (F:=F) (fun i => (W i).a₁))
    (b : FieldE e (F:=F) (fun i => (W i).a₂)) (c : FieldE e (F:=F) (fun i => (W i).a₃))
    (d : FieldE e (F:=F) (fun i => (W i).a₄)) (f : FieldE e (F:=F) (fun i => (W i).a₆)) :
    CurveE e (F:=F) W := a.pair (b.pair (c.pair (d.pair f)))

end CurveE

namespace PointE

theorem «over» (h : PointE e (F:=F) (W:=W) P) (w : Over e d r) :
    PointE d (F:=fun j => F (r j)) (W:=fun j => W (r j)) (fun j => P (r j)) := h.lift w

theorem change (a : PointE e (F:=F) (W:=W) P) (eq : ∀ i, P i=Q i) :
    PointE e (F:=F) (W:=W) Q := funext eq ▸ a

theorem tag (a : PointE e (F:=F) (W:=W) P) :
    NatE e (fun i => Extension.tag (P i)) := a.fst

theorem x (a : PointE e (F:=F) (W:=W) P) :
    FieldE e (F:=F) (fun i => Extension.x (P i)) := a.snd.fst

theorem y (a : PointE e (F:=F) (W:=W) P) :
    FieldE e (F:=F) (fun i => Extension.y (P i)) := a.snd.snd

theorem ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q) :
    PointE e (F:=F) (W:=W) (fun i => if p i then P i else Q i) :=
  (Build.ite p h a b).congr fun i => by by_cases v : p i <;> simp [v]

theorem isZero (a : PointE e (F:=F) (W:=W) P) : BoolE e (fun i => decide (P i=0)) := by
  refine (a.tag.eq (NatE.lit _ 0)).congr ?_
  intro i
  cases P i <;> rfl

end PointE

namespace BankE
variable {x y u v m : ∀ i, (F i).K}
variable (B : BankE e F)
include B

theorem pointRoom (P : ∀ i, (W i).Point) : Poly e.s (fun i => (Extension.point (P i)).size) := by
  have t : Poly e.s (fun i => (Data.n (Extension.tag (P i))).size) := by
    refine (Bound.lit _ 2).down fun i => ?_
    cases P i <;> simp only [Extension.tag] <;> decide
  exact (t.add (((B.room (fun i => Extension.x (P i))).add
    (B.room (fun i => Extension.y (P i)))).add (Bound.lit _ 1))).add (Bound.lit _ 1)

theorem origin (W : ∀ i, Affine (F i).K) :
    PointE e (F:=F) (W:=W) (fun _ => 0) :=
  (NatE.lit _ 0).pair (B.zero.pair B.zero)

theorem pointEq (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q) :
    BoolE e (fun i => decide (P i=Q i)) := by
  refine ((a.tag.eq b.tag).and ((B.eq a.x b.x).and (B.eq a.y b.y))).congr ?_
  intro i
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  cases P i <;> cases Q i <;>
    simp [Extension.tag,Extension.x,Extension.y]

theorem negY (w : CurveE e (F:=F) W) (a : FieldE e (F:=F) x) (b : FieldE e (F:=F) y) :
    FieldE e (F:=F) (fun i => (W i).negY (x i) (y i)) :=
  B.sub (B.sub (B.neg b) (B.mul w.a₁ a)) w.a₃

theorem addX (w : CurveE e (F:=F) W) (a : FieldE e (F:=F) x) (b : FieldE e (F:=F) u)
    (s : FieldE e (F:=F) m) :
    FieldE e (F:=F) (fun i => (W i).addX (x i) (u i) (m i)) :=
  B.sub (B.sub (B.sub (B.add (B.pow s (NatE.lit _ 2)) (B.mul w.a₁ s)) w.a₂) a) b

theorem addY (w : CurveE e (F:=F) W) (a : FieldE e (F:=F) x) (b : FieldE e (F:=F) u)
    (c : FieldE e (F:=F) y) (s : FieldE e (F:=F) m) :
    FieldE e (F:=F) (fun i => (W i).addY (x i) (u i) (y i) (m i)) :=
  B.negY w (B.addX w a b s) (B.add (B.mul s (B.sub (B.addX w a b s) a)) c)

theorem slope (w : CurveE e (F:=F) W) (a : FieldE e (F:=F) x) (b : FieldE e (F:=F) u)
    (c : FieldE e (F:=F) y) (d : FieldE e (F:=F) v) :
    FieldE e (F:=F) (fun i => (W i).slope (x i) (u i) (y i) (v i)) := by
  have dx := B.sub (B.add (B.add (B.mul B.three (B.pow a (NatE.lit _ 2)))
    (B.mul (B.mul B.two w.a₂) a)) w.a₄) (B.mul w.a₁ c)
  have tangent := B.div dx (B.sub c (B.negY w a c))
  have secant := B.div (B.sub c d) (B.sub a b)
  exact FieldE.ite (fun i => x i=u i) (B.eq a b)
    (FieldE.ite (fun i => y i=(W i).negY (u i) (v i)) (B.eq c (B.negY w b d)) B.zero tangent)
    secant

end BankE
end ECDLP.RAM

