import Review.formal.GroupRAMProgram
import Review.formal.GroupRAMCurve

/-! Long-model arithmetic over the represented, possibly nonreduced algebra. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {A : RingCode ι} {W : ∀ i, Affine (A.R i)}
  {x y u m : ∀ i, A.R i} {p : ∀ i, Raw (A.R i)}

structure ModelE (e : Env ι) (A : RingCode ι) (W : ∀ i, Affine (A.R i)) : Prop where
  a₁ : ElemE e A (fun i => (W i).a₁)
  a₂ : ElemE e A (fun i => (W i).a₂)
  a₃ : ElemE e A (fun i => (W i).a₃)
  a₄ : ElemE e A (fun i => (W i).a₄)
  a₆ : ElemE e A (fun i => (W i).a₆)

theorem ModelE.lift (h : ModelE e A W) (w : Over e d r) :
    ModelE d (A.atMap r) (fun j => W (r j)) :=
  ⟨h.a₁.over w,h.a₂.over w,h.a₃.over w,h.a₄.over w,h.a₆.over w⟩

theorem CurveE.model {F : ι → Extension} {V : ∀ i, Affine (F i).K}
    (a : CurveE e (F:=F) V) : ModelE e (vectors F) V :=
  ⟨a.a₁,a.a₂,a.a₃,a.a₄,a.a₆⟩

namespace FormalPoint

variable {T : Type} [CommRing T]

def tag : Raw T → ℕ
  | .zero => 0
  | .xy _ _ => 1

def left : Raw T → T
  | .zero => 0
  | .xy x _ => x

def right : Raw T → T
  | .zero => 0
  | .xy _ y => y

end FormalPoint

open FormalPoint

def RingCode.raw (A : RingCode ι) (i : ι) (p : Raw (A.R i)) :=
  Data.pair (.n (tag p)) (.pair (A.enc i (left p)) (A.enc i (right p)))

abbrev RawE (e : Env ι) (A : RingCode ι) (p : ∀ i, Raw (A.R i)) :=
  Build e (fun i => A.raw i (p i))

namespace RawE
theorem «over» (a : RawE e A p) (w : Over e d r) : RawE d (A.atMap r) (fun j => p (r j)) := a.lift w
theorem xy (a : ElemE e A x) (b : ElemE e A y) : RawE e A (fun i => .xy (x i) (y i)) :=
  (NatE.lit _ 1).pair (a.pair b)
theorem test (a : RawE e A p) : BoolE e (fun i => decide (tag (p i)=0)) :=
  NatE.eq (u:=fun i => tag (p i)) a.fst (NatE.lit _ 0)
theorem xCoord (a : RawE e A p) : ElemE e A (fun i => left (p i)) := a.snd.fst
theorem yCoord (a : RawE e A p) : ElemE e A (fun i => right (p i)) := a.snd.snd
end RawE

namespace RingPlan
variable (P : RingPlan e A)
include P

theorem rawSpace (p : ∀ i, Raw (A.R i)) : Poly e.s (fun i => (A.raw i (p i)).size) := by
  have a : Poly e.s (fun i => (Data.n (tag (p i))).size) := by
    refine (Bound.lit _ 2).down fun i => ?_
    cases p i <;> simp only [tag] <;> decide
  exact polyPair a (polyPair (P.room fun i => left (p i)) (P.room fun i => right (p i)))

theorem origin : RawE e A (fun _ => .zero) :=
  (NatE.lit _ 0).pair (P.zero.pair P.zero)
theorem two : ElemE e A (fun _ => 2) :=
  (P.add P.one P.one).change fun _ => one_add_one_eq_two
theorem three : ElemE e A (fun _ => 3) :=
  (P.add P.two P.one).change fun _ => by norm_num
theorem four : ElemE e A (fun _ => 4) :=
  (P.add P.two P.two).change fun _ => by norm_num

theorem negY (w : ModelE e A W) (a : ElemE e A x) (b : ElemE e A y) :
    ElemE e A (fun i => (W i).negY (x i) (y i)) :=
  P.sub (P.sub (P.neg b) (P.mul w.a₁ a)) w.a₃

theorem addX (w : ModelE e A W) (a : ElemE e A x) (b : ElemE e A u) (c : ElemE e A m) :
    ElemE e A (fun i => (W i).addX (x i) (u i) (m i)) :=
  P.sub (P.sub (P.sub (P.add (P.pow c (NatE.lit _ 2)) (P.mul w.a₁ c)) w.a₂) a) b

theorem line (w : ModelE e A W) (a : ElemE e A x) (b : ElemE e A y)
    (c : ElemE e A u) (s : ElemE e A m) :
    RawE e A (fun i => Raw.line (W i) (x i) (y i) (u i) (m i)) := by
  let t := P.addX w a c s
  exact RawE.xy t (P.negY w t (P.add (P.mul s (P.sub t a)) b))

theorem tangent (w : ModelE e A W) (a : ElemE e A x) (b : ElemE e A y) :
    ElemE e A (fun i => 3*(x i)^2+2*(W i).a₂*x i+(W i).a₄-(W i).a₁*y i) :=
  P.sub (P.add (P.add (P.mul P.three (P.pow a (NatE.lit _ 2)))
    (P.mul (P.mul P.two w.a₂) a)) w.a₄) (P.mul w.a₁ b)

theorem power {n : ι → ℕ} (a : RawE e A p) (h : NatE e n) :
    RawE e A (fun i => Raw.power (n i) (p i)) := by
  have u := RawE.xy (P.pow a.xCoord h) (P.pow a.yCoord h)
  refine (Build.ite _ a.test P.origin u).congr ?_
  intro i
  have b : n i < 2^Raw.bits (n i) := Nat.lt_log2_self
  dsimp only
  cases p i <;> simp [Raw.power,tag,left,right,Raw.squareMultiply_eq _ b]

end RingPlan
end ECDLP.RAM
