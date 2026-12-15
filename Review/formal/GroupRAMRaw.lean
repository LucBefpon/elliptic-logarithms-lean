import Review.formal.GroupRAMModel

/-!
Symbolic addition and equality, including failed inversions when
different components of the algebra follow different branches.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open GroupReduction.Trace WeierstrassCurve FormalPoint

variable {ι : Type} {e : Env ι} {A : RingCode ι} {W : ∀ i, Affine (A.R i)}
  {s : Inverter A} {J : ∀ i, List (A.R i)}
  {x y u v : ∀ i, A.R i} {p q : ∀ i, Raw (A.R i)}

abbrev truth (_i : ι) (b : Bool) := Data.n b.toNat

namespace SolverE
variable (P : SolverE e A s)
include P

theorem plusXY (w : ModelE e A W) (a : ElemE e A x) (b : ElemE e A y)
    (c : ElemE e A u) (d : ElemE e A v) (I : SeqE e A.enc J) :
    RunE e A s A.raw
      (fun i => Raw.plus (W i) (.xy (x i) (y i)) (.xy (u i) (v i))) J := by
  simp only [Raw.plus]
  refine P.ask (P.ring.sub a c) I _ ?_ ?_
  · intro κ g r h L
    have z := P.ring.sub b (P.ring.negY w c d)
    refine (P.lift h).ask (z.over h) L _ ?_ ?_
    · intro μ f t k R
      exact RunE.done (P.ring.lift (h.trans k)).origin R
    · intro μ f t k m hm R
      let l := h.trans k
      let B := P.ring.lift l
      exact RunE.done (B.line (w.lift l) (a.over l) (b.over l) (c.over l)
        (B.mul ((P.ring.tangent w a b).over l) hm)) R
  · intro κ g r h m hm L
    let B := P.ring.lift h
    exact RunE.done (B.line (w.lift h) (a.over h) (b.over h) (c.over h)
      (B.mul ((P.ring.sub b d).over h) hm)) L

theorem plus (w : ModelE e A W) (a : RawE e A p) (b : RawE e A q) (I : SeqE e A.enc J) :
    RunE e A s A.raw (fun i => Raw.plus (W i) (p i) (q i)) J := by
  have z := P.plusXY w a.xCoord a.yCoord b.xCoord b.yCoord I
  refine (RunE.ite _ a.test (RunE.done (x:=q) b I)
    (RunE.ite _ b.test (RunE.done (x:=p) a I) z)).change ?_
  intro i
  cases p i <;> cases q i <;> rfl

theorem equalXY (a : ElemE e A x) (b : ElemE e A y) (c : ElemE e A u) (d : ElemE e A v)
    (I : SeqE e A.enc J) :
    RunE e A s truth (fun i => Raw.equal (.xy (x i) (y i)) (.xy (u i) (v i))) J := by
  simp only [Raw.equal]
  refine P.ask (P.ring.sub a c) I _ ?_ ?_
  · intro κ g r h L
    refine (P.lift h).ask ((P.ring.sub b d).over h) L _ ?_ ?_
    · intro μ f t k R
      exact RunE.done (BoolE.lit f true) R
    · intro μ f t k m hm R
      exact RunE.done (BoolE.lit f false) R
  · intro κ g r h m hm L
    exact RunE.done (BoolE.lit g false) L

theorem equal (a : RawE e A p) (b : RawE e A q) (I : SeqE e A.enc J) :
    RunE e A s truth (fun i => Raw.equal (p i) (q i)) J := by
  have z := P.equalXY a.xCoord a.yCoord b.xCoord b.yCoord I
  refine (RunE.ite _ a.test (RunE.done (x:=fun i => decide (tag (q i)=0)) b.test I)
    (RunE.ite _ b.test (RunE.done (x:=fun _ => false) (BoolE.lit _ false) I) z)).change ?_
  intro i
  cases p i <;> cases q i <;> rfl

end SolverE
end ECDLP.RAM
