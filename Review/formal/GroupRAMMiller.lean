import Review.formal.GroupRAMTranslate

/-! Binary joining-line chains with total digit verification. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters WeierstrassCurve

variable {ι : Type} {e : Env ι} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    {P Q : ∀ i, (W i).Point} {n : ι → ℕ}
    {u v : ∀ i, (W i).Point × (F i).K}

def Extension.jet {F : Extension} {W : Affine F.K} (z : W.Point × F.K) :=
  Data.pair (point z.1) (value z.2)

abbrev JetE (e : Env ι) {F : ι → Extension} {W : ∀ i, Affine (F i).K}
    (u : ∀ i, (W i).Point × (F i).K) := Build e (fun i => Extension.jet (u i))

theorem JetE.point (h : JetE e (F:=F) (W:=W) u) :
    PointE e (F:=F) (W:=W) (fun i => (u i).1) := h.fst

theorem JetE.scalar (h : JetE e (F:=F) (W:=W) u) :
    FieldE e (F:=F) (fun i => (u i).2) := h.snd

theorem JetE.ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : JetE e (F:=F) (W:=W) u) (b : JetE e (F:=F) (W:=W) v) :
    JetE e (F:=F) (W:=W) (fun i => if p i then u i else v i) :=
  (Build.ite p h a b).congr fun i => by by_cases z : p i <;> simp [z]

theorem Extension.chain_formula {F : Extension} {W : Affine F.K} (P : W.Point) (m : ℕ) :
    let s := Miller.affineSlope W
    let t := Miller.chain s P (m/2)
    let d := Miller.join s t t
    (if m=0 then (0,0) else if m%2=1 then Miller.join s d (P,0) else d) =
      Miller.chain s P m := by
  dsimp only
  conv_rhs => rw [Miller.chain]
  by_cases h : m=0 <;> simp only [h,dite_true,dite_false,ite_true,ite_false]

namespace BankE
variable (B : BankE e F) (w : CurveE e (F:=F) W)
include B w

theorem join (a : JetE e (F:=F) (W:=W) u) (b : JetE e (F:=F) (W:=W) v) :
    JetE e (F:=F) (W:=W)
      (fun i => Miller.join (Miller.affineSlope (W i)) (u i) (v i)) :=
  (B.pointAdd w a.point b.point).pair
    (B.add (B.add a.scalar b.scalar) (B.pointSlope w a.point b.point))

theorem chain (a : PointE e (F:=F) (W:=W) P) (h : NatE e n) :
    JetE e (F:=F) (W:=W)
      (fun i => Miller.chain (Miller.affineSlope (W i)) (P i) (n i)) := by
  let z := fun i => Miller.chain (Miller.affineSlope (W i)) (P i)
  have zero : JetE e (F:=F) (W:=W) (fun _ => (0,0)) := (B.origin W).pair B.zero
  refine Build.binaryChain h (fun i _ k => Extension.jet (z i k)) ?_ ?_ ?_
  · exact zero.congr fun i => by simp [z,Miller.chain]
  · intro κ d r g k m _ _
    exact polyPair
      ((B.lift g).pointRoom (W:=fun j => W (r j)) (fun j => (z (r j) (m j)).1))
      ((B.lift g).room (fun j => (z (r j) (m j)).2))
  · intro κ d r g k m _ hm _ _ old
    have prev : JetE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => z (r j) (m j/2)) := old
    have both := (B.lift g).join (w.over g) prev prev
    have pt : JetE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun j => (P (r j),0)) := (a.over g).pair (B.zero.over g)
    have next := (B.lift g).join (w.over g) both pt
    have start : JetE d (F:=fun j => F (r j)) (W:=fun j => W (r j))
        (fun _ => (0,0)) := zero.lift g
    have choice := JetE.ite _ ((hm.mod (NatE.lit d 2)).eq (NatE.lit d 1)) next both
    exact (JetE.ite _ (hm.eq (NatE.lit _ 0)) start choice).congr fun j =>
      congrArg Extension.jet (Extension.chain_formula (P (r j)) (m j))

theorem digit (a : PointE e (F:=F) (W:=W) P) (b : PointE e (F:=F) (W:=W) Q)
    (h : NatE e n) : OptionE e (fun i => Miller.digit (Miller.affineSlope (W i))
      PolynomialField.decode (n i) (P i) (Q i)) := by
  have k := (B.div (B.chain w b h).scalar (B.chain w a h).scalar).decode
  have test := (k.lt h).andTest (B.pointEq (B.pointMul w k a) b)
  exact OptionE.ite _ test (OptionE.present k) (OptionE.absent e)

theorem longDigit [∀ i, (W i).IsElliptic] :
    DigitE e (F:=F) (W:=W) (fun i => (F i).p)
      (fun i => Miller.longDigit (W i) PolynomialField.decode (F i).p) := by
  constructor
  · intro i U V k hit
    simp only [Miller.longDigit,Miller.digit] at hit
    split at hit
    · rename_i h
      exact Option.some.inj hit ▸ h.1
    · contradiction
  · intro κ d r g U V a b
    let T := B.lift g
    have t := T.translation (w.over g)
    exact T.digit (T.target (w.over g) t) (T.image t a) (T.image t b) T.p

end BankE
end ECDLP.RAM

