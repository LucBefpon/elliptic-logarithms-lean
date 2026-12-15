import Review.formal.GroupRAMRadix

/-! Search all mixed signed collisions by four scalar counters. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Signed Parameters WeierstrassCurve

variable {ι : Type} {e : Env ι} {m n D o : ι → ℕ} {x y : ι → Finset ℕ}
    {F : ι → Extension} {W : ∀ i, Affine (F i).K} {P Q : ∀ i, (W i).Point}

theorem MaskE.combination (a : MaskE e m x) (b : MaskE e m y)
    (h : NatE e m) (s : SmallDim e.s m) (u : NatE e D)
    (B : BankE e F) (w : CurveE e (F:=F) W) (p : PointE e (F:=F) (W:=W) P) :
    PointE e (F:=F) (W:=W) (fun i => Signed.combination (D i) (x i,y i) (P i)) := by
  have l := B.pointMul w (a.unsigned h s u) p
  have r := B.pointMul w (b.unsigned h s u) p
  exact (B.pointSub w l r).change fun i => by
    simp only [Signed.unsigned,Finset.sum_smul,Signed.combination]

theorem NatE.collision {a b : ι → ℕ} (h : NatE e n) (ord : NatE e o)
    (u : NatE e a) (v : NatE e b) (pos : ∀ i, 0<n i) :
    NatE e (fun i => collisionScalar (n i) (o i) (a i) (b i) true) :=
  ((h.sub (u.mod h)).mul (v.modularInverse h pos)).mod ord

theorem BankE.mixedSearch (B : BankE e F) (w : CurveE e (F:=F) W)
    (p : PointE e (F:=F) (W:=W) P) (q : PointE e (F:=F) (W:=W) Q)
    (h : NatE e m) (s : SmallDim e.s m) (v : NatE e n) (ord : NatE e o)
    (u : NatE e D) (pos : ∀ i, 0<n i) :
    OptionE e (fun i => Signed.mixedSearch (m i) (n i) (o i) (D i) (P i) (Q i)) := by
  let f := fun i z z' => if Signed.combination (D i) z (P i) + Signed.combination (D i) z' (Q i) = 0
    then some (collisionScalar (n i) (o i) (weight (n i) (D i) z) (weight (n i) (D i) z') true)
    else none
  apply OptionE.firstPattern h s (fun i z => firstPattern (m i) (f i z))
  intro κ d r g x y a b
  have l := a.combination b (h.lift g) (g.smallDim s) (u.lift g)
    (B.lift g) (w.over g) (p.over g)
  have left := a.weight b (h.lift g) (g.smallDim s) (u.lift g) (v.lift g)
  apply OptionE.firstPattern (h.lift g) (g.smallDim s) (fun j => f (r j) (x j,y j))
  intro μ t z g' x' y' a' b'
  let k := g.trans g'
  have rgt := a'.combination b' (h.lift k) (k.smallDim s) (u.lift k)
    (B.lift k) (w.over k) (q.over k)
  have right := a'.weight b' (h.lift k) (k.smallDim s) (u.lift k) (v.lift k)
  have eq := ((B.lift k).pointAdd (w.over k) (l.over g') rgt).isZero
  have result := NatE.collision (v.lift k) (ord.lift k) (left.lift g') right (fun _ => pos _)
  exact OptionE.ite _ eq (OptionE.present result) (OptionE.absent t)

theorem BankE.check (B : BankE e F) (w : CurveE e (F:=F) W)
    (p : PointE e (F:=F) (W:=W) P) (q : PointE e (F:=F) (W:=W) Q)
    (ord : NatE e o) {z : ι → Option ℕ} (a : OptionE e z) :
    OptionE e (fun i => Guarded.check (o i) (P i) (Q i) (z i)) := by
  let ok := fun i => (z i).getD 0 < o i ∧ (z i).getD 0 • P i = Q i
  have test : BoolE e (fun i => decide (ok i)) :=
    ((a.get.lt ord).and (B.pointEq (B.pointMul w a.get p) q)).congr
      fun _ => (Bool.decide_and ..).symm
  refine (OptionE.ite ok test a (OptionE.absent e)).change ?_
  intro i
  unfold ok
  cases z i with
  | none => simp [Guarded.check]
  | some k => rfl

end ECDLP.RAM

