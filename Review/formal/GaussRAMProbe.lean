import Review.formal.GaussRAMProbeStep

/-!
# Running the bounded coordinate probes
The clock is built from the current dimension and the requested depth.
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open ECDLP.Gauss (Frame SVP.basis)
variable {d D : ι → ℕ} {S : ∀ i, State (n i)}

open ECDLP.Gauss (Move)
open ECDLP.Gauss.ProbeStack
open DLog.FastMatrix (integerDet integerDet_eq)
variable {F : ∀ i, Frame (Fin (d i))} {L : ∀ i, Path (d i)} {t B : ι → ℕ}

theorem GaussFrameE.probe {test : ∀ i, Frame (Fin (d i)) → Bool}
    (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d) (w : ProbeCode.TestE e test)
    (k : NatE e t) (q : SmallDim e.s t) :
    GaussOptionE e (fun _ => pathData) (fun i => (Frame.probe (test i) (t i) (F i)).path) := by
  obtain ⟨b,r,a⟩ := v.envelope h
  have u := ProbeCode.handlers h p w t (fun i => 2^(b i))
  have y := (NatE.lit e 4).mul (h.next.pow k q.poly)
  have g := (Bound.lit _ 4).mul (Poly.raise (p.add (Bound.lit _ 1)) q)
  exact u.run (x:=fun i => .inl (t i,F i))
    (y:=fun i => (Frame.probe (test i) (t i) (F i)).path)
    ((NatE.lit e 0).pair (k.pair v)) y g q.poly (ProbeCode.poly_fields p q.poly r)
    (fun i => ProbeCode.sizes _ _ _) (fun i => within _ (a i) _)

theorem IntE.magnitude {x : ι → ℤ} (v : IntE e x) : IntE e (fun i => |x i|) :=
  (IntE.natCast v.natAbs).congr (fun _ => Int.natCast_natAbs _)

theorem GaussFrameE.fastDet (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d) :
    IntE e (fun i => integerDet (F i).q) :=
  (v.q.det h p).congr fun _ => (integerDet_eq _).symm

theorem GaussFrameE.nonsingular (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d) :
    BoolE e (fun i => (F i).nonsingular) := by
  exact ((v.fastDet h p).eq (IntE.lit e 0)).not.congr
    fun _ => by simp [Frame.nonsingular]

theorem GaussFrameE.halved {a : ι → ℤ} (v : GaussFrameE e F) (h : NatE e d)
    (p : Poly e.s d) (u : IntE e a) :
    BoolE e (fun i => Frame.halved (a i) (F i)) := by
  have l := v.fastDet h p
  have r := ((IntE.lit e 2).mul l.magnitude).le u.magnitude
  exact ((v.nonsingular h p).and r).congr fun _ => by simp [Frame.halved,Frame.nonsingular]

theorem GaussFrameE.firstRotations (v : GaussFrameE e F) (h : NatE e d) (p : SmallDim e.s d) :
    PathE e (fun i => (F i).firstRotations) := by
  have w : ProbeCode.TestE e (d:=d) (fun _ => Frame.nonsingular) :=
    fun y _ g => GaussFrameE.nonsingular g (h.lift y) (y.poly p.poly)
  apply (v.probe (test:=fun _ => Frame.nonsingular) h p.poly w h p).cases
  · intro κ f ρ _ r
    exact (PathE.nil f (fun i => d (ρ i))).congr fun i => by simp [Frame.firstRotations,r]
  · intro κ f ρ _ l r u
    exact u.congr fun i => by simp [Frame.firstRotations,r]

theorem GaussFrameE.pairRotations (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d) :
    GaussOptionE e (fun _ => pathData) (fun i => (F i).pairRotations) := by
  have w : ProbeCode.TestE e (d:=d) (fun i => Frame.halved (integerDet (F i).q)) :=
    fun y _ g => GaussFrameE.halved g (h.lift y) (y.poly p) ((v.fastDet h p).lift y)
  exact v.probe (test:=fun i => Frame.halved (integerDet (F i).q)) h p w (NatE.lit e 2) (SmallDim.lit _ 2)

end ECDLP.RAM
