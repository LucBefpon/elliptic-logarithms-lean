import Review.formal.GaussRAMBuild
import Review.formal.GaussRAMBlocks

/-!
# Constructing the full bounded integral frame from the input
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


theorem ZMatE.neg {T : ∀ i, ZMat (n i)} (v : ZMatE e T) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => -T i) := by
  apply MatE.generate h h p p
  intro κ f ρ t i j a b
  exact IntE.neg ((v.lift t).get i j a b)

theorem ZMatE.omega (h : NatE e d) (p : Poly e.s d) :
    ZMatE e (fun i => Ambient.omega (d i)) := by
  have z : ZMatE e (fun i => (0 : ZMat (d i))) :=
    MatE.constant (a:=fun _ => 0) h p (IntE.lit e 0)
  have u := ZMatE.one h p
  exact MatE.blocks z u (u.neg h p) z h p

variable {w : ∀ i, QV (d i)} {M : ∀ i, QMat (d i)}

theorem QVecE.inv (v : QVecE e w) (h : NatE e d) (p : Poly e.s d) :
    QVecE e (fun i j => (w i j)⁻¹) := by
  apply VecE.generate h p
  intro κ f ρ t i a
  exact RatE.inv ((v.lift t).get i a)

theorem GaussStateE.start (v : QVecE e w) (m : QMatE e M) (h : NatE e d) (p : SmallDim e.s d) :
    GaussStateE e (fun i => Ambient.start (w i) (M i)) := by
  have q := p.poly
  have x : QMatE e (fun i => Matrix.diagonal (w i)) := MatE.diag v h q (RatE.lit e 0)
  have y := MatE.diag (v.inv h q) h q (RatE.lit e 0)
  have z : QMatE e (fun i => (0 : QMat (d i))) :=
    MatE.constant (a:=fun _ => 0) h q (RatE.lit e 0)
  have F : QMatE e (fun i => Ambient.basis (w i) (M i)) :=
    MatE.congr (MatE.blocks x (x.mul m h h h q q q) z y h q)
      (fun _ => by rw [Ambient.basis,tabulate_eq]; rfl)
  have r := (rank_small p).poly
  have G := QMatE.mul (F.transpose h.rank h.rank r r) F h.rank h.rank h.rank r r r
  apply (G.pair (ZMatE.omega h q)).congr
  intro i
  simp only [stateData,Ambient.start_G]
  rfl

def gaussFrameData {d : ℕ} (F : Frame (Fin d)) :=
  Data.pair (matrixData encI F.p) (matrixData encI F.q)
abbrev GaussFrameE (e : Env ι) {d : ι → ℕ} (F : ∀ i, Frame (Fin (d i))) :=
  Build e (fun i => gaussFrameData (F i))

variable {F : ∀ i, Frame (Fin (d i))}

theorem GaussFrameE.p (v : GaussFrameE e F) : ZMatE e (fun i => (F i).p) := v.fst
theorem GaussFrameE.q (v : GaussFrameE e F) : ZMatE e (fun i => (F i).q) := v.snd

theorem GaussFrameE.extract {X : ∀ i, Columns (rank (d i)) (d i)}
    (v : ZMatE e X) (h : NatE e d) (p : Poly e.s d) :
    GaussFrameE e (fun i => Ambient.extract (X i)) := by
  apply Build.pair
  · apply MatE.generate (c:=encI) h h p p
    intro κ f ρ t i j a b
    exact (v.lift t).get (fun k => (Ambient.order _).symm (.inl (i k))) j
      (a.congr (fun _ => (order_left _).symm)) b
  · apply MatE.generate (c:=encI) h h p p
    intro κ f ρ t i j a b
    exact (v.lift t).get (fun k => (Ambient.order _).symm (.inr (i k))) j
      ((NatE.add (h.lift t) a).congr (fun _ => (order_right _).symm)) b

theorem GaussFrameE.cached (v : QVecE e w) (m : QMatE e M) (h : NatE e d) (p : SmallDim e.s d)
    (r : ∀ i j, w i j ≠ 0) (g : ∀ i, (M i)ᵀ=M i) :
    GaussFrameE e (fun i => Ambient.cachedFrame (w i) (M i)) := by
  have y := (GaussStateE.start v m h p).build h p (fun i => Ambient.regular (r i) (g i))
  exact (GaussFrameE.extract y h p.poly).congr
    (fun i => congrArg gaussFrameData (Ambient.cachedFrame_eq (w i) (M i)).symm)

end ECDLP.RAM
