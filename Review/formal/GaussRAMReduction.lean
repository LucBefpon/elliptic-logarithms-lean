import Review.formal.GaussRAMCursor
import Review.formal.GaussReduction

/-!
# Closed first-order reduction from rational widths and phase to the scalar Fourier route

The rank and the initial frame bound are computed inputs. No path,
frame, shortest vector, precision exponent, or visit count is supplied.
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

open ECDLP.Gauss.QPacket (Word)
variable {X Y : ∀ i, Word (d i)}

open ECDLP.Gauss.Selection
open ECDLP.Parameters (bits)
variable {x : ∀ i, Cursor (d i)}

theorem GaussFrameE.selection (v : GaussFrameE e F) (h : NatE e d) (p : SmallDim e.s d)
    (w : NatE e B) (a : ∀ i, (F i).Isotropic) (r : ∀ i, (F i).Primitive)
    (u : ∀ i, (F i).Bounded (B i)) :
    let L := fun i => (F i).select (B i)
    WordE e L ∧ GaussFrameE e (fun i => (F i).eval (L i)) := by
  let N := fun i => Frame.fuel (d i) (B i)
  let σ := fun i k => cursorData (trace (F i) k)
  have n : NatE e N := h.selectionFuel p.poly w
  have t : Poly e.s N := (h.maxDet p.poly w).width
  have s : ShortStates e N σ :=
    (poly_pull (poly_cursorSize p.poly w.width) row).down
      fun j => cursor_size (a _) (r _) (u _) (two_budget le_rfl) (col_lt j).le
  have y := current_over s
  have g : CursorE (current s) (fun j => trace (F (row j)) (col j)) := current_state s
  have step : Build (current s) (fun j => σ (row j) (col j+1)) :=
    (g.advance (h.lift y) (y.poly p.poly)).congr fun i => by simp only [σ,ECDLP.Gauss.Selection.trace]
  have z : CursorE e (fun i => trace (F i) (N i)) :=
    Build.loop n t.time σ (CursorE.start v h p) s step
  exact ⟨z.word.snd.congr (fun i => by simp only [N,final_word]),
    z.frame.congr (fun i => by simp only [N,final_frame])⟩

theorem ZMatE.packetInverse {U : ∀ i, ZMat (d i)} (v : ZMatE e U) (h : NatE e d)
    (p : Poly e.s d) : ZMatE e (fun i => ECDLP.Gauss.QPacket.inverse (U i)) :=
  MatE.congr (v.detAdj h p) fun _ => by
    simp [ECDLP.Gauss.QPacket.inverse,integerDet_eq,DLog.FastMatrix.integerAdjugate_eq]

theorem reductionE : ReductionE := by
  intro ι e d B w M h p v x y r g a
  have f := GaussFrameE.cached x y h p r g
  have t := fun i => ECDLP.Numerics.Cost.cached_properties (r i) (g i)
  obtain ⟨l,m⟩ := f.selection h p v (fun i => (t i).1) (fun i => (t i).2) a
  have u := m.p.transpose h h p.poly p.poly
  exact ⟨l,u,ZMatE.packetInverse u h p.poly⟩

end ECDLP.RAM
