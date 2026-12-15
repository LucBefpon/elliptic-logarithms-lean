import Review.formal.GaussRAMPath
import Review.formal.GaussSelectionLoop
import Review.formal.GaussGrowthWord
import Review.formal.GaussWordCharge

/-!
# Uniform cursor initialization, update, and live-size bounds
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

def cursorData {d : ℕ} (x : Cursor d) :=
  Data.pair (.n x.halted.toNat) (.pair (gaussFrameData x.frame) (movesData x.word))
abbrev CursorE (e : Env ι) {d : ι → ℕ} (x : ∀ i, Cursor (d i)) :=
  Build e (fun i => cursorData (x i))

theorem CursorE.frame (v : CursorE e x) : GaussFrameE e (fun i => (x i).frame) := v.snd.fst

theorem CursorE.word (v : CursorE e x) : MovesE e (fun i => (x i).word) := v.snd.snd

theorem CursorE.start (v : GaussFrameE e F) (h : NatE e d) (p : SmallDim e.s d) :
    CursorE e (fun i => ECDLP.Gauss.Selection.start (F i)) := by
  have l := v.firstRotations h p
  exact (BoolE.lit e false).pair ((v.rotations h p.poly l).pair l.moves)

theorem CursorE.feed {m : ∀ i, Move (Fin (d i))}
    (v : CursorE e x) (h : NatE e d) (p : Poly e.s d)
    (j : MoveE e m) (r : GaussFrameE e F) (l : PathE e L) (b : Bool) :
    CursorE e (fun i => ECDLP.Gauss.Selection.feed (x i) (m i) (F i) (L i) b) :=
  (BoolE.lit e b).pair ((r.rotations h p l).pair (v.word.append (l.moves.cons j)))

theorem CursorE.advance (v : CursorE e x) (h : NatE e d) (p : Poly e.s d) :
    CursorE e (fun i => ECDLP.Gauss.Selection.advance (x i)) := by
  have g := v.frame.shear h p
  have m : MoveE e (fun i => (x i).frame.shearMove) := g.fst
  have r : GaussFrameE e (fun i => (x i).frame.move (x i).frame.shearMove) := g.snd
  have k : BoolE e (fun i => (x i).halted) := v.fst
  have z : BoolE e (fun i => decide ((x i).halted = true)) := k.congr fun _ => by simp
  let next := fun i =>
    match ((x i).frame.move (x i).frame.shearMove).pairRotations with
    | none => ECDLP.Gauss.Selection.feed (x i) (x i).frame.shearMove
        ((x i).frame.move (x i).frame.shearMove) (List.finRange (d i)) true
    | some l => ECDLP.Gauss.Selection.feed (x i) (x i).frame.shearMove
        ((x i).frame.move (x i).frame.shearMove) l false
  have u : CursorE e next := by
    apply (r.pairRotations h p).cases
    · intro κ f ρ y b
      exact (Build.lift (v.feed h p m r (PathE.full h p) true) y).congr
        fun i => by simp only [next,b]
    · intro κ f ρ y l b w
      have y₀ : CursorE f (fun i => x (ρ i)) := v.lift y
      apply (y₀.feed (h.lift y) (y.poly p) (Build.lift m y) (r.lift y) w false).congr
      intro i
      simp only [next,b]
  apply (Build.ite _ z v u).congr
  intro i
  simp only [ECDLP.Gauss.Selection.advance]
  split
  · rfl
  · unfold next
    cases ((x i).frame.move (x i).frame.shearMove).pairRotations <;> rfl

def actionSize (d u : ℕ) := d+matrixSize d d (signedSize u)+5
def movesSize (d u N : ℕ) := N+2+vectorSize N (actionSize d u)+1
def cursorSize (d b : ℕ) :=
  frameSize d (Frame.selectedWordBits d b) + movesSize d (shearBits d b) (moveCount d b) + 4

theorem action_size {d u : ℕ} {m : Move (Fin d)} (h : Move.Small (2^u) m) :
    (moveData m).size ≤ actionSize d u := by
  unfold actionSize
  cases m with
  | all => change 2 ≤ _; omega
  | one i =>
    change 2 + (Data.n i.val).size + 1 ≤ _
    have := abs_bits i.val
    omega
  | shear M e =>
    change 2 + (matrixData encI M).size + 1 ≤ _
    have := zLimit_size (M:=M) (a:=u) le_rfl h
    omega

theorem moves_size {d u N : ℕ} {l : Word d} (h : l.length ≤ N)
    (r : ∀ m ∈ l, Move.Small (2^u) m) :
    (movesData l).size ≤ movesSize d u N :=
  Nat.add_le_add_right (Nat.add_le_add ((abs_bits _).trans (Nat.add_le_add_right h _))
    (typedList_bound h (fun m w => action_size (r m w)))) 1

theorem cursor_size {d k b B : ℕ} {F : Frame (Fin d)} (h : F.Isotropic)
    (a : F.Primitive) (r : F.Bounded B) (p : Fits B b) (w : k ≤ Frame.fuel d B) :
    (cursorData (trace F k)).size ≤ cursorSize d b := by
  have g := partial_word F B w
  have v := Frame.select_height h a r p g
  rw [Frame.eval_eq,← trace_frame] at v
  have j := frame_size v
  obtain ⟨l,c,_⟩ := Frame.select_spec h a r
  have t := moves_size (u:=shearBits d b) (g.length_le.trans (l.trans (p.moves d)))
    (fun m e => by
      have s := c m (g.mem e)
      cases m with
      | all | one => trivial
      | shear _ _ => exact fun _ _ => (p.shear _).int (s _ _))
  have b : (Data.n (trace F k).halted.toNat).size ≤ 2 := by
    cases (trace F k).halted <;> exact le_rfl
  unfold cursorData cursorSize
  rw [Data.size_pair,Data.size_pair]
  omega

theorem poly_cursorSize (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => cursorSize (d i) (b i)) := by
  have x := p.shear q
  have y := p.moves q
  have z : Poly s (fun i => Frame.selectedWordBits (d i) (b i)) := by
    unfold Frame.selectedWordBits wordBits growthBits
    psize
  have := poly_frameSize p z
  have := poly_matrixSize p p (poly_signedSize x)
  unfold cursorSize movesSize vectorSize actionSize
  psize

end ECDLP.RAM
