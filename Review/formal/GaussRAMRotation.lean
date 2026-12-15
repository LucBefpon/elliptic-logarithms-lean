import Review.formal.GaussProbeStack
import Review.formal.GaussRAMFrame
import Review.formal.RAMRoute

/-!
# Uniform rotation of a frame and a list of coordinate indices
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

theorem GaussFrameE.lift (v : GaussFrameE e F) (u : Over e f ρ) :
    GaussFrameE f (fun i => F (ρ i)) := Build.lift v u

theorem GaussFrameE.envelope (v : GaussFrameE e F) (h : NatE e d) :
    ∃ b : ι → ℕ, Poly e.s b ∧ ∀ i, (F i).Bounded (2^(b i)) := by
  obtain ⟨x,a,u⟩ := v.p.envelope h h
  obtain ⟨y,c,w⟩ := v.q.envelope h h
  refine ⟨_,a.max c,fun i j k => ⟨?_,?_⟩⟩
  · exact (u i j k).trans (Int.ofNat_le.mpr
      (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ _)))
  · exact (w i j k).trans (Int.ofNat_le.mpr
      (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _)))

def frameSize (d b : ℕ) := 2*matrixSize d d (signedSize b)+1

theorem frame_size {d b : ℕ} {F : Frame (Fin d)} (h : F.Bounded (2^b)) :
    (gaussFrameData F).size ≤ frameSize d b := by
  unfold frameSize
  rw [two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add
    (zLimit_size (M:=F.p) le_rfl (fun i j => (h i j).1))
    (zLimit_size (M:=F.q) le_rfl (fun i j => (h i j).2))) 1

theorem poly_frameSize (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => frameSize (d i) (b i)) :=
  ((Bound.lit _ 2).mul (poly_matrixSize p p (poly_signedSize q))).add (Bound.lit _ 1)

theorem GaussFrameE.rotate (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d)
    (a : ∀ i, Fin (d i)) (w : NatE e (fun i => (a i).val)) :
    GaussFrameE e (fun i => (F i).rotate (a i)) := by
  apply Build.pair
  · apply MatE.generate (c:=encI) h h p p
    intro κ f ρ y i j r z
    have m : IntE f (fun k => (F (ρ k)).p (i k) (j k)) := (v.p.lift y).get i j r z
    have n : IntE f (fun k => (F (ρ k)).q (i k) (j k)) := (v.q.lift y).get i j r z
    apply (IntE.ite _ (r.eq (w.lift y)) n.neg m).congr
    intro k
    by_cases u : i k = a (ρ k)
    · simp [Frame.rotate,u]
    · simp [Frame.rotate,Fin.val_inj,u]
  · apply MatE.generate (c:=encI) h h p p
    intro κ f ρ y i j r z
    have m : IntE f (fun k => (F (ρ k)).p (i k) (j k)) := (v.p.lift y).get i j r z
    have n : IntE f (fun k => (F (ρ k)).q (i k) (j k)) := (v.q.lift y).get i j r z
    apply (IntE.ite _ (r.eq (w.lift y)) m n).congr
    intro k
    by_cases u : i k = a (ρ k)
    · simp [Frame.rotate,u]
    · simp [Frame.rotate,Fin.val_inj,u]

def pathData {d : ℕ} (l : Path d) := Data.pair (.n l.length) (listData finData l)
abbrev PathE (e : Env ι) {d : ι → ℕ} (l : ∀ i, Path (d i)) :=
  Build e (fun i => pathData (l i))

theorem PathE.length (v : PathE e L) : NatE e (fun i => (L i).length) := v.fst

theorem PathE.poly (v : PathE e L) : Poly e.s (fun i => (L i).length) :=
  (ListE.length_poly (l:=fun i => (L i).map finData) v.snd).down
    (fun _ => by simp)

theorem PathE.nil (e : Env ι) (d : ι → ℕ) : PathE e (d:=d) (fun _ => []) :=
  (NatE.lit e 0).pair (NatE.lit e 0)

theorem PathE.cons (v : PathE e L) (a : ∀ i, Fin (d i)) (w : NatE e (fun i => (a i).val)) :
    PathE e (fun i => a i :: L i) := v.length.next.pair (w.pair v.snd)

theorem PathE.full (h : NatE e d) (p : Poly e.s d) :
    PathE e (fun i => List.finRange (d i)) := by
  apply Build.pair
  · exact h.congr fun _ => List.length_finRange.symm
  · apply (Build.tabulate h p (fun _ => finData) (tab_index h)).congr
    intro i
    unfold table listData
    congr 1
    apply List.ext_getElem <;> simp

theorem PathE.cases (v : PathE e L) {y : ι → Data}
    (nil : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      (∀ j, L (ρ j) = []) → Build f (fun j => y (ρ j)))
    (cons : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ (a : ∀ j, Fin (d (ρ j))) (t : ∀ j, Path (d (ρ j))), (∀ j, L (ρ j) = a j :: t j) →
        NatE f (fun j => (a j).val) → PathE f t → Build f (fun j => y (ρ j))) :
    Build e y := by
  let p := fun i => (L i).length = 0
  refine Build.branch p (v.length.eq (NatE.lit _ 0)) ?_ ?_
  · exact nil (Over.restrict e p) fun i => List.eq_nil_of_length_eq_zero i.property
  · have h (i : {i // ¬p i}) : ∃ a t, L i.val = a::t := by
      have w : (L i.val).length ≠ 0 := i.property
      cases k : L i.val with
      | nil => exact False.elim (w (by rw [k]; rfl))
      | cons => exact ⟨_,_,rfl⟩
    choose a t g using h
    have z := Over.restrict e (fun i => ¬p i)
    have m : Build (e.pull (Subtype.val : {i // ¬p i} → ι))
        (fun j => .pair (finData (a j)) (listData finData (t j))) :=
      (Build.lift v.snd z).congr (fun i => by rw [g]; rfl)
    have r : NatE _ (fun j => (t j).length) :=
      ((NatE.sub (v.length.lift z) (NatE.lit _ 1))).congr (fun j => by dsimp only; simp [g j])
    exact cons z a t g m.fst (r.pair m.snd)

end ECDLP.RAM
