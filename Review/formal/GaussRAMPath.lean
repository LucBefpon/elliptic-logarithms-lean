import Review.formal.GaussRAMShear

/-!
# Streaming winning coordinate paths into the Fourier word
Only the path being appended and the accumulated word are materialized.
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

theorem PathE.index (v : PathE e L) (k : NatE e n)
    (u : ∀ i, n i < (L i).length) : NatE e (fun i => ((L i)[n i]'(u i)).val) := by
  have f : ListE e (fun i => (L i).map finData) := v.snd
  exact (f.get k (fun i => by rw [List.length_map]; exact u i)).congr
    fun i => by simp only [List.getElem_map,finData]

theorem GaussFrameE.rotations (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d)
    (w : PathE e L) : GaussFrameE e (fun i => (F i).walk ((L i).map Move.one)) := by
  let N := fun i => (L i).length
  let G := fun i k => (F i).walk (((L i).take k).map Move.one)
  let x := fun i k => gaussFrameData (G i k)
  obtain ⟨b,r,a⟩ := v.envelope h
  have room : ShortStates e N x := (poly_pull (poly_frameSize p r) row).down
    fun j => frame_size ((a (row j)).rotations _)
  have seed : Build e (fun i => x i 0) := v.congr fun _ => by simp [x,G]
  have step : Build (visit w.length room) (fun j => x (row j) (col j+1)) := by
    have z := visit_over w.length room
    have l : PathE _ (fun j => L (row j)) := Build.lift w z
    have t := l.index (visit_index w.length room) (fun j => col_lt j)
    have g : GaussFrameE _ (fun j => G (row j) (col j)) := visit_state w.length room
    apply (g.rotate (h.lift z) (z.poly p) (fun j => (L (row j))[col j]'(col_lt j)) t).congr
    intro j
    simp only [x,G,List.take_succ_eq_append_getElem (col_lt j),List.map_append,Frame.walk_append]
    rfl
  exact (Build.fold w.length w.poly.time x seed room step).congr fun i => by simp only [x,G,List.take_length]

def movesData {d : ℕ} (l : Word d) := Data.pair (.n l.length) (wordData l)
abbrev MovesE (e : Env ι) {d : ι → ℕ} (l : ∀ i, Word (d i)) :=
  Build e (fun i => movesData (l i))

theorem MovesE.length (v : MovesE e X) : NatE e (fun i => (X i).length) := v.fst

theorem MovesE.cons {m : ∀ i, Move (Fin (d i))} (v : MovesE e X) (w : MoveE e m) :
    MovesE e (fun i => m i :: X i) := v.length.next.pair (w.pair v.snd)

theorem PathE.moves (v : PathE e L) : MovesE e (fun i => (L i).map Move.one) := by
  apply Build.pair
  · exact v.length.congr (fun _ => (List.length_map _).symm)
  · let f := fun i (j : Fin (L i).length) => moveData (.one ((L i).get j))
    have w := tab_over v.length
    have l : PathE _ (fun j => L (row j)) := Build.lift v w
    have a := l.index (tab_index v.length) (fun j => col_lt j)
    apply (Build.tabulate v.length v.poly f ((NatE.lit _ 0).pair a)).congr
    intro i
    have g : List.ofFn (f i) = ((L i).map Move.one).map moveData := by
      have y := congrArg (fun l => (l.map Move.one).map moveData) (List.ofFn_get (L i))
      simp only [List.map_ofFn] at y
      exact y
    simp only [table,wordData,g]

theorem packed_append (l m : List Data) : (pack (l++m)).size ≤ (pack l).size+(pack m).size := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append,pack_cons,Data.size_pair]
    omega

theorem ListE.appendCounted {l m : ι → List Data}
    (v : ListE e l) (u : NatE e (fun i => (l i).length)) (w : ListE e m) :
    ListE e (fun i => l i ++ m i) := by
  let N := fun i => (l i).length
  let s := fun i k => pack (((l i).drop (N i-k)) ++ m i)
  have room : ShortStates e N s :=
    (poly_pull (v.size.add w.size) row).down fun _ =>
      (packed_append _ _).trans (Nat.add_le_add_right (pack_drop _ _) _)
  have seed : Build e (fun i => s i 0) := w.congr fun _ => by simp [s,N]
  have step : Build (visit u room) (fun j => s (row j) (col j+1)) := by
    have z := visit_over u room
    let ix := fun j : Rows N => N (row j) - (col j+1)
    have a : NatE _ ix := NatE.sub (u.lift z) (visit_index u room).next
    have b (j : Rows N) : ix j < N (row j) := by
      have t : col j < N (row j) := col_lt j
      unfold ix
      omega
    have y : ListE (visit u room) (fun j => l (row j)) := v.lift z
    apply ((y.get a b).pair (visit_state u room)).congr
    intro j
    have g : ix j + 1 = N (row j) - col j := by
      have t : col j < N (row j) := col_lt j
      unfold ix
      omega
    change _ = pack (((l (row j)).drop (ix j)) ++ _)
    rw [List.drop_eq_getElem_cons (b j),g]
    rfl
  exact (Build.fold u v.length_poly.time s seed room step).congr fun _ => by simp [s,N]

theorem MovesE.append (v : MovesE e X) (w : MovesE e Y) :
    MovesE e (fun i => X i ++ Y i) := by
  have a : ListE e (fun i => (X i).map moveData) := v.snd
  have b : ListE e (fun i => (Y i).map moveData) := w.snd
  apply Build.pair
  · exact (v.length.add w.length).congr fun _ => List.length_append.symm
  · apply (a.appendCounted (v.length.congr (fun _ => (List.length_map _).symm)) b).congr
    intro i
    simp only [wordData,List.map_append]

end ECDLP.RAM
