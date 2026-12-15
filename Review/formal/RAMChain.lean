import Review.formal.TateRAMJob
import Review.formal.RAMLength

/-!
# Finite sequences of marked rows

The length is computed. A fold from the right uses one suffix state,
one index into the original sequence and the original context.
-/
namespace ECDLP.RAM.MarkerProgram
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
open ECDLP.Tate.Uniform
open MathProofs.EllipticThreshold.ThetaMarker
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {r : β → Data} {l m : ι → List α}
variable {d n D j : ι → ℕ}

def enc (c : α → Data) (l : List α) := pack (l.map c)
abbrev Chain (e : Env ι) (c : α → Data) (l : ι → List α) :=
  Build e (fun i => enc c (l i))

namespace Chain

theorem ofFn (c : α → Data) {m : ℕ} (x : Fin m → α) :
    vectorData c x = enc c (List.ofFn x) := by
  simp only [vectorData,table,enc,List.map_ofFn,Function.comp_def]

theorem lift (h : Chain e c l) (w : Over e f ρ) :
    Chain f c (fun i => l (ρ i)) := Build.lift (r:=ρ) h w

theorem vec (h : Chain e c l) : VecE e c (fun i => (l i).get) :=
  Build.congr h fun _ => by rw [ofFn,List.ofFn_get]

theorem nil (e : Env ι) (c : α → Data) : Chain e c (fun _ => []) := NatE.lit e 0

theorem cons {x : ι → α} (h : Chain e c l) (u : Build e (fun i => c (x i))) :
    Chain e c (fun i => x i :: l i) := u.pair h

theorem poly (h : Chain e c l) : Poly e.s (fun i => (l i).length) := by
  refine h.size.down ?_
  intro i
  simpa only [enc,List.length_map] using pack_length ((l i).map c)

theorem length (h : Chain e c l) (u : NatE e n) (p : Poly e.s n) (v : ∀ i, (l i).length ≤ n i) :
    NatE e (fun i => (l i).length) := by
  have a : ListE e (fun i => (l i).map c) := h
  exact (a.length u p.time (fun i => by rw [List.length_map]; exact v i)).congr
    fun _ => List.length_map _

theorem map (h : Chain e c l) (u : NatE e (fun i => (l i).length)) (t : ι → α → β)
    (step : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ → ∀ x : κ → α,
      Build f (fun i => c (x i)) → Build f (fun i => r (t (ρ i) (x i)))) :
    Chain e r (fun i => (l i).map (t i)) := by
  have a : VecE e r (fun i j => t i ((l i).get j)) := by
    apply VecE.generate u h.poly
    intro κ f ρ w j q
    exact step w _ ((h.vec.lift w).get j q)
  apply Build.congr a
  intro i
  rw [ofFn]
  change enc r (List.ofFn (t i ∘ (l i).get)) = _
  rw [←List.map_ofFn,List.ofFn_get]

theorem descend (h : Chain e c l) (u : NatE e (fun i => (l i).length))
    (a : ι → List α → Data) (seed : Build e (fun i => a i []))
    (p : Poly (scaleAt e.s (row (n:=fun i => (l i).length))) (fun j =>
      (a j.1 ((l j.1).drop ((l j.1).length-j.2.val))).size))
    (step : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ x : κ → α, ∀ t : κ → List α, Build f (fun i => c (x i)) →
      Build f (fun i => a (ρ i) (t i)) → Build f (fun i => a (ρ i) (x i :: t i))) :
    Build e (fun i => a i (l i)) := by
  let n := fun i => (l i).length
  let z := fun i j => a i ((l i).drop (n i-j))
  have room : ShortStates e n z := p
  have start : Build e (fun i => z i 0) := seed.congr (fun _ => by simp [z,n])
  have next : Build (visit u room) (fun j => z (row j) (col j+1)) := by
    let w := visit_over u room
    let idx (j : Rows n) := n (row j) - (col j+1)
    have k : NatE (visit u room) idx := NatE.sub (u.lift w) ((visit_index u room).add (NatE.lit _ 1))
    have v (j : Rows n) : idx j < n (row j) := by
      have hlt : col j < n (row j) := col_lt j
      unfold idx
      omega
    let x := fun j => (l (row j)).get ⟨idx j,v j⟩
    let t := fun j : Rows n => (l (row j)).drop (n (row j)-col j)
    have s := step w x t ((h.vec.lift w).get (fun j => ⟨idx j,v j⟩) k) (visit_state u room)
    apply s.congr
    intro j
    have q : idx j+1 = n (row j)-col j := by
      have hlt : col j < n (row j) := col_lt j
      unfold idx
      omega
    change a (row j) (x j :: t j) = a (row j) ((l (row j)).drop (idx j))
    rw [List.drop_eq_getElem_cons (v j),q]
    rfl
  exact (Build.fold u h.poly.time z start room next).congr (fun _ => by simp [z,n])

theorem packAppend (l m : List Data) : (pack (l++m)).size ≤ (pack l).size+(pack m).size := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append,pack_cons,Data.size_pair]
    omega

theorem append (h : Chain e c l) (u : NatE e (fun i => (l i).length)) (v : Chain e c m) :
    Chain e c (fun i => l i ++ m i) := by
  apply descend h u (fun i a => enc c (a++m i)) (v.congr fun i => by simp)
  · refine (poly_pull (h.size.add v.size) row).down ?_
    intro j
    simp only [enc,List.map_append,List.map_drop]
    exact (packAppend _ _).trans (Nat.add_le_add_right (pack_drop _ _) _)
  · intro κ f ρ w x t q a
    exact q.pair a

end Chain

end ECDLP.RAM.MarkerProgram

