import Review.formal.TateRAMTransition

/-!
# A uniform program for the signed clearing formula with no recursion tree

Run one bounded row update for each possible suffix start. The input
vector may itself be a computed signal. Each previous row remains live
only while its successor is generated.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Tate.Schedule.Lazy ECDLP.Tate.Suffix
variable {X Y : ∀ i, (p i).K × (p i).K}
    {u v t : ∀ i, Four (p i).K} {E : ∀ i, Clear.Key (I i) → (p i).K}
open ECDLP.Tate.Lattice ECDLP.Parameters
variable [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {pick : ∀ i, Picker (I i)} {d : ∀ i, I i → ℤ} {k : ι → ℕ}

theorem RowE.change (h : RowE e a E pick d n) (eq : ∀ i, n i=k i) :
    RowE e a E pick d k := funext eq ▸ h

namespace Seeds
variable (h : Seeds e a E) (ordered : ∀ i, Ordered (a i) (pick i))
    (s : Signal e a d) (valid : ∀ i, Lattice.Signed (d i))
include h ordered s valid

theorem iterate (idx : NatE e n) (pos : ∀ i, n i < (a i).size)
    (z : RowE e a E pick d (fun i => (a i).size - n i)) :
    RowE e a E pick d (fun i => (a i).size - (n i+1)) := by
  let t := fun i => (⟨(a i).size - (n i+1),by have := pos i; omega⟩ : Fin (a i).size)
  have u := IndexE.enum a t (h.axis.len.sub (idx.add (NatE.lit e 1)))
  have b (i) : rank (a i) ((a i).enum (t i)) = (a i).size - (n i+1) := by
    rw [rank,Equiv.symm_apply_apply]
  refine (h.update ordered s valid u (z.change ?_)).change b
  intro i
  rw [b]
  have := pos i
  omega

theorem rows : RowE e a E pick d (fun _ => 0) := by
  let len := h.axis.len
  let X := fun i k => rowData (E i) (pick i) (a i) (d i) ((a i).size-k)
  have short : ShortStates e (fun i => (a i).size) X := by
    let r := RAM.row (n:=fun i => (a i).size)
    exact RowE.room (h.lift (Over.pull e r)) (fun i => pick (r i)) (fun i => d (r i))
      (fun i => (a (r i)).size - col i)
  have init : Build e (fun i => X i 0) := (h.start pick s valid).data
  let w := visit_over len short
  have step := (h.lift w).iterate (fun i => ordered (RAM.row i)) (s.lift w)
    (fun i => valid (RAM.row i)) (visit_index len short) col_lt ⟨visit_state len short⟩
  have out := Build.fold len h.axis.dim.poly.time X init short step.data
  have last : RowE e a E pick d (fun i => (a i).size-(a i).size) := ⟨out⟩
  exact last.change (fun _ => Nat.sub_self _)

theorem signed :
    FourE e (fun i => (Lazy.scalar (E i)).run (pick i) (Fintype.card (I i)) (d i)) := by
  have q := (h.rows ordered s valid).get h.toPrimeE h.axis.len (fun _ => le_rfl)
  exact q.congr (fun _ => by rw [Suffix.row,Suffix.bottom]; rfl)
end Seeds

end ECDLP.Tate.Uniform
