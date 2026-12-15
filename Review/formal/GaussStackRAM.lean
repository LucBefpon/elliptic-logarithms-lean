import Review.formal.GaussStackStep

/-!
# Uniform clocked execution of a bounded first-order stack computation

The resulting RAM program iterates the same local transition code
for the public clock, including any padding after a terminal return.
It needs no access to the mathematical big-step tree.
-/

namespace ECDLP.Gauss.Stack
open ECDLP.RAM ECDLP.Gauss.Growth
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {A K R : ι → Type}
variable {p : ∀ i, Program (A i) (K i) (R i)}
variable {g : ∀ i, Guard (A i) (K i) (R i)}
variable {w : ∀ i, Encoders (A i) (K i) (R i)}


theorem Handlers.step (d : Handlers e p g w) (v : Over e f ρ)
    (x : ∀ j, State (A (ρ j)) (K (ρ j)) (R (ρ j)))
    (h : ∀ j, Valid (g (ρ j)) (x j))
    (b : Build f (fun j => (w (ρ j)).state (x j))) :
    Build f (fun j => (w (ρ j)).state ((p (ρ j)).step (x j))) := by
  have u : Build f (fun j => (w (ρ j)).focus (x j).focus) := b.fst
  have z : Build f (fun j => (w (ρ j)).stack (x j).stack) := b.snd
  have y := kind_build (w:=fun j => w (ρ j)) (x:=fun j => (x j).focus) u
  let q := fun j => kind (x j).focus = 0
  refine Build.branch q (y.eq (NatE.lit _ 0)) ?_ ?_
  · let s := Subtype.val (p:=q)
    have a (j : Subtype q) : ∃ a, (x (s j)).focus = .inl a := by
      have e : kind (x (s j)).focus = 0 := j.property
      cases r : (x (s j)).focus with
      | inl a => exact ⟨a,rfl⟩
      | inr b => rw [r] at e; exact False.elim ((by decide : (1:ℕ) ≠ 0) e)
    choose a e₀ using a
    have t (j : Subtype q) : (g (ρ (s j))).active (a j) := by
      have l := (h (s j)).focus
      rw [e₀] at l
      exact l
    have m : Build (f.pull s) (fun j => (w (ρ (s j))).active (a j)) :=
      (secondD (u.pull s)).congr (fun j => by rw [e₀]; rfl)
    have w₀ := d.inl (v.trans (Over.pull f s)) a (fun j => (x (s j)).stack) t m (z.pull s)
    exact w₀.congr (fun j => by rw [←e₀])
  · let s := Subtype.val (p:=fun j => ¬q j)
    have r (j : {j // ¬q j}) : ∃ r, (x (s j)).focus = .inr r := by
      have e : kind (x (s j)).focus ≠ 0 := j.property
      cases a : (x (s j)).focus with
      | inl a₀ => exact False.elim (e (by rw [a]; rfl))
      | inr b => exact ⟨b,rfl⟩
    choose r e₀ using r
    have t (j : {j // ¬q j}) : (g (ρ (s j))).result (r j) := by
      have l := (h (s j)).focus
      rw [e₀] at l
      exact l
    have m : Build (f.pull s) (fun j => (w (ρ (s j))).result (r j)) :=
      (secondD (u.pull s)).congr (fun j => by rw [e₀]; rfl)
    have w₀ := d.inr (v.trans (Over.pull f s)) r (fun j => (x (s j)).stack) t
      (fun j => (h (s j)).stored) m (z.pull s)
    exact w₀.congr (fun j => by rw [←e₀])

theorem Handlers.run (d : Handlers e p g w) {x : ∀ i, A i} {y : ∀ i, R i}
    {n h L : ι → ℕ} (b : Build e (fun i => (w i).active (x i)))
    (fuel : NatE e n) (time : Subexp e.s n) (depth : Poly e.s h) (fields : Poly e.s L)
    (z : ∀ i, Sizes (g i) (w i) (L i))
    (t : ∀ i, Within (p i) (g i) (x i) (y i) (n i) (h i)) :
    Build e (fun i => (w i).result (y i)) := by
  let u := fun i j => (w i).state ((p i).execute j (x i))
  have seed : Build e (fun i => u i 0) :=
    ((NatE.lit e 0).pair b).pair (NatE.lit e 0)
  have room : ShortStates e n u :=
    (poly_pull (stack_poly depth fields) row).down
      (fun j => (z _).state ((t _).live _))
  have m := d.step (current_over room)
    (fun j => (p (row j)).execute (col j) (x (row j)))
    (fun j => ((t (row j)).live (col j)).toValid) (current_state room)
  have l := Build.loop fuel time u seed room (m.congr (fun j => by
    dsimp only [u]
    rw [Program.execute_succ]))
  have a : Build e (fun i => (w i).state (finish (y i))) :=
    l.congr (fun i => by dsimp only [u]; rw [(t i).terminal le_rfl])
  exact (secondD (firstD a)).congr (fun _ => rfl)

end ECDLP.Gauss.Stack
