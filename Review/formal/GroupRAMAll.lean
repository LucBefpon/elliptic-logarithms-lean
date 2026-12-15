import Review.formal.GroupRAMRing

/-! Bounded universal tests via one Boolean accumulator. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth Parameters
variable {ι : Type} {e : Env ι} {n : ι → ℕ}

theorem BoolE.fold (h : NatE e n) (t : Subexp e.s n) (x : ι → ℕ → Bool)
    (z : BoolE e (fun i => x i 0))
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → (∀ j, k j<n (r j)) → BoolE d (fun j => x (r j) (k j)) →
      BoolE d (fun j => x (r j) (k j+1))) :
    BoolE e (fun i => x i (n i)) := by
  let y := fun i k => Data.n (x i k).toNat
  have room : ShortStates e n y := by
    refine (Bound.lit _ 2).down ?_
    intro j
    unfold y
    cases x (row j) (col j) <;> decide
  exact Build.fold h t y z room
    (step (visit_over h room) col (visit_index h room) col_lt (visit_state h room))

theorem BoolE.allFin (h : NatE e n) (t : Subexp e.s n)
    (p : ∀ i, Fin (n i) → Prop) [∀ i, DecidablePred (p i)]
    (test : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ a : ∀ j, Fin (n (r j)), NatE d (fun j => (a j).val) →
      BoolE d (fun j => decide (p (r j) (a j)))) :
    BoolE e (fun i => decide (∀ a, p i a)) := by
  let s := fun i k => decide (∀ a : Fin (n i), a.val < k → p i a)
  have first : BoolE e (fun i => s i 0) :=
    (BoolE.lit e true).congr fun _ => by simp [s]
  refine (BoolE.fold h t s first ?_).congr ?_
  · intro κ d r w k hk lt prev
    have v := test w (fun j => ⟨k j,lt j⟩) hk
    refine (BoolE.and prev v).congr ?_
    intro j
    rw [Bool.eq_iff_iff]
    simp only [s,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b⟩ u hu
      by_cases z : u.val<k j
      · exact a u z
      · rw [show u=⟨k j,lt j⟩ by apply Fin.ext; exact show u.val=k j by omega]
        exact b
    · intro a
      exact ⟨fun u l => a u (Nat.lt_succ_of_lt l), a _ (Nat.lt_succ_self _)⟩
  · intro i
    rw [Bool.eq_iff_iff]
    simp only [s,decide_eq_true_eq]
    exact ⟨fun z a => z a a.isLt, fun z a _ => z a⟩

end ECDLP.RAM

