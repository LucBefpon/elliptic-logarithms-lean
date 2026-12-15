import Review.formal.CorrTheorem

/-!
# Adaptive query cost of the rational finite reduction

Access f n means that f has a decision tree of depth at most n. Each
internal node is one legal dyadic query. Preparation and local arithmetic
are free in this particular model. No regularity of the answers off
the permitted query set is used. This is separate from the TM0 results.
-/
namespace Correlation.Reduction
open Finset
set_option autoImplicit false
abbrev Side (d : ℕ) := Option (Fin d) → Finset ℤ
abbrev Table (d : ℕ) := Matrix (Option (Fin d)) (Option (Fin d)) ℚ

inductive Access {d p : ℕ} {α : Type} : (Oracle d p → α) → ℕ → Prop where
  | pure (a : α) (n : ℕ) : Access (fun _ => a) n
  | ask {H n : ℕ} {U V : Side d} {M : Table d} (k : Cq → Oracle d p → α)
      (width : H*(d+1) ≤ 4*p) (left : Polar.BoxCap H U) (right : Polar.BoxCap H V)
      (grid : Polar.DyadicGrid (3*p) M) (rest : ∀ z, Access (k z) n) :
      Access (fun O => k (O.run U V M) O) (n+1)

namespace Access

variable {d p n m : ℕ} {α β γ : Type} {f : Oracle d p → α} {g : Oracle d p → β}

theorem weaken (h : Access f n) (hl : n ≤ m) : Access f m := by
  induction h generalizing m with
  | pure a => exact pure a m
  | @ask H n U V M k width left right grid _ ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    exact ask k width left right grid fun z => ih z (by omega)

theorem bind (h : Access f n) (k : α → Oracle d p → β) (hk : ∀ x, Access (k x) m) :
    Access (fun O => k (f O) O) (n+m) := by
  induction h with
  | pure a n => exact (hk a).weaken (Nat.le_add_left m n)
  | @ask H n U V M l width left right grid _ ih =>
    rw [Nat.succ_add]
    exact ask (fun z O => k (l z O) O) width left right grid ih

theorem map (h : Access f n) (k : α → β) : Access (fun O => k (f O)) n :=
  h.bind (m := 0) (fun x _ => k x) (fun _ => pure _ 0)

theorem zip (h : Access f n) (hg : Access g m) (k : α → β → γ) :
    Access (fun O => k (f O) (g O)) (n+m) :=
  h.bind (fun x O => k x (g O)) fun x => hg.map (k x)

theorem sum [AddCommMonoid α] {ι : Type} (s : Finset ι) (f : Oracle d p → ι → α)
    (h : ∀ i ∈ s, Access (fun O => f O i) n) :
    Access (fun O => ∑ i ∈ s, f O i) (s.card*n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pure (d:=d) (p:=p) (0:α) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha, card_insert_of_notMem ha, Nat.add_mul, one_mul]
    rw [Nat.add_comm]
    exact (h a (mem_insert_self _ _)).zip (ih (fun i hi => h i (mem_insert_of_mem hi))) (·+·)

theorem times {l : ℕ} (f : Oracle d p → Fin l → Cq)
    (h : ∀ i, Access (fun O => f O i) n) :
    Access (fun O => Reduction.times l (f O)) (l*n) := by
  induction l with
  | zero => exact pure (1,0) _
  | succ l ih =>
    rw [Nat.succ_mul, Nat.add_comm (l*n) n]
    exact (h 0).zip (ih (fun O i => f O i.succ) fun i => h i.succ) Window.pairMul

theorem box (b : Budget d p m) (U V : Side d) (M : Table d) (hu : Polar.BoxCap (side m) U)
    (hv : Polar.BoxCap (side m) V) :
    Access (fun O => Polar.rationalBox p O U V M) 1 :=
  ask (n:=0) (fun z _ => Window.rounded (2*p+2) z)
    b.fits hu hv (Polar.dyadic_grid _ M) (fun _ => pure _ 0)

end Access
end Correlation.Reduction
