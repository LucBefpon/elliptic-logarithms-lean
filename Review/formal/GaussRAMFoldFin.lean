import Review.formal.GaussRAMProjection

/-!
# Uniform folds over the canonical finite enumeration

The invariant can refer to the next index. It controls all stored
partial values, including the state before the final iteration.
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

open DLog.RationalLLL (sweep firstViolation potential coefficients corrections readTable read_store
  iterate fuel denominator)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.Kannan (project)
variable {δ : ι → ℚ}


def after {A : Type} {n : ℕ} (f : A → Fin n → A) (x : A) (k : ℕ) :=
  ((List.finRange n).take k).foldl f x

theorem after_step {A : Type} {n k : ℕ} (f : A → Fin n → A) (x : A) (h : k < n) :
    after f x (k+1) = f (after f x k) ⟨k,h⟩ := by
  have a : k < (List.finRange n).length := by simpa using h
  rw [after,after,List.take_succ_eq_append_getElem a,List.foldl_append,List.getElem_finRange]
  rfl

theorem after_end {A : Type} {n : ℕ} (f : A → Fin n → A) (x : A) :
    after f x n = (List.finRange n).foldl f x := by
  rw [after,List.take_of_length_le (by simp : (List.finRange n).length ≤ n)]

theorem Build.foldFin {A : ι → Type} (h : NatE e n) (p : Subexp e.s n)
    (F : ∀ i, A i → Fin (n i) → A i) (x : ∀ i, A i) (c : ∀ i, A i → Data)
    (I : ∀ i, ℕ → A i → Prop)
    (init : ∀ i, I i 0 (x i))
    (next : ∀ i (j : Fin (n i)) y, I i j.val y → I i (j.val+1) (F i y j))
    (w : Poly e.s b) (z : ∀ i (j : Fin (n i)) y, I i j.val y → (c i y).size ≤ b i)
    (seed : Build e (fun i => c i (x i)))
    (step : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ (j : ∀ t, Fin (n (ρ t))) (y : ∀ t, A (ρ t)), NatE f (fun t => (j t).val) →
      (∀ t, I (ρ t) (j t).val (y t)) → Build f (fun t => c (ρ t) (y t)) →
      Build f (fun t => c (ρ t) (F (ρ t) (y t) (j t)))) :
    Build e (fun i => c i ((List.finRange (n i)).foldl (F i) (x i))) := by
  have live (i : ι) (k : ℕ) (q : k ≤ n i) : I i k (after (F i) (x i) k) := by
    induction k with
    | zero => exact init i
    | succ k ih =>
      rw [after_step _ _ q]
      exact next _ ⟨k,q⟩ _ (ih (Nat.le_of_succ_le q))
  let r := fun i k => c i (after (F i) (x i) k)
  have u : ShortStates e n r :=
    (poly_pull w row).down (fun j => z j.1 j.2 _ (live j.1 _ j.2.isLt.le))
  have l := step (visit_over h u) (fun i => i.2) (fun i => after (F i.1) (x i.1) (col i))
    (visit_index h u) (fun i => live i.1 _ i.2.isLt.le) (visit_state h u)
  have d : Build (visit h u) (fun j => r (row j) (col j+1)) := by
    apply l.congr
    intro j
    simp only [r,after_step _ _ (col_lt j)]
    rfl
  exact (Build.fold h p r seed u d).congr fun _ => by simp only [r,after_end]

theorem NatE.lcm {a b : ι → ℕ} (x : NatE e a) (y : NatE e b) :
    NatE e (fun i => (a i).lcm (b i)) :=
  ((x.mul y).div (x.gcd y)).congr fun _ => (Nat.lcm_eq_mul_div _ _).symm

theorem NatE.divisors {D x : ι → ℕ} (h : NatE e n) (p : Poly e.s n)
    (b : Poly e.s u) (w : ∀ i, 0 < D i) (t : ∀ i, Fits (D i) (u i))
    (F : ∀ i, ℕ → Fin (n i) → ℕ) (v : NatE e x)
    (a : ∀ i, x i ∣ D i) (l : ∀ i y, y ∣ D i → ∀ j, F i y j ∣ D i)
    (step : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ (j : ∀ t, Fin (n (ρ t))) (y : κ → ℕ), NatE f (fun t => (j t).val) →
      (∀ t, y t ∣ D (ρ t)) → NatE f y → NatE f (fun t => F (ρ t) (y t) (j t))) :
    NatE e (fun i => (List.finRange (n i)).foldl (F i) (x i)) :=
  Build.foldFin (A:=fun _ => ℕ) h p.time F x (fun _ => Data.n) (fun i _ y => y ∣ D i)
    a (fun i j y q => l i y q j) (b.add (Bound.lit _ 2))
    (fun i _ _ q => Nat.add_le_add_right (bits_upper ((t i).down (Nat.le_of_dvd (w i) q))) 1)
    v step

end ECDLP.RAM
