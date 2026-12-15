import Review.formal.GaussRAMSize
import Review.formal.GaussStackRAM
import Review.formal.GaussElimCost

/-!
# Choosing a pivot and producing the exact Schur complement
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

open DLog.Kannan (project)

def pick {n : ℕ} (p : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if h : k < n then if p ⟨k,h⟩ then k else pick p k else pick p k

theorem pick_lt {n : ℕ} (p : Fin (n+1) → Bool) (k : ℕ) : pick p k < n+1 := by
  induction k with
  | zero => simp [pick]
  | succ k ih => rw [pick]; split <;> [split; skip] <;> assumption

def picked {n : ℕ} (p : Fin (n+1) → Bool) : Fin (n+1) :=
  ⟨pick p (n+1),pick_lt _ _⟩

theorem pick_hit {n : ℕ} {p : Fin (n+1) → Bool} {j : Fin (n+1)} (h : p j)
    (k : ℕ) (u : j.val < k) : p ⟨pick p k,pick_lt _ _⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases y : k < n+1
    · by_cases f : p ⟨k,y⟩
      · simpa only [pick,dite_eq_left y,ite_eq_left f] using f
      · have g : j.val ≠ k := by
          intro e
          have a : j = ⟨k,y⟩ := Fin.ext e
          exact f (a ▸ h)
        have z := ih (by omega)
        simpa only [pick,dite_eq_left y,ite_eq_right f] using z
    · simpa only [pick,dite_eq_right y] using ih (by omega)

theorem NatE.picked {n : ι → ℕ} (h : NatE e (fun i => n i+1))
    (p : Poly e.s (fun i => n i+1)) (P : ∀ i, Fin (n i+1) → Bool)
    (v : BoolE (tab h) (fun i => P i.1 i.2)) :
    NatE e (fun i => (RAM.picked (P i)).val) := by
  let x (i : ι) (k : ℕ) := Data.n (pick (P i) k)
  have q : ShortStates e (fun i => n i+1) x :=
    (poly_pull ((poly_bits p).add (Bound.lit _ 1)) row).down (fun j =>
      Nat.add_le_add_right (bits_monotone (pick_lt _ _).le) 1)
  apply Build.fold h p.time x (NatE.lit e 0) q
  have u := visit_index h q
  have a : NatE (visit h q) (fun j => pick (P j.1) (col j)) := visit_state h q
  have b : BoolE (visit h q) (fun j => P j.1 j.2) := v.lift (visit_tab h q)
  apply NatE.congr (NatE.ite (fun j => P j.1 j.2 = true)
    (b.congr (fun i => by cases P i.1 i.2 <;> rfl)) u a)
  intro j
  simp only [pick,dite_eq_left (col_lt j)]
  rfl

theorem NatE.swap {i j k : ∀ t, Fin (n t)}
    (a : NatE e (fun t => (i t).val)) (b : NatE e (fun t => (j t).val))
    (c : NatE e (fun t => (k t).val)) :
    NatE e (fun t => (Equiv.swap (i t) (j t) (k t)).val) := by
  apply NatE.congr (NatE.ite _ (c.eq a) b (NatE.ite _ (c.eq b) a c))
  intro t
  simp only [Equiv.swap_apply_def,Fin.ext_iff]
  split <;> [rfl; split <;> rfl]

theorem NatE.dropOne (h : NatE e (fun i => n i + 1)) : NatE e n :=
  NatE.congr (h.sub (NatE.lit _ 1)) (fun _ => Nat.add_sub_cancel _ _)

theorem NatE.next (h : NatE e n) : NatE e (fun i => n i + 1) := h.add (NatE.lit _ 1)

theorem QMatE.swapRows {G : ∀ i, QMat (n i+1)}
    (v : QMatE e G) (h : NatE e (fun i => n i + 1))
    (p : Poly e.s (fun i => n i+1)) (j : ∀ i, Fin (n i+1))
    (k : NatE e (fun i => (j i).val)) : QMatE e (fun i => Recursion.swapRows (G i) (j i)) := by
  apply MatE.generate h h p p
  intro κ f ρ y r c u w
  exact (v.lift y).get (fun i => Equiv.swap 0 (j (ρ i)) (r i)) c
    (NatE.swap (i:=fun _ => 0) (j:=fun t => j (ρ t)) (k:=r)
      (NatE.lit f 0) (k.lift y) u) w

theorem QMatE.project {G : ∀ i, QMat (n i+1)}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => DLog.Kannan.project (G i)) := by
  apply MatE.generate h h p p
  intro κ f ρ y j k u w
  have z := (v.lift y)
  let zero : ∀ t, Fin (n (ρ t)+1) := fun _ => 0
  let js := fun t => (j t).succ
  let ks := fun t => (k t).succ
  have h₀ := NatE.lit f 0
  apply RatE.congr (RatE.sub (z.get js ks u.next w.next)
    (RatE.div (RatE.mul (z.get js zero u.next h₀) (z.get zero ks h₀ w.next))
      (z.get zero zero h₀ h₀)))
  intro t
  simp only [DLog.Kannan.project,DLog.FastMatrix.tabulate_eq,Matrix.of_apply,zero,js,ks]

end ECDLP.RAM
