import Review.formal.GaussRAMSearch
import Review.formal.GaussRunCharge

/-!
# Uniform folds along a chain of Schur projections

Recomputing the matrix for each rank costs a polynomial factor.
This avoids any assumption that evaluating a matrix entry shares
the computation of its parent or the table at a preceding rank.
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

namespace Projected
section
variable {n k : ℕ}

def atRank : {n : ℕ} → QMat n → ∀ m, QMat m
  | 0,_,_ => 0
  | n+1,G,m => if h : n+1=m then h ▸ G else atRank (project G) m

theorem top (G : QMat n) : atRank G n = G := by
  cases n with
  | zero => ext i; exact i.elim0
  | succ n => simp [atRank]

theorem descent (G : QMat n) (q : k<n) :
    atRank G k = project (atRank G (k+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [atRank,dite_eq_right (Ne.symm q.ne)]
    by_cases t : k=n
    · subst k
      rw [top,top]
    · rw [atRank,dite_eq_right (show n+1 ≠ k+1 by omega)]
      exact ih _ (by omega)

theorem chain (G : QMat n) (q : k≤n) : Chain G k (atRank G k) := by
  induction q using Nat.decreasingInduction with
  | self => rw [top]; exact .start
  | of_succ k e ih =>
    rw [descent G e]
    simpa only [tabulate_eq,project_is] using ih.step

end
end Projected

theorem QMatE.atRank (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) (t : NatE e m) (q : ∀ i, m i ≤ n i) :
    QMatE e (fun i => Projected.atRank (G i) (m i)) := by
  obtain ⟨a,u,ha,hu,g⟩ := v.window h p r
  let l := fun i => n i-m i
  let k := h.sub t
  let x := fun i j => matrixData encQ (Projected.atRank (G i) (n i-j))
  have d := poly_minor p ha hu
  have w := poly_matrixSize p p (poly_rationalSize ha (d.add hu))
  have b : ShortStates e l x :=
    (poly_pull w row).down fun j => range_size
      (((Projected.chain (G j.1) (Nat.sub_le _ (col j))).window (g j.1)).range)
  have o : Build e (fun i => x i 0) :=
    Build.congr v fun _ => by simp [x,Projected.top]
  have z := visit_over k b
  let m₀ := fun j : Rows l => n j.1 - (col j+1)
  have u₀ : NatE (visit k b) m₀ := NatE.sub (h.lift z) (visit_index k b).next
  have mlt (j : Rows l) : col j < n j.1 := (col_lt j).trans_le (Nat.sub_le _ _)
  have s : QMatE (visit k b) (fun j => Projected.atRank (G j.1) (m₀ j+1)) := by
    apply (visit_state k b).congr
    intro j
    have := mlt j
    change matrixData encQ (Projected.atRank (G j.1) (n j.1-col j)) =
      matrixData encQ (Projected.atRank (G j.1) (m₀ j+1))
    rw [show n j.1 - col j = m₀ j+1 by unfold m₀; omega]
  have step : Build (visit k b) (fun j => x (row j) (col j+1)) := by
    apply Build.congr (s.project u₀ ((z.poly p).down (fun _ => Nat.sub_le _ _)))
    intro j
    change matrixData encQ (DLog.Kannan.project (Projected.atRank (G j.1) (m₀ j+1))) =
      matrixData encQ (Projected.atRank (G j.1) (m₀ j))
    have := mlt j
    rw [Projected.descent (G j.1) (show m₀ j < n j.1 by unfold m₀; omega)]
  have f : Poly e.s l := p.down (fun _ => Nat.sub_le _ _)
  apply (Build.fold k f.time x o b step).congr
  intro i
  simp only [x]
  rw [Nat.sub_sub_self (q i)]

end ECDLP.RAM
