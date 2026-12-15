import Review.formal.GaussRAMOuter

/-!
# Building all columns without a recursively shared closure

The ascent recomputes at most one quotient path per dimension.
Only the current state and the current rectangular solution table
survive between adjacent iterations of a fold.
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

variable {S : ∀ i, State (rank (d i))}

theorem GaussStateE.atRank (v : GaussStateE e S) (h : NatE e d) (p : SmallDim e.s d)
    (r : ∀ i, Regular (S i)) (t : NatE e m) (q : ∀ i, m i ≤ d i) :
    GaussStateE e (fun i => Outer.atRank (S i) (m i)) := by
  have b := (rank_small p).poly
  obtain ⟨a,u,y,z,w⟩ := v.gram.range h.rank b
  let l := fun i => d i-m i
  let k := h.sub t
  let x := fun i j => stateData (Outer.atRank (S i) (d i-j))
  have g := (Outer.state_poly b y z).1
  have c : ShortStates e l x :=
    (poly_pull g row).down (fun j => Outer.state_small
      (Outer.reached (S j.1) (Nat.sub_le _ (col j))) (r j.1) (w j.1))
  have o : Build e (fun i => x i 0) :=
    Build.congr v fun _ => by simp only [x,Nat.sub_zero,Outer.top]
  have a₀ := visit_over k c
  let m₀ := fun j : Rows l => d j.1 - (col j+1)
  have u₀ : NatE (visit k c) m₀ := NatE.sub (h.lift a₀) (visit_index k c).next
  have s₀ : SmallDim (visit k c).s m₀ :=
    (a₀.smallDim p).down (fun _ => Nat.sub_le _ _)
  have mlt (j : Rows l) : col j < d j.1 := (col_lt j).trans_le (Nat.sub_le _ _)
  have tlt (j : Rows l) : m₀ j < d j.1 := by have := mlt j; unfold m₀; omega
  have s : GaussStateE (visit k c) (fun j => Outer.atRank (S j.1) (m₀ j+1)) := by
    apply (visit_state k c).congr
    intro j
    have := mlt j
    change stateData (Outer.atRank (S j.1) (d j.1-col j)) =
      stateData (Outer.atRank (S j.1) (m₀ j+1))
    rw [show d j.1 - col j = m₀ j+1 by unfold m₀; omega]
  have step : Build (visit k c) (fun j => x (row j) (col j+1)) := by
    have y := GaussStateE.next (n:=fun j => rank (m₀ j))
      (S:=fun j => Outer.atRank (S j.1) (m₀ j+1)) s u₀.rank (rank_small s₀)
      (fun j => Outer.regular (r j.1) (tlt j))
    exact Build.congr y fun j => congrArg stateData (Outer.descent (S j.1) (tlt j)).symm
  have f : Poly e.s l := p.poly.down (fun _ => Nat.sub_le _ _)
  apply (Build.fold k f.time x o c step).congr
  intro i
  simp only [x]
  rw [Nat.sub_sub_self (q i)]

theorem GaussStateE.build (v : GaussStateE e S) (h : NatE e d) (p : SmallDim e.s d)
    (r : ∀ i, Regular (S i)) :
    ZMatE e (fun i => ECDLP.Gauss.Quotient.build (d i) (S i)) := by
  have b := (rank_small p).poly
  obtain ⟨a,u,y,z,w⟩ := v.gram.range h.rank b
  let x := fun i k => matrixData encI (ECDLP.Gauss.Quotient.build k (Outer.atRank (S i) k))
  have g := (Outer.state_poly b y z).2
  have c : ShortStates e d x := (poly_pull g row).down
    (fun j => Outer.result_small (Outer.reached (S j.1) (col_lt j).le) (r j.1) (w j.1))
  have t := visit_over h c
  have k := visit_index h c
  have q : SmallDim (visit h c).s col := (t.smallDim p).down (fun j => (col_lt j).le)
  let A := fun j : Rows d => Outer.atRank (S j.1) (col j+1)
  have l : GaussStateE (visit h c) A :=
    GaussStateE.atRank (S:=fun j => S (row j)) (v.lift t) (h.lift t) (t.smallDim p)
      (fun _ => r _) k.next (fun j => col_lt j)
  have f : ZMatE (visit h c) (fun j => ECDLP.Gauss.Quotient.build (col j)
      (nextState (A j))) := by
    apply (visit_state h c).congr
    intro j
    exact congrArg (fun U => matrixData encI (ECDLP.Gauss.Quotient.build (col j) U))
      (Outer.descent (S j.1) (col_lt j))
  have o := GaussStateE.assemble (n:=fun j => rank (col j)) (d:=col) (S:=A) l f k.rank k
    (rank_small q) q.poly (fun j => Outer.regular (r j.1) (col_lt j))
  have step : Build (visit h c) (fun j => x (row j) (col j+1)) :=
    Build.congr o fun j => congrArg (matrixData encI) (build_succ (d:=col j) (A j)).symm
  exact (Build.fold h p.poly.time x (NatE.lit e 0) c step).congr
    fun _ => by simp only [x,Outer.top]

end ECDLP.RAM
