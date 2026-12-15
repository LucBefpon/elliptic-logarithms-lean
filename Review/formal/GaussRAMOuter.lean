import Review.formal.GaussRAMAssemble

/-!
# The path of all quotient states and its uniform encoding bounds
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

namespace Outer

section
variable {d m N a u : ℕ}

def atRank : {d : ℕ} → State (rank d) → ∀ m, State (rank m)
  | 0,_,_ => ⟨0,0⟩
  | d+1,S,m => if h : d+1=m then h ▸ S else atRank (nextState S) m

theorem top (S : State (rank d)) : atRank S d = S := by
  cases d with
  | zero =>
    obtain ⟨G,J⟩ := S
    have y : G=0 := Matrix.ext fun i _ => i.elim0
    have z : J=0 := Matrix.ext fun i _ => i.elim0
    rw [y,z]
    rfl
  | succ d => simp [atRank]

theorem descent (S : State (rank d)) (q : m < d) :
    atRank S m = nextState (atRank S (m+1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [atRank,dite_eq_right (Ne.symm q.ne)]
    by_cases h : m=d
    · subst m
      rw [top,top]
    · rw [atRank,dite_eq_right (show d+1 ≠ m+1 by omega)]
      exact ih _ (by omega)

theorem reached (S : State (rank d)) (q : m≤d) : Reached S (rank m) (atRank S m) := by
  induction q using Nat.decreasingInduction with
  | self => rw [top]; exact .start
  | of_succ m e ih =>
    rw [descent S e]
    exact ih.step

def stateSize (N a u : ℕ) :=
  matrixSize N N (rationalSize (stateBits N u a) (denBits N u))+
    matrixSize N N (signedSize (stateBits N u a))+1

def resultSize (N a u : ℕ) := matrixSize N N (signedSize (outputBits N u a))

theorem state_small {S : State N} {T : State m} (r : Reached S m T) (w : Regular S)
    (g : Range S.G N a u) : (stateData T).size ≤ stateSize N a u := by
  obtain ⟨D,p,q,c⟩ := g.common
  have h := r.invariant w p c
  have t := r.limit w p c g.gram
  have b := q.state (show Fits (2^a) a from le_rfl) N
  obtain ⟨E,e,l,y,_⟩ := r.common w p c
  have j : Range T.G N (stateBits N u a) (denBits N u) :=
    ⟨h.1,t.1.mono b,E,e,(q.den N).down l,y⟩
  exact Nat.add_le_add_right (Nat.add_le_add (range_size j)
    (zLimit_size h.1 (b.matrix t.2))) 1

theorem result_small {S : State N} {T : State (rank m)} (r : Reached S (rank m) T)
    (w : Regular S) (g : Range S.G N a u) :
    (matrixData encI (build m T)).size ≤ resultSize N a u := by
  obtain ⟨D,p,q,c⟩ := g.common
  have h := (r.invariant w p c).1
  have l : m ≤ N := by rw [rank_eq] at h; omega
  have y := (q.output (show Fits (2^a) a from le_rfl) N).matrix (r.build w p c g.gram)
  apply (matrix_size (fun i j => encI_abs (y i j))).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul h
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 2) 1)) 2

theorem regular {S : State (rank d)} (h : Regular S) (q : m≤d) : Regular (atRank S m) := by
  induction q using Nat.decreasingInduction with
  | self => rw [top]; exact h
  | of_succ m e ih => rw [descent S e]; exact ih.nextState

end

theorem state_poly (p : Poly s N) (y : Poly s a) (z : Poly s u) :
    Poly s (fun i => stateSize (N i) (a i) (u i)) ∧
    Poly s (fun i => resultSize (N i) (a i) (u i)) := by
  have b : Poly s (fun i => stateBits (N i) (u i) (a i)) := by
    simp only [stateBits,arrangedBits,partnerBits,reducedBits,creditBits,budgetBits,cofactorBits]
    psize
  have c : Poly s (fun i => denBits (N i) (u i)) := by
    unfold denBits budgetBits
    psize
  have l : Poly s (fun i => outputBits (N i) (u i) (a i)) := by
    unfold outputBits ECDLP.Gauss.Quotient.inverseBits creditBits budgetBits cofactorBits
    psize
  exact ⟨((poly_matrixSize p p (poly_rationalSize b c)).add
    (poly_matrixSize p p (poly_signedSize b))).add (Bound.lit _ 1),
    poly_matrixSize p p (poly_signedSize l)⟩

end Outer
end ECDLP.RAM
