import Review.formal.GaussRAMList

/-!
# Direct formulas for triangular weights and the center after a suffix

These formulas avoid a second dynamic recursion inside the enumeration
handler. An assigned suffix contributes one rational matrix-vector
product to the right side of the remaining normal equations.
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

open DLog.GramShortest (first normSq vector consider bounds search)
open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.RationalGeometry (inverse)
open ECDLP.Gauss.Stack

namespace PrefixGram

variable {n m k d : ℕ}

def front (G : QMat n) (p : m ≤ n) : QMat m := G.submatrix (Fin.castLE p) (Fin.castLE p)

def diagonal {m n : ℕ} (G : QMat n) (p : m+1 ≤ n) :=
  ((inverse (front G p)) (Fin.last m) (Fin.last m))⁻¹

def weight {n : ℕ} (G : QMat n) (j : Fin n) :=
  diagonal (m:=n-(j.val+1)) G (by omega)

theorem weights (G : QMat n) : blockSq G = List.ofFn (weight G) := by
  induction n with
  | zero => rw [blockSq,List.ofFn_zero]
  | succ n ih =>
    rw [blockSq,List.ofFn_succ,ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [weight,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rfl

def leftIdx (h : d+k=n) (i : Fin d) : Fin n := ⟨i.val,by omega⟩
def rightIdx (h : d+k=n) (i : Fin k) : Fin n := ⟨d+i.val,by omega⟩

def rhs (G : QMat n) (v : QV n) (x : Fin k → ℤ) (h : d+k=n) : QV d :=
  fun i => v (leftIdx h i) +
    ∑ j, G (leftIdx h i) (rightIdx h j) * (x j : ℚ)

theorem rhs_drop (G : QMat (n+1)) (v : QV (n+1)) (x : Fin (k+1) → ℤ) (h : d+k=n) :
    rhs G v x (congrArg Nat.succ h) =
    rhs (minor G) (update G v (x (Fin.last k))) (fun j => x j.castSucc) h := by
  funext i
  have q : rightIdx (d:=d) (k:=k+1) (congrArg Nat.succ h) (Fin.last k) = Fin.last n :=
    Fin.ext h
  unfold rhs
  rw [Fin.sum_univ_castSucc,q]
  dsimp only [update,minor,Matrix.submatrix_apply]
  change v _ + ((∑ j : Fin k,
      G (leftIdx h i).castSucc (rightIdx h j).castSucc * (x j.castSucc : ℚ)) +
      G (leftIdx h i).castSucc (Fin.last n) * (x (Fin.last k) : ℚ)) = _
  change v (leftIdx h i).castSucc + _ = _
  abel

def centerAt (G : QMat n) (v : QV n) (x : Fin k → ℤ) (h : m+1+k=n) :=
  -((inverse (front (m:=m+1) G (by omega))) *ᵥ (rhs G v x h)) (Fin.last m)

theorem direct (G : QMat n) (v : QV n) (x : Fin k → ℤ) (h : m+1+k=n) :
    blockCenter G v (fun _ => 0) (List.ofFn x) = centerAt G v x h := by
  induction k generalizing n with
  | zero =>
    change m+1=n at h
    subst n
    rw [List.ofFn_zero,blockCenter,List.reverse_nil]
    have t : rhs G v x (d:=m+1) rfl = v := by
      funext i
      simp only [rhs,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      rfl
    rw [centerAt,t]
    rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have p : m+1+k=n := Nat.succ.inj h
      rw [List.ofFn_succ',List.concat_eq_append,blockCenter,List.reverse_append]
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.reverse_reverse]
      rw [ih _ _ _ p,centerAt,centerAt,rhs_drop _ _ _ p]
      rfl

end PrefixGram
end ECDLP.RAM
