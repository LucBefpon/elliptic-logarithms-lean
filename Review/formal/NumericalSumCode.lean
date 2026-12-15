import Review.formal.NumericalExpCode

/-!
# Local scalar sums and products
These folds are used for polynomial length tables and short boundary
windows only. Long Cartesian streams use NumericalStreamCost instead.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar

open Finset
variable {N d : ℕ}

def sumList (f : α → Prog ℚ) : List α → Prog ℚ
  | [] => pure 0
  | x::xs => do
    let q ← f x
    let r ← sumList f xs
    read .add q r

def foldTime (N t : ℕ) := N*(t+1)
def foldWord (N b a : ℕ) := b+(a+1)*N+a

theorem list_ok [DecidableEq α] {f : α → Prog ℚ} {g : α → ℚ} {L : List α}
    (l : L.length ≤ N) (u : L.Nodup)
    (h : ∀ i ∈ L, Check (f i) (g i) t b ∧ Short (g i) a) :
    Check (sumList f L) (∑ i ∈ L.toFinset, g i) (L.length*(t+1)) (foldWord N b a) := by
  induction L with
  | nil => simp only [sumList,List.toFinset_nil,sum_empty];exact Check.pure rfl
  | cons i L ih =>
    obtain ⟨e,z⟩ := List.nodup_cons.mp u
    have hu := h i (by simp)
    have p (j : α) (m : j ∈ L) := h j (by simp [m])
    have len : L.length ≤ N := (Nat.le_succ _).trans l
    have g₁ := Short.sum L.toFinset g ((List.toFinset_card_le L).trans len)
      (fun j r => (p j (List.mem_toFinset.mp r)).2)
    rw [sumList,List.toFinset_cons,sum_insert (by simpa using e),List.length_cons,Nat.succ_mul]
    unfold foldWord
    refine Check.seq (hu.1.up le_rfl (by omega)) (s:=L.length*(t+1)+1) ?_ (by omega)
    refine Check.seq (ih len z p) (s:=1) ?_ le_rfl
    exact command .add (hu.2.up (by omega)) (g₁.up (by omega))

def sumRun [LinearOrder α] (S : Finset α) (f : α → Prog ℚ) :=
  sumList f (S.sort (· ≤ ·))

theorem sum_ok [LinearOrder α] {f : α → Prog ℚ} {g : α → ℚ} {S : Finset α}
    (l : S.card ≤ N) (h : ∀ i ∈ S, Check (f i) (g i) t b ∧ Short (g i) a) :
    Check (sumRun S f) (∑ i ∈ S, g i) (foldTime N t) (foldWord N b a) := by
  have e := list_ok (f:=f) (g:=g) (L:=S.sort (· ≤ ·)) (N:=N)
    (by simpa using l) (S.sort_nodup _) (fun i r => h i ((mem_sort _).mp r))
  rw [sort_toFinset,length_sort] at e
  exact e.up (Nat.mul_le_mul_right _ l) le_rfl

def productRun : (d : ℕ) → (Fin d → Prog ℚ) → Prog ℚ
  | 0,_ => pure 1
  | d+1,f => do
    let x ← f 0
    let y ← productRun d (Fin.tail f)
    read .mul x y

theorem product_ok {f : Fin d → Prog ℚ} {g : Fin d → ℚ}
    (h : ∀ i, Check (f i) (g i) t b ∧ Short (g i) a) :
    Check (productRun d f) (∏ i, g i) (foldTime d t) (foldWord d b a) := by
  induction d with
  | zero => rw [productRun,Fintype.prod_empty];exact Check.pure rfl
  | succ d ih =>
    have g₁ := Short.prod Finset.univ (fun i : Fin d => g i.succ)
      (show (univ : Finset (Fin d)).card ≤ d by simp) (fun i _ => (h i.succ).2)
    have e := ih (f:=Fin.tail f) (g:=fun i => g i.succ) (fun j => h j.succ)
    rw [productRun,Fin.prod_univ_succ,foldTime,Nat.succ_mul,foldWord,Nat.mul_succ (a+1) d]
    refine Check.seq ((h 0).1.up le_rfl (by omega)) (s:=d*(t+1)+1) ?_ (by omega)
    refine Check.seq (e.up le_rfl (by unfold foldWord;omega)) (s:=1) ?_ le_rfl
    exact command .mul ((h 0).2.up (by omega)) (g₁.up (by rw [Nat.add_mul,one_mul];omega))

end Scalar
end ECDLP.Numerics.Cost
