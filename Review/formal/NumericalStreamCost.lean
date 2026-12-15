import Review.formal.NumericalLedger

/-!
# Charged streaming and all partial sums
Only the current path through the product set is retained. For each
local accumulator use a ghost sum of absolute values, which controls
every intermediate in every enumeration order.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}

variable {α : Type} {s : ℕ} {S : Finset α} {r : α → Run ℤ}

def mass (S : Finset α) (r : α → Run ℤ) := ∑ i ∈ S, (r i).result.natAbs

theorem partial_mass {A : Finset α} (h : A ⊆ S) (r : α → Run ℤ) :
    (∑ i ∈ A, (r i).result).natAbs ≤ mass S r :=
  (Int.natAbs_sum_le _ _).trans (sum_le_sum_of_subset h)

def collect (S : Finset α) (r : α → Run ℤ) : Run ℤ :=
  ⟨∑ i ∈ S, (r i).result,4+∑ i ∈ S, ((r i).ticks+4),
    6+S.sup (fun i => (r i).live),
    max (Parameters.bits (mass S r)) (S.sup fun i => (r i).word)⟩

structure Scored (R : Run ℤ) (x : ℤ) (t s b a : ℕ) : Prop where
  same : R.result = x
  ticks : R.ticks+4 ≤ t
  live : R.live ≤ s
  word : R.word ≤ max b (a+1)
  size : Fits R.result.natAbs a

theorem collect_scored {f : α → ℤ} (h : S.card ≤ m)
    (p : ∀ i ∈ S, Scored (r i) (f i) t s b a) (t₀ : 8 ≤ t) :
    Scored (collect S r) (∑ i ∈ S, f i) ((m+1)*t) (6+s) b (a+m) := by
  have q : Fits (mass S r) (a+m) := by
    rw [Nat.add_comm]
    exact nat_sum S _ h fun i e => (p i e).size
  refine ⟨sum_congr rfl (fun i e => (p i e).same),?_,
    Nat.add_le_add_left (Finset.sup_le fun i e => (p i e).live) _,
    max_le (le_max_of_le_right (bits_le q))
      (Finset.sup_le fun i e => (p i e).word.trans (by omega)),
    q.down (partial_mass (S:=S) (Finset.Subset.refl S) r)⟩
  change 4+(∑ i ∈ S, ((r i).ticks+4))+4 ≤ (m+1)*t
  have u := sum_le_card_nsmul S (fun i => (r i).ticks+4) t (fun i e => (p i e).ticks)
  rw [smul_eq_mul] at u
  have v := u.trans (Nat.mul_le_mul_right _ h)
  rw [Nat.succ_mul]
  omega

def visit : (d : ℕ) → (Fin d → Finset α) → ((Fin d → α) → Run ℤ) → Run ℤ
  | 0, _, r => r Fin.elim0
  | d+1, w, r => collect (w 0) (fun i => visit d (Fin.tail w) (fun y => r (Fin.cons i y)))

def elapsed (d m t : ℕ) := (m+1)^d*(t+8)

theorem visit_scored {w : Fin d → Finset α} {f : (Fin d → α) → ℤ} {r : (Fin d → α) → Run ℤ}
    (h : ∀ i, (w i).card ≤ m)
    (p : ∀ y ∈ Fintype.piFinset w, Paid (r y) (f y) t s b ∧ Fits (f y).natAbs a) :
    Scored (visit d w r) (Stream.sum d w f) (elapsed d m t) (6*d+s) b (a+d*m) := by
  induction d with
  | zero =>
    obtain ⟨c,e⟩ := p Fin.elim0 (Fintype.mem_piFinset.mpr fun i => i.elim0)
    simp only [visit,Stream.sum,elapsed,pow_zero,one_mul,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,
      Nat.add_zero]
    exact ⟨c.result,(Nat.add_le_add c.ticks (by decide : 4 ≤ 8)),c.live,c.word.trans
      (le_max_left ..),by rw [c.result];exact e⟩
  | succ d ih =>
    have aux (i : α) (e : i ∈ w 0) (y : Fin d → α) (l : y ∈ Fintype.piFinset (Fin.tail w)) :
        Fin.cons i y ∈ Fintype.piFinset w := by
      apply Fintype.mem_piFinset.mpr
      intro j
      cases j using Fin.cases with
      | zero => simpa using e
      | succ j => simpa [Fin.tail] using Fintype.mem_piFinset.mp l j
    have g : 8 ≤ elapsed d m t := (Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
    rw [visit,Stream.sum,show elapsed (d+1) m t = (m+1)*elapsed d m t by
          rw [elapsed,elapsed,pow_succ',Nat.mul_assoc],
      Nat.mul_succ,Nat.succ_mul d m,←Nat.add_assoc,show 6*d+6+s = 6+(6*d+s) by omega]
    apply collect_scored (h 0) _ g
    intro i e
    exact ih (fun j => h j.succ) (fun y l => p _ (aux i e y l))

end ECDLP.Numerics.Cost
