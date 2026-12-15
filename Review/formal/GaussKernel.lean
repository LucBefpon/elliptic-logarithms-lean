import Review.formal.GaussKernelFinish

/-!
# Binary arithmetic for the full recursive HKZ algorithm

On every valid bounded call the binary implementation returns exactly
the Kannan step of the imported reduction, including the finished bit.
No valid-input oracle is used by the algorithm. Its total column work
is bounded by the actual reduction and enumeration count times a
polynomial price. Active arithmetic storage is independent of that count.
-/


namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}

open DLog.GramMatrix (change onPrefix)
open DLog.Kannan (Step reduce save onTail project tailStep improve finish save_matrix)
open DLog.ReductionSpec (cost loopWork lastWork shorten)
open DLog.RationalLLL (lll gauss)
open DLog.GramShortest (first search vector)

variable {A B D E R P L c j l : ℕ}


def kernel (N k : ℕ) : (n : ℕ) → QMat n → Output n
  | 0,_ => ⟨save 1 true,Ledger.zero.push (bookkeeping N k)⟩
  | 1,_ => ⟨save 1 true,Ledger.zero.push (bookkeeping N k)⟩
  | 2,G =>
    let x := paidRun N k 1 G
    ⟨save (readTable x.out) true,(Ledger.localWork x.columns).push (bookkeeping N k)⟩
  | n+3,G =>
    let red := kernel N k (n+2)
    let x := paidRun N k (3/4) G
    let s := save (readTable x.out) true
    let y := paidLoop N k red G (4*(n+3)+4) s
    let z := paidFinish N k red G y.answer
    ⟨z.answer,((Ledger.localWork x.columns).seq (y.bill.seq z.bill)).push (bookkeeping N k)⟩

set_option maxHeartbeats 1200000 in
theorem kernel_handles (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) (n : ℕ) :
    Handles (kernel N k n) N B D P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G h
    have g := (h.window v w).widen
    match n with
    | 0 =>
      rw [kernel,reduce,cost]
      exact ⟨rfl,(Grade.zero N P 0).push p.storage (by unfold maxJobs; omega)⟩
    | 1 =>
      rw [kernel,reduce,cost]
      exact ⟨rfl,(Grade.zero N P 1).push p.storage (by unfold maxJobs; omega)⟩
    | 2 =>
      obtain ⟨x,c⟩ := run_spec g delta_gauss p.reduction
      rw [kernel,reduce,cost]
      simp only [x]
      exact ⟨rfl,(Grade.localWork (c.trans p.run) N 1).push p.storage (by unfold maxJobs; omega)⟩
    | n+3 =>
      have u := ih (n+2) (by omega)
      obtain ⟨x,c⟩ := run_spec g delta_lll p.reduction
      obtain ⟨y,r⟩ := paid_loop h.initial h v w p u (4*(n+3)+4)
      have z := paid_finish r h v w p u
      have t := ((Grade.localWork (c.trans p.run) N (n+2)).seq
        (y.grade.seq z.grade)).push p.storage (by unfold maxJobs; have := h.rank; omega)
      simp only [Nat.zero_add,cost_order] at t
      rw [kernel,reduce,cost]
      simp only [x,←show lll G = readTable (DLog.RationalLLL.run (3/4) G) from rfl,y.eq]
      exact ⟨z.eq,t⟩

theorem kernel_on_outer {S : State N} {t : State n} (r : Reached S n t)
    (hs : Regular S) (hd : 0 < D) (hi : Clears D S.G) (hg : QLimit S.G A)
    (hD : Fits D e) (hA : Fits A a)
    (p : Budget N (capBits N (stateBits N e a)) (maxDenBits N (stateBits N e a) (denBits N e)) k P) :
    Refined (kernel N k n t.G) (reduce n t.G) N P (cost n t.G) 0 (n+1) := by
  obtain ⟨dim,ht,_⟩ := r.invariant hs hd hi
  obtain ⟨E,q,b,c,_⟩ := r.common hs hd hi
  have call := Call.start dim q ht.valid (r.limit hs hd hi hg).1 c
  exact kernel_handles (hD.state hA _) ((hD.den _).down b) p n _ call

theorem kernel_bound (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) :
    let x := kernel N k n G
    x.answer = reduce n G ∧ x.bill.spent ≤ cost n G * maxJobs N * P ∧
    x.bill.live ≤ (n+1)*P := by
  have q := kernel_handles v w p n _ h
  exact ⟨q.eq,q.grade.time,q.grade.space⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
