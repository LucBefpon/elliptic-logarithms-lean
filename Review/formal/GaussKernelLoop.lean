import Review.formal.GaussKernelTail

/-!
# Priced quasi-HKZ loop

The comparison uses exact binary products. A failure invokes the
priced planar Gauss routine and prices the lifted matrix update.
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

variable {G : QMat (n+3)} {s : Step (n+3)} {red : QMat (n+2) → Output (n+2)}


def checkPair (N k : ℕ) (G : QMat (n+3)) (s : Step (n+3)) : Charge (Option (Step (n+3))) :=
  let g := turn k G s.matrix
  let H := read g.1
  let t := unacceptable k H
  let w := g.2+t.columns+bookkeeping N k
  if t.out then
    let a := paidRun N k 1 (topPair H)
    let x := zProduct N k s.matrix (onPrefix (n+3) (readTable a.out))
    ⟨some (save (readTable x.out) s.finished),w+(a.columns+x.columns)⟩
  else ⟨none,w⟩

set_option maxHeartbeats 750000 in
theorem check_pair (r : Held G N B s) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) :
    let H := change G s.matrix
    (checkPair N k G s).out = (if 3*H 0 0 ≤ 4*H 1 1 then none else some (shorten G s)) ∧
    (checkPair N k G s).columns ≤ P := by
  have g := h.window v w
  have b := (r.changed h).window v w
  have m := control_matrix g b
  have j := (b.leading (show 2 ≤ n+3 by omega)).widen
  obtain ⟨q₁,t₁⟩ := turn_spec g.range m p.turn
  obtain ⟨q₂,t₂⟩ := unacceptable_spec b p.compare
  obtain ⟨q₃,t₃⟩ := run_spec j delta_gauss p.reduction
  obtain ⟨q₄,t₄⟩ := z_product_spec m (prefix_limit (control_run j 1) (by omega : 2 ≤ n+3))
    h.rank p.product
  have lim : _ ≤ testCap₀ N k := Nat.add_le_add_right (Nat.add_le_add t₁ t₂) _
  simp only [checkPair,q₁,q₂,decide_eq_true_eq,topPair,q₃,q₄]
  by_cases ok : 3*change G s.matrix 0 0 ≤ 4*change G s.matrix 1 1
  · rw [ite_eq_right (not_lt.mpr ok),ite_eq_left ok]
    exact ⟨rfl,lim.trans ((Nat.le_add_right _ _).trans p.improve)⟩
  · rw [ite_eq_left (lt_of_not_ge ok),ite_eq_right ok]
    exact ⟨rfl,(Nat.add_le_add lim (Nat.add_le_add t₃ t₄)).trans p.improve⟩

def paidLoop (N k : ℕ) (red : QMat (n+2) → Output (n+2)) (G : QMat (n+3)) :
    ℕ → Step (n+3) → Output (n+3)
  | 0,s => ⟨{s with finished := false},.zero⟩
  | f+1,s =>
    let y := paidTail N k red G s
    let t := checkPair N k G y.answer
    let bill := y.bill.seq (.localWork t.columns)
    match t.out with
    | none => ⟨y.answer,bill⟩
    | some z =>
      let r := paidLoop N k red G f z
      ⟨r.answer,bill.seq r.bill⟩

set_option maxHeartbeats 1200000 in
theorem paid_loop (r : Running G N B s) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) (u : Handles red N B D P) (f : ℕ) :
    Refined (paidLoop N k red G f s) (improve (reduce (n+2)) G f s) N P
      (loopWork (reduce (n+2)) (cost (n+2)) G f s) (2*f) (n+3) ∧
    Held G N B (improve (reduce (n+2)) G f s) := by
  induction f generalizing s with
  | zero =>
    rw [paidLoop,improve,loopWork,Nat.mul_zero]
    exact ⟨⟨rfl,Grade.zero _ _ _⟩,r.unit,r.gram⟩
  | succ f ih =>
    have y := paid_tail r.held h v w p u
    let z := tailStep (reduce (n+2)) G s
    have g : Running G N B z := (r.tail h).1
    obtain ⟨x,c⟩ := check_pair g.held h v w p
    have t := y.grade.seq (Grade.localWork c N (n+2))
    simp only [Nat.add_zero] at t
    rw [paidLoop,improve,loopWork]
    simp only [y.eq]
    rw [x]
    by_cases ok : 3*change G z.matrix 0 0 ≤ 4*change G z.matrix 1 1
    · rw [ite_eq_left ok,ite_eq_left ok,ite_eq_left ok]
      exact ⟨⟨rfl,t.raise (by omega)⟩,g.held⟩
    · rw [ite_eq_right ok,ite_eq_right ok,ite_eq_right ok]
      obtain ⟨q,m⟩ := ih (r.shorten h)
      exact ⟨⟨q.eq,(t.seq q.grade).raise (by omega)⟩,m⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
