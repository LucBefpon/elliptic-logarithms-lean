import Review.formal.GaussKernelLoop

/-!
# Final enumeration and optional restart

The winner is a stored integral column. When it differs from the
first axis, perform priced Bézout completion, lift, LLL and one more
recursive reduction. No second enumeration of a previously visited
state is charged or performed for the control test.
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


def insertion (N k : ℕ) (G : QMat n) (s : Step n) (z : Fin n → ℤ) : Charge (Step n) :=
  let x := extend N k z
  let y := zProduct N k s.matrix (readTable x.out)
  let m := readTable y.out
  let h := turn k G m
  let g := paidRun N k (3/4) (read h.1)
  let t := zProduct N k m (readTable g.out)
  ⟨save (readTable t.out) s.finished,x.columns+y.columns+h.2+g.columns+t.columns⟩

set_option maxHeartbeats 1200000 in
theorem insertion_spec (r : Held G N B s) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) :
    let t := insertion N k G s (search (change G s.matrix))
    let m := completed G s.matrix
    t.out = save (m*lll (change G m)) s.finished ∧
    t.columns ≤ insertionCap N (capBits N a) (maxDenBits N a e) k := by
  have g := h.window v w
  have b := (r.changed h).window v w
  have z : 0 < n+3 := by omega
  obtain ⟨m,l⟩ := g.completed b r.unit z
  have mid := pad m (product_control _ _ _)
  obtain ⟨q₁,t₁⟩ := extend_spec h.rank (b.shortest z) p.completion
  obtain ⟨q₂,t₂⟩ := z_product_spec (control_matrix g b) (control_extend b z) h.rank p.product
  obtain ⟨q₃,t₃⟩ := turn_spec g.range mid p.turn
  obtain ⟨q₄,t₄⟩ := run_spec l delta_lll p.reduction
  obtain ⟨q₅,t₅⟩ := z_product_spec mid (control_run l (3/4)) h.rank p.product
  have lim := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃) t₄) t₅
  simp only [completed,tabulate_eq] at q₃ q₄ q₅ lim
  simp only [insertion,q₁,q₂,q₃,q₄,q₅,completed,tabulate_eq]
  exact ⟨rfl,lim⟩

def paidFinish (N k : ℕ) (red : QMat (n+2) → Output (n+2)) (G : QMat (n+3)) (s : Step (n+3)) :
    Output (n+3) :=
  let g := turn k G s.matrix
  let t := paidSearch N k (read g.1)
  let z := vector (n+3) t.report.best
  let c := g.2+bookkeeping N k
  if z = first (n+3) then ⟨s,(Ledger.search t).seq (.localWork c)⟩ else
    let m := insertion N k G s z
    let y := paidTail N k red G m.out
    ⟨y.answer,((Ledger.search t).seq (.localWork (c+m.columns))).seq y.bill⟩

set_option maxHeartbeats 1400000 in
theorem paid_finish (r : Held G N B s) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) (u : Handles red N B D P) :
    Refined (paidFinish N k red G s) (finish (reduce (n+2)) G s) N P
      (DLog.QuasiNodes.nodes (change G s.matrix) + lastWork (cost (n+2)) G s) 3 (n+3) := by
  let H := change G s.matrix
  have g := h.window v w
  have b := (r.changed h).window v w
  obtain ⟨x,c⟩ := turn_spec g.range (control_matrix g b) p.turn
  have q := paid_search b p.enumeration
  have t := Grade.enumeration q p.toPrices (n+2)
  have lim : _ ≤ turnCap N k+bookkeeping N k := Nat.add_le_add_right c _
  rw [paidFinish,finish,lastWork]
  simp only [x,q.result]
  by_cases ok : search H = first (n+3)
  · rw [ite_eq_left ok,ite_eq_left ok,ite_eq_left ok]
    have f := lim.trans ((Nat.le_add_right _ _).trans p.finish)
    exact ⟨rfl,(t.seq (Grade.localWork f N (n+2))).raise (by decide)⟩
  · rw [ite_eq_right ok,ite_eq_right ok,ite_eq_right ok]
    let M := completed G s.matrix
    have um : IsUnit M := by
      rw [show M = tabulate (s.matrix * DLog.PrimitiveColumn.extend (search H)) from rfl,tabulate_eq]
      exact r.unit.mul (DLog.PrimitiveColumn.extend_unit _)
    obtain ⟨y,d⟩ := insertion_spec r h v w p
    have tail := paid_tail (Held.restart h um s.finished) h v w p u
    have f := (Nat.add_le_add lim d).trans p.finish
    have gr := (t.seq (Grade.localWork f N (n+2))).seq tail.grade
    simp only [Nat.add_zero,save_matrix] at gr
    simp only [y]
    exact ⟨tail.eq,gr⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
