import Review.formal.GaussKernelBook

/-!
# Binary implementation of a projected Kannan step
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

variable {G : QMat (n+1)} {s : Step (n+1)} {red : QMat n → Output n}


def paidTail (N k : ℕ) (red : QMat n → Output n) (G : QMat (n+1)) (s : Step (n+1)) :
    Output (n+1) :=
  let g := turn k G s.matrix
  let x := tab (schurEntry k (read g.1))
  let y := red (read x)
  let t := zProduct N k s.matrix (onTail y.answer.matrix)
  let m := readTable t.out
  let h := turn k G m
  let r := sweepPay N k (3/4) (n+1) (read h.1)
  let u := zProduct N k m (readTable r.out.cols)
  let z := save (readTable u.out) (s.finished && y.answer.finished)
  let bill := g.2+columns x+t.columns+h.2+r.columns+u.columns+bookkeeping N k
  ⟨z,y.bill.seq (.localWork bill)⟩

set_option maxHeartbeats 1200000 in
theorem paid_tail (r : Held G N B s) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (p : Budget N (capBits N a) (maxDenBits N a e) k P) (u : Handles red N B D P) :
    Refined (paidTail N k red G s) (tailStep (reduce n) G s) N P
      (cost n (project (change G s.matrix))) 1 (n+1) := by
  have g := h.window v w
  have c := r.changed h
  have b := c.window v w
  have child := c.projected
  have j := child.window v w
  have f := (child.turn (SVP.basis_unit child.valid) child.output).window v w
  obtain ⟨m,l⟩ := g.lifted b r.unit j f
  have inb := control_matrix g b
  have mid := pad m (product_control _ _ _)
  obtain ⟨q₁,t₁⟩ := turn_spec g.range inb p.turn
  obtain ⟨q₂,t₂⟩ := schur_table b.range p.projection
  have y := u _ child
  obtain ⟨q₃,t₃⟩ := z_product_spec inb (control_tail j f) h.rank p.product
  obtain ⟨q₄,t₄⟩ := turn_spec g.range mid p.turn
  obtain ⟨q₅,t₅⟩ := size_pay l p.sweep
  obtain ⟨q₆,t₆⟩ := z_product_spec mid (control_size l) h.rank p.product
  have lim : _ ≤ tailCap N k :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃) t₄) t₅) t₆) _
  have gr := y.grade.seq (Grade.localWork (lim.trans p.tail) N n)
  simp only [Nat.add_zero,Nat.zero_add,lifted,SVP.basis,tabulate_eq] at gr q₃ q₄ q₅ q₆
  simp only [paidTail,q₁,q₂,y.eq,q₃,q₄,q₅,q₆,tailStep,tabulate_eq]
  exact ⟨rfl,gr⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
