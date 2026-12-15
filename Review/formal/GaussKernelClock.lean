import Review.formal.GaussKernelTrace

/-!
# Public clocks for both nested depth-first machines

The reduction program uses at most cost(n,G)·jobs(N) transitions and
at most n suspended records. Every entry into its separate enumeration
program has a uniform rank-dependent public clock. The two bounds may
be multiplied in a uniform RAM realization.
-/

namespace ECDLP.Gauss.Quotient.Recursion.KernelStack
open ECDLP.Gauss.Stack
open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.GramMatrix (change)
open DLog.GramShortest (first search)
open DLog.Kannan (Step save reduce project onTail tailStep improve save_matrix)
open DLog.RationalLLL (lll gauss sizeReduce)
open DLog.ReductionSpec (shorten loopWork lastWork cost)
open scoped Matrix
variable {n N a e k B D f u : ℕ}

variable {G : QMat (n+3)} {x : Step (n+3)} {y : Reply}


theorem fee (hf : f ≤ rounds N) (i j b : ℕ) :
    i*jobs N+(3*f+1)+(j*jobs N+3)+1 ≤ (1+i+j+b)*jobs N := by
  have p : 3*f+5 ≤ jobs N := by unfold jobs; omega
  rw [Nat.add_mul (1+i+j) b,Nat.add_mul (1+i) j,Nat.add_mul 1 i,one_mul]
  omega

set_option maxHeartbeats 1050000 in
theorem ready_all (v : Fits B a) (w : Fits D e) (N n : ℕ) :
    ready N B D (replyBits N a e) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G h
    have g := reply_good h v w
    have t : (guard N B D (replyBits N a e)).active (.begin n G) := h
    have one : 1 ≤ jobs N := by unfold jobs; omega
    match n with
    | 0 =>
      have step : program.enter (.begin 0 G) = .done (answer G) := by
        rw [answer,reduce]; rfl
      rw [cost,one_mul]
      exact (Within.done t step g).up one (Nat.zero_le _)
    | 1 =>
      have step : program.enter (.begin 1 G) = .done (answer G) := by
        rw [answer,reduce]; rfl
      rw [cost,one_mul]
      exact (Within.done t step g).up one (Nat.zero_le _)
    | 2 =>
      have step : program.enter (.begin 2 G) = .done (answer G) := by
        rw [answer,reduce]; rfl
      rw [cost,one_mul]
      exact (Within.done t step g).up one (Nat.zero_le _)
    | n+3 =>
      let f := 4*(n+3)+4
      let x := save (lll G) true
      let y := improve (reduce (n+2)) G f x
      have s := ih (n+2) (by omega)
      have l : f ≤ rounds N := Nat.add_le_add_right (Nat.mul_le_mul_left _ h.rank) _
      have r : Held G N B y :=
        (h.initial.meter_loop h v w (metered_spec v w (n+2)) f).2
      have z : DLog.QuasiNodes.nodes (change G y.matrix) ≤ quota N := by
        have u : cost (n+3) G ≤ quota N := SVP.count_le h.valid h.rank
        rw [cost] at u
        exact (Nat.le_add_left _ _).trans u
      rw [answer,reduce] at g
      have last := last_call s h r z g
      have loop := loop_run s h h.initial l last
      have step : program.enter (.begin (n+3) G) = .jump (.loop n G f x) := rfl
      rw [answer,reduce,cost]
      exact (Within.jump t step loop).up (fee l _ _ _) le_rfl

def clock (N : ℕ) := quota N * jobs N

theorem within {G : QMat n} (h : Call G N B D) (v : Fits B a) (w : Fits D e) :
    Within program (guard N B D (replyBits N a e)) (.begin n G) (answer G) (clock N) N :=
  (ready_all v w N n G h).up (Nat.mul_le_mul_right _ (SVP.count_le h.valid h.rank)) h.rank

theorem execute {G : QMat n} (h : Call G N B D) (v : Fits B a) (w : Fits D e) :
    program.execute (clock N) (.begin n G) = finish ⟨n,reduce n G⟩ ∧
    ∀ i, Live (guard N B D (replyBits N a e)) N (program.execute i (.begin n G)) :=
  ⟨(within h v w).terminal le_rfl,(within h v w).live⟩

end ECDLP.Gauss.Quotient.Recursion.KernelStack
