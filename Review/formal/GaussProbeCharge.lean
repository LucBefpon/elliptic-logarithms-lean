import Review.formal.GaussNearestCharge

/-!
# Depth-first search with a priced determinant at each visited node

The only two tests used in the selector are nonzero and strict
nonzero with doubled magnitude at most the input threshold. Initial
probes can be numerous. The active stack has depth at most d+1.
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

open ECDLP.Gauss.Quotient.Table (Block)
variable {t : State n}

variable {F : Frame (Fin d)} {l r : List (Move (Fin d))} {S : ℕ} {u₀ : ℕ}

open DLog.FastMatrix (integerDet integerDet_eq)


structure ProbeResult (d : ℕ) where
  path : Option (List (Fin d))
  bill : Ledger

def siblings (f : Fin d → ProbeResult d) : List (Fin d) → ProbeResult d
  | [] => ⟨none,.zero⟩
  | i::l =>
    let x := f i
    match x.path with
    | some r => ⟨some (i::r),x.bill⟩
    | none =>
      let y := siblings f l
      ⟨y.path,x.bill.seq y.bill⟩

def probePhase (d k : ℕ) := determinantCap d k+bookkeeping d k

structure Found (x : ProbeResult d) (y : Frame.Answer d) (k t : ℕ) : Prop where
  path : x.path = y.path
  spent : x.bill.spent ≤ y.probes*probePhase d k
  live : x.bill.live ≤ t*probePhase d k

theorem sibling_spec {f : Fin d → ProbeResult d} {g : Fin d → Frame.Answer d}
    (h : ∀ i, Found (f i) (g i) k e) (l : List (Fin d)) :
    Found (siblings f l) (Frame.children g l) k e := by
  induction l with
  | nil => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons i l ih =>
    rw [siblings,Frame.children]
    simp only [(h i).path]
    cases (g i).path with
    | some p => exact ⟨rfl,(h i).spent,(h i).live⟩
    | none =>
      refine ⟨ih.path,?_,max_le (h i).live ih.live⟩
      exact (Nat.add_le_add (h i).spent ih.spent).trans_eq (Nat.add_mul _ _ _).symm

def paidProbe (k : ℕ) (test : ℤ → Bool) : ℕ → Frame (Fin d) → ProbeResult d
  | 0,F =>
    let x := zDet k F.q
    ⟨if test x.out then some [] else none,.localWork (x.columns+bookkeeping d k)⟩
  | t+1,F =>
    let x := zDet k F.q
    let c := x.columns+bookkeeping d k
    if test x.out then ⟨some [],.localWork c⟩ else
      let y := siblings (fun i => paidProbe k test t (F.rotate i).cache) (List.finRange d)
      ⟨y.path,y.bill.push c⟩

theorem phase_succ (p n : ℕ) : p+n*p ≤ (n+1)*p := by rw [Nat.succ_mul,Nat.add_comm]

theorem probe_spec (h : F.Bounded (2^a)) (p : elimWidth d a 0 ≤ k) (test : ℤ → Bool) (t : ℕ) :
    Found (paidProbe k test t F) (Frame.probe (fun G => test (integerDet G.q)) t F) k (t+1) := by
  induction t generalizing F with
  | zero =>
    obtain ⟨x,c⟩ := z_det (T:=F.q) (a:=a) (fun i j => (h i j).2) le_rfl p
    rw [paidProbe,Frame.probe]
    simp only [x]
    have g : (zDet k F.q).columns+bookkeeping d k ≤ 1 * probePhase d k := by
      rw [one_mul]
      exact Nat.add_le_add_right c (bookkeeping d k)
    exact ⟨rfl,g,g⟩
  | succ t ih =>
    obtain ⟨x,c⟩ := z_det (T:=F.q) (a:=a) (fun i j => (h i j).2) le_rfl p
    have g : _ ≤ probePhase d k := Nat.add_le_add_right c (bookkeeping d k)
    rw [paidProbe,Frame.probe]
    simp only [x,Frame.cache_eq]
    split
    · refine ⟨rfl,g.trans ?_,g.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
      exact Nat.le_mul_of_pos_left _ Nat.one_pos
    · have l := sibling_spec (fun i => ih (h.rotate i)) (List.finRange d)
      refine ⟨l.path,(Nat.add_le_add g l.spent).trans ?_,(Nat.add_le_add g l.live).trans ?_⟩
      · exact phase_succ _ _
      · exact phase_succ _ _

end ECDLP.Gauss.Quotient.Recursion.Binary
