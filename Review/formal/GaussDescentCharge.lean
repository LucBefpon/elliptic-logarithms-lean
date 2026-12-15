import Review.formal.GaussChoiceCharge
import Review.formal.GaussSelectionFuel

/-!
# Priced completion of the depth-two selector and full DFS

All descent rounds together form a polynomial-size subcomputation.
We can therefore use their entire work as a space bound. Only the
first search needs a separate depth-first storage argument.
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


def descentPhase (d k : ℕ) := branchCap d k+2*moveCap d k

def paidDescent (k : ℕ) : ℕ → Frame (Fin d) → Charge (List (Move (Fin d)))
  | 0,_ => ⟨[],0⟩
  | t+1,F =>
    let q := branch k F
    match q.out.path with
    | none => ⟨q.out.shear::(List.finRange d).map Move.one,q.columns⟩
    | some r =>
      let w := r.map Move.one
      let x := paidEval k q.out.frame w
      let y := paidDescent k t x.out
      ⟨q.out.shear::(w++y.out),y.columns+(q.columns+x.columns)⟩

theorem descent_spec {t : ℕ} (h : Path F (Frame.descentChoice t F).word a b)
    (p : ChoiceRoom d a b k) :
    (paidDescent k t F).out = (Frame.descentChoice t F).word ∧
    (paidDescent k t F).columns ≤ t*descentPhase d k := by
  induction t generalizing F with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ t ih =>
    rw [choice_next] at h ⊢
    obtain ⟨x,c⟩ := branch_spec h.start h.head h.tail.start p
    have u := h.tail
    rw [paidDescent,Nat.succ_mul t (descentPhase d k)]
    simp only [x,remainder] at u ⊢
    cases e : (F.move F.shearMove).pairRotations with
    | none => exact ⟨rfl,c.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))⟩
    | some r =>
      simp only [e] at u
      obtain ⟨v,g⟩ := eval_spec u.left p.product
      obtain ⟨y,z⟩ := ih u.right
      have a := (Frame.pairRotations_hit e).1
      rw [List.length_map] at g
      simp only [v,y,true_and]
      exact Nat.add_le_add z (Nat.add_le_add c (g.trans (Nat.mul_le_mul_right _ a)))

def initialTest (x : ℤ) := decide (x ≠ 0)

def selectWidth (d b : ℕ) :=
  max (choiceWidth d (Frame.selectedWordBits d b) (shearBits d b)) (budgetWidth d b)

def extraCap (d b k : ℕ) :=
  d*moveCap d k+(detBits d b+1)*descentPhase d k+computeCap d k+bookkeeping d k

def selectTime (d b k : ℕ) := (d+1)^d*probePhase d k+extraCap d b k
def selectSpace (d b k : ℕ) := (d+1)*probePhase d k+extraCap d b k

structure Chosen (d : ℕ) where
  word : List (Move (Fin d))
  bill : Ledger

def paidSelect (k : ℕ) (F : Frame (Fin d)) (B : ℕ) : Chosen d :=
  let q := paidProbe k initialTest d F
  let w := (q.path.getD []).map Move.one
  let g := paidEval k F w
  let f := computeFuel k d B
  let z := paidDescent k f.out g.out
  let c := g.columns+z.columns+f.columns+bookkeeping d k
  ⟨w++z.out,⟨q.bill.spent+c,q.bill.live+c⟩⟩

theorem select_eq (F : Frame (Fin d)) (B : ℕ) :
    let r := F.firstRotations.map Move.one
    F.select B = r++(Frame.descentChoice (Frame.fuel d B) (F.walk r)).word := by
  change _ ++ (Frame.descentChoice (Frame.fuel d B) (F.eval _)).word = _
  rw [Frame.eval_eq]
  rfl

set_option maxHeartbeats 1000000 in
theorem select_spec (h : F.Isotropic) (g : F.Primitive) (r : F.Bounded B)
    (w : Fits B b) (p : selectWidth d b ≤ k) :
    (paidSelect k F B).word = F.select B ∧
    (paidSelect k F B).bill.spent ≤ selectTime d b k ∧
    (paidSelect k F B).bill.live ≤ selectSpace d b k := by
  have t := Path.selected h g r w
  have q := choice_room ((le_max_left _ _).trans p)
  obtain ⟨f,j⟩ := compute_fuel w ((le_max_right _ _).trans p)
  have u := probe_spec t.start q.elim initialTest d
  have f₀ : (paidProbe k initialTest d F).path.getD [] = F.firstRotations :=
    congrArg (fun x => x.getD []) u.path
  have c := u.spent.trans (Nat.mul_le_mul_right _ (Frame.probe_cost _ _ _))
  rw [select_eq] at t
  obtain ⟨x,l⟩ := eval_spec t.left q.product
  obtain ⟨y,z⟩ := descent_spec t.right q
  rw [List.length_map] at l
  have d₀ := (Frame.firstRotations_spec h g).1
  have t₀ : Frame.fuel d B ≤ detBits d b+1 := Nat.succ_le_succ (w.det d).log2
  have m : _ ≤ extraCap d b k := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (l.trans (Nat.mul_le_mul_right _ d₀)) (z.trans (Nat.mul_le_mul_right _ t₀))) j) _
  simp only [paidSelect,f,f₀,x,y,select_eq,true_and]
  exact ⟨Nat.add_le_add c m,Nat.add_le_add u.live m⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
