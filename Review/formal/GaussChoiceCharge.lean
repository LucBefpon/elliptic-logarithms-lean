import Review.formal.GaussEvalCharge

/-!
# One stage of the scalar Fourier selector

Every tentative swap in the depth-two search uses a determinant
computed from the centered frame. We retain the symmetry fallback
of the reference selector, even though it is unreachable under the
geometric hypotheses.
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


def choiceWidth (d a b : ℕ) :=
  max (correctionWidth d a) (max (dotWidth d b 0 a 0) (detBits d a+2))

structure ChoiceRoom (d a b k : ℕ) : Prop where
  correction : correctionWidth d a ≤ k
  product : dotWidth d b 0 a 0 ≤ k
  compare : detBits d a+2 ≤ k

theorem choice_room (p : choiceWidth d a b ≤ k) : ChoiceRoom d a b k := by
  simp only [choiceWidth,max_le_iff] at p
  exact ⟨p.1,p.2.1,p.2.2⟩

theorem ChoiceRoom.elim (p : ChoiceRoom d a b k) : elimWidth d a 0 ≤ k :=
  (le_max_left _ _).trans p.correction

def asShear (K : ZMat d) : Move (Fin d) :=
  if h : Kᵀ = K then .shear K h else .shear 0 (by simp)

def halfTest (x y : ℤ) := decide (y ≠ 0 ∧ 2*|y| ≤ |x|)

def branchCap (d k : ℕ) := correctionCap d k+moveCap d k+determinantCap d k+
  (d+1)^2*probePhase d k+bookkeeping d k

structure Branch (d : ℕ) where
  shear : Move (Fin d)
  frame : Frame (Fin d)
  path : Option (List (Fin d))

def branch (k : ℕ) (F : Frame (Fin d)) : Charge (Branch d) :=
  let m := correction k F
  let q := asShear (Block.get m.out)
  let c := paidMove k F q
  let t := zDet k c.out.q
  let x := paidProbe k (halfTest t.out) 2 c.out
  ⟨⟨q,c.out,x.path⟩,m.columns+c.columns+t.columns+x.bill.spent+bookkeeping d k⟩

theorem branch_spec (h : F.Bounded (2^a)) (g : Move.Small (2^b) F.shearMove)
    (v : (F.move F.shearMove).Bounded (2^a)) (p : ChoiceRoom d a b k) :
    let C := F.move F.shearMove
    (branch k F).out = ⟨F.shearMove,C,C.pairRotations⟩ ∧
    (branch k F).columns ≤ branchCap d k := by
  let C := F.move F.shearMove
  obtain ⟨m,c⟩ := correction_exact h p.correction
  have z : asShear (Block.get (correction k F).out) = F.shearMove :=
    congrArg asShear m
  obtain ⟨w,t⟩ := move_spec h g p.product
  have r : ZLimit C.q (2^a) := fun i j => (v i j).2
  obtain ⟨x,y⟩ := z_det r le_rfl p.elim
  have s := probe_spec v p.elim (halfTest (integerDet C.q)) 2
  have e := s.spent.trans (Nat.mul_le_mul_right _ (Frame.probe_cost _ _ _))
  simp only [branch,z,w]
  rw [x,s.path]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c t) y) e) _⟩

def remainder (F : Frame (Fin d)) (t : ℕ) : List (Move (Fin d)) :=
  match F.pairRotations with
  | none => (List.finRange d).map Move.one
  | some r =>
    let w := r.map Move.one
    w ++ (Frame.descentChoice t (F.walk w)).word

theorem choice_next (F : Frame (Fin d)) (t : ℕ) :
    (Frame.descentChoice (t+1) F).word = F.shearMove::remainder (F.move F.shearMove) t := by
  rw [Frame.descentChoice]
  simp only [Frame.cache_eq,remainder,Frame.pairRotations]
  split <;> simp [*,Frame.eval_eq]

end ECDLP.Gauss.Quotient.Recursion.Binary
