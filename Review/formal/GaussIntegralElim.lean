import Review.formal.GaussFrameCharge

/-!
# Binary integer determinant and signed-minor tables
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


def zDet (k : ℕ) (M : ZMat n) : Charge ℤ :=
  let t := determinant k n (liftQ M)
  ⟨t.out.num,t.columns⟩

theorem z_det (h : ZLimit T (2^a)) (r : n ≤ N) (v : elimWidth N a 0 ≤ k) :
    (zDet k T).out = integerDet T ∧ (zDet k T).columns ≤ determinantCap N k := by
  obtain ⟨x,c⟩ := fast_det (h.as_range r) v
  have d : (liftQ T).det = (T.det:ℚ) := ((Int.castRingHom ℚ).map_det T).symm
  rw [DLog.FastMatrix.det_eq,d] at x
  exact ⟨by rw [zDet,integerDet_eq]; simp only [x,Rat.num_intCast],c⟩

def zAdj (k : ℕ) : (n : ℕ) → ZMat n → Charge (Block n n)
  | 0,_ => ⟨Block.save 0,0⟩
  | _n+1,M =>
    let y := tab (adjItem k (liftQ M))
    ⟨recover y,columns y⟩

theorem z_adj (h : ZLimit T (2^a)) (r : n ≤ N) (v : elimWidth N a 0 ≤ k) :
    Block.get (zAdj k n T).out = T.adjugate ∧ (zAdj k n T).columns ≤ N*(N*adjCap N k) := by
  cases n with
  | zero => exact ⟨Matrix.ext fun i _ => i.elim0,Nat.zero_le _⟩
  | succ n =>
    have y := adj_item (h.as_range r) v
    refine ⟨recover_spec ?_,tab_price _ r r (fun i j => (y i j).2)⟩
    have d : liftQ T.adjugate = (liftQ T).adjugate := (Int.castRingHom ℚ).map_adjugate T
    rw [d]
    exact Matrix.ext fun i j => (tab_value _ i j).trans (y i j).1

theorem adj_limit (h : ZLimit T (2^a)) (r : n ≤ N) :
    ZLimit T.adjugate (2^(cofactorBits N a)) := by
  have v : Fits (2^a) a := le_rfl
  apply (v.cofactor N).matrix
  apply QLimit.toZ
  rw [show liftQ T.adjugate = (liftQ T).adjugate from (Int.castRingHom ℚ).map_adjugate T]
  exact h.toQ.adjugate r

theorem determinant_height (h : F.Bounded (2^a)) : Fits (F.q.det).natAbs (detBits d a) := by
  have g := h.height
  rw [Fintype.card_fin] at g
  exact fits_abs (((show Fits (2^a) a from le_rfl).det d).int g.1)

theorem ratio_height (h : F.Bounded (2^a)) (i j : Fin d) :
    Fits (F.num i j).natAbs (shearBits d a) := by
  have g := h.height
  rw [Fintype.card_fin] at g
  have v := g.2 i j
  rw [Fintype.card_fin,←Nat.cast_mul] at v
  exact fits_abs (((show Fits (2^a) a from le_rfl).shear d).int v)

end ECDLP.Gauss.Quotient.Recursion.Binary
