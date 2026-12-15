import Review.formal.GaussOuterBuild

/-!
# Initial Gram matrix built with charged binary operations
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


open ECDLP.Gauss.Quotient.Ambient (Input start basis basis_clears order gramDen common
  common_pos denominatorBits ambientBits)

variable {w : QV d} {M : QMat d}

def basisWidth (d b : ℕ) :=
  let e := denominatorBits d b
  max (dotWidth (rank d) b b b b) (dotWidth (rank d) (b*2) e (b*2) e)

def startCap (d k : ℕ) := matrixCap (rank d) k + matrixCap (rank d) k + bookkeeping (rank d) k

def paidStart (k : ℕ) (w : QV d) (M : QMat d) : Charge (State (rank d)) :=
  let v := Vector.ofFn fun i => (w i)⁻¹
  let x := matrix k (diagonal w) M
  let t := fromBlocks (diagonal w) (read x) 0 (diagonal v.get)
  let b := tabulate (t.submatrix (order d) (order d))
  let g := matrix k bᵀ b
  ⟨⟨read g,Ambient.omega d⟩,columns x+columns g+bookkeeping (rank d) k⟩

theorem basis_range (h : Input w M (2^b)) (hw : ∀ i, w i ≠ 0) :
    Range (basis w M) (rank d) (b*2) (denominatorBits d b) := by
  have e : (common w M)^2 ≤ gramDen w M :=
    Nat.pow_le_pow_right (common_pos w M) (by decide)
  exact ⟨le_rfl,(h.bound hw).basis.mono ((show Fits (2^b) b from le_rfl).pow 2),
    _,pow_pos (common_pos w M) _,(h.den_fits hw).down e,basis_clears _ _⟩

theorem paid_start (h : Input w M (2^b)) (hw : ∀ i, w i ≠ 0) (p : basisWidth d b ≤ k) :
    (paidStart k w M).out = start w M ∧ (paidStart k w M).columns ≤ startCap d k := by
  have r : d ≤ rank d := by rw [rank_eq]; omega
  have a : Fields (diagonal w) b b := by
    intro i j
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact Digit.of_size (h.width i)
    · rw [diagonal_apply_ne _ e]
      exact Digit.zero _ _
  have q : Fields M b b := fun i j => Digit.of_size (h.phase i j)
  obtain ⟨x,c⟩ := matrix_spec a q r r r ((le_max_left _ _).trans p)
  have z : Fields (basis w M) (b*2) (denominatorBits d b) := (basis_range h hw).digit
  obtain ⟨g,l⟩ := matrix_spec z.transpose z le_rfl le_rfl le_rfl ((le_max_right _ _).trans p)
  have v : (Vector.ofFn (fun i => (w i)⁻¹)).get = fun i => (w i)⁻¹ := by funext i; simp
  simp only [paidStart,x,v]
  change (⟨read (matrix k (basis w M)ᵀ (basis w M)),Ambient.omega d⟩ : State (rank d)) =
    start w M ∧ _
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add c l) _⟩
  rw [g,start,tabulate_eq]

end ECDLP.Gauss.Quotient.Recursion.Binary
