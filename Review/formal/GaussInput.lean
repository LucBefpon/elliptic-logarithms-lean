import Review.formal.GaussInitial
import Review.formal.GaussRun

/-!
# Initial rational sizes for the lattice construction

Bounds count ordinary reduced numerators in absolute value and positive
denominators. One common denominator is obtained by multiplying at most
d²+2d such entries, then taking its fourth power. No factoring is used.
-/

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}


variable {w : QV d} {M : QMat d} {A D : ℕ}

def Size (q : ℚ) (A : ℕ) := q.den ≤ A ∧ q.num.natAbs ≤ A

theorem Size.inv {q : ℚ} (h : Size q A) (hq : q ≠ 0) : Size q⁻¹ A := by
  rw [Size,Rat.den_inv_of_ne_zero hq,← Rat.den_inv_of_ne_zero (inv_ne_zero hq),inv_inv]
  exact h.symm

theorem Size.abs {q : ℚ} (h : Size q A) : |q| ≤ (A:ℚ) := by
  have hn : |q.num| ≤ (A:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h.2
  have hi : |(q.num:ℚ)| ≤ A := by exact_mod_cast hn
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [← Rat.den_mul_eq_num,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hi
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans hi

structure Input (w : QV d) (M : QMat d) (A : ℕ) : Prop where
  one : 1 ≤ A
  width : ∀ i, Size (w i) A
  phase : ∀ i j, Size (M i j) A

abbrev Place (d : ℕ) := Both d ⊕ (Fin d × Fin d)

def entry (w : QV d) (M : QMat d) : Place d → ℚ :=
  Sum.elim (Sum.elim w (fun i => (w i)⁻¹)) (fun z => M z.1 z.2)

def common (w : QV d) (M : QMat d) := ∏ j, (entry w M j).den

def gramDen (w : QV d) (M : QMat d) := common w M ^ 4

theorem common_pos (w : QV d) (M : QMat d) : 0 < common w M :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem gramDen_pos (w : QV d) (M : QMat d) : 0 < gramDen w M :=
  pow_pos (common_pos _ _) _

theorem Input.bound (h : Input w M A) (hw : ∀ i, w i ≠ 0) : InputBound w M A :=
  ⟨h.one,fun i => (h.width i).abs,fun i => ((h.width i).inv (hw i)).abs,
    fun i j => (h.phase i j).abs⟩

theorem Input.entry_size (h : Input w M A) (hw : ∀ i, w i ≠ 0) (a : Place d) :
    Size (entry w M a) A := by
  rcases a with (i|i)|⟨i,j⟩
  · exact h.width i
  · exact (h.width i).inv (hw i)
  · exact h.phase i j

theorem Input.den_le (h : Input w M A) (hw : ∀ i, w i ≠ 0) :
    gramDen w M ≤ A ^ ((d+d+d*d)*4) := by
  rw [gramDen,pow_mul]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ ∏ _ : Place d, A := Finset.prod_le_prod (fun i _ => (h.entry_size hw i).1)
    _ = _ := by simp [Place,Both]

theorem entry_whole (w : QV d) (M : QMat d) (a : Place d) :
    Whole ((common w M:ℚ)*entry w M a) := by
  obtain ⟨e,he⟩ := Finset.dvd_prod_of_mem (fun j => (entry w M j).den) (Finset.mem_univ a)
  refine ⟨(entry w M a).num * e,?_⟩
  rw [common,he,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]

theorem whole_product {q r : ℚ} (h : Whole ((D:ℚ)*q)) (g : Whole ((D:ℚ)*r)) :
    Whole (((D^2:ℕ):ℚ)*(q*r)) := by
  rw [Nat.cast_pow,sq,mul_mul_mul_comm]
  exact h.mul g

theorem whole_square {q : ℚ} (h : Whole ((D:ℚ)*q)) : Whole (((D^2:ℕ):ℚ)*q) := by
  rw [Nat.cast_pow,sq,mul_assoc]
  exact (Whole.nat D).mul h

theorem basis_clears (w : QV d) (M : QMat d) : Clears ((common w M)^2) (basis w M) := by
  intro i j
  rw [basis,tabulate_eq,submatrix_apply,lattice]
  have hz : Whole (0:ℚ) := ⟨0,(Int.cast_zero).symm⟩
  rcases order d i with a|a <;> rcases order d j with b|b
  · rw [fromBlocks_apply₁₁,diagonal_apply]
    split
    · exact whole_square (entry_whole w M (.inl (.inl a)))
    · simpa using hz
  · rw [fromBlocks_apply₁₂, diagonal_mul]
    exact whole_product (entry_whole w M (.inl (.inl a))) (entry_whole w M (.inr (a,b)))
  · simpa using hz
  · rw [fromBlocks_apply₂₂,diagonal_apply]
    split
    · exact whole_square (entry_whole w M (.inl (.inr a)))
    · simpa using hz

theorem clears (w : QV d) (M : QMat d) : Clears (gramDen w M) (start w M).G := by
  have hb := basis_clears w M
  rw [start_G,gramDen,show 4=2+2 by rfl,pow_add]
  exact hb.transpose.mul hb

theorem InputBound.basis (h : InputBound w M A) : QLimit (basis w M) (A^2) := by
  intro i j
  rw [Ambient.basis,tabulate_eq,submatrix_apply,lattice]
  have e : (A:ℚ) ≤ ((A^2:ℕ):ℚ) := Nat.cast_le.mpr (Nat.le_self_pow (by decide) _)
  rcases order d i with a|a <;> rcases order d j with b|b
  · rw [fromBlocks_apply₁₁,diagonal_apply]
    split
    · exact (h.width a).trans e
    · simp
  · rw [fromBlocks_apply₁₂,diagonal_mul,abs_mul,Nat.cast_pow,sq]
    exact mul_le_mul (h.width a) (h.phase a b) (abs_nonneg _) (Nat.cast_nonneg _)
  · simp
  · rw [fromBlocks_apply₂₂,diagonal_apply]
    split
    · exact (h.inv a).trans e
    · simp

theorem InputBound.gram (h : InputBound w M A) : QLimit (start w M).G (2*d*A^4) := by
  rw [start_G,← rank_eq,show 4=2+2 by rfl,pow_add]
  exact h.basis.transpose.mul h.basis

theorem skew_limit (d : ℕ) : ZLimit (omega d) 1 := by
  intro i j
  rw [omega,submatrix_apply,skew]
  rcases order d i with a|a <;> rcases order d j with b|b <;>
    simp [Matrix.one_apply] <;> split <;> simp

end ECDLP.Gauss.Quotient.Ambient
