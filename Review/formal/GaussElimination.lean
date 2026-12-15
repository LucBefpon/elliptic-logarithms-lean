import Review.formal.GaussPass

/-!
# Bounded minors throughout elimination

The entries of a Schur complement can be huge in absolute value even if
the input entries are small. A single weight, the absolute determinant
of the cleared pivot block, bounds all denominators at once. The proof
allows singular, nonsymmetric matrices and arbitrary row choices.
-/

namespace ECDLP.Gauss.Quotient.Recursion
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {k m D L : ℕ}

variable {N P A B : ℕ}

open DLog.Triangular (Mat Positive Z)
open DLog.Segment (ProjectedShortest)
open DLog.SizeReduction (SizeReduced)
open DLog.GramShortest (normSq first normSq_first search)
open DLog.ReductionSpec (Reduced Tail change_mul project_valid)
open DLog.Kannan (Step reduce save tailStep improve)
variable {G : QMat n}

open DLog.RationalLLL (lll lll_isUnit)
open DLog.ReductionSpec (reduce_correct shorten)
open DLog.Kannan (save_matrix)

open DLog.RationalLLL (denominator potential fuel sweep sizeReduce readTable)
variable {a b e : ℕ}

variable {C : ℕ}


def Packed (C : ℕ) (x : ℚ) : Prop := Whole x ∧ |x| ≤ (C:ℚ)

theorem Packed.sign {x y : ℚ} (h : Packed C x) (e : |y| = |x|) : Packed C y := by
  refine ⟨?_,e.le.trans h.2⟩
  obtain ⟨z,hz⟩ := h.1
  rcases abs_eq_abs.mp e with r|r
  · exact ⟨z,r.trans hz⟩
  · exact ⟨-z,by rw [r,hz,Int.cast_neg]⟩

theorem Packed.nat {x : ℚ} (h : Packed C x) (p : x ≠ 0) :
    ∃ u : ℕ, 0 < u ∧ u ≤ C ∧ (u:ℚ) = |x| := by
  obtain ⟨z,r⟩ := h.1
  have e : (z.natAbs:ℚ) = |x| := by rw [r,← Int.cast_natCast (R:=ℚ),Int.natCast_natAbs,Int.cast_abs]
  refine ⟨z.natAbs,?_,?_,e⟩
  · exact Nat.cast_pos (α := ℚ) |>.mp (e.symm ▸ abs_pos.mpr p)
  · exact Nat.cast_le (α := ℚ) |>.mp (e.le.trans h.2)

/-- The bound applies to arbitrary submatrices, with indices allowed to
repeat. This includes indexed leading blocks as well as row swaps. -/
structure Minors (G : QMat n) (D L C : ℕ) : Prop where
  den : 0 < D
  pos : 0 < L
  small : L ≤ C
  all : ∀ k, k ≤ n → ∀ f g : Fin k → Fin n,
    Packed C ((L:ℚ)*D^k*(G.submatrix f g).det)

theorem Minors.start (d : 0 < D) (c : Clears D G) (g : QLimit G A) (r : n ≤ N) :
    Minors G D 1 (cofactorCap N (D*A)) := by
  refine ⟨d,one_pos,by unfold cofactorCap; exact Nat.succ_le_of_lt (by positivity),?_⟩
  intro k p f t
  have u := c.volume k (units f) (units t)
  rw [unit_mixed] at u
  refine ⟨u,?_⟩
  have l : QLimit ((D:ℚ) • G.submatrix f t) (D*A) := by
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (g _ _) (by positivity)
  have h := l.det
  rw [det_smul,Fintype.card_fin] at h
  rw [Nat.cast_one,one_mul,cofactorCap,Nat.cast_mul,Nat.cast_pow]
  have q := p.trans r
  apply h.trans
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le q))
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _)) k).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos (D*A)) q)) (by positivity) (Nat.cast_nonneg _)

theorem Minors.shuffle (h : Minors G D L C) {k : ℕ} (p : k ≤ n) (f g : Fin k → Fin n) :
    Minors (G.submatrix f g) D L C :=
  ⟨h.den,h.pos,h.small,fun j r x y => h.all j (r.trans p) (f ∘ x) (g ∘ y)⟩

theorem Minors.entry (h : Minors G D L C) (i j : Fin n) :
    Packed C (((L*D:ℕ):ℚ)*G i j) := by
  have u := h.all 1 (Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
    (fun _ => i) (fun _ => j)
  rw [det_fin_one,submatrix_apply,pow_one] at u
  rwa [Nat.cast_mul]

theorem Minors.limit (h : Minors G D L C) : QLimit G C := by
  intro i j
  have b := (h.entry i j).2
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at b
  have u : (1:ℚ) ≤ ↑(L*D) := by exact_mod_cast Nat.mul_pos h.pos h.den
  exact (le_mul_of_one_le_left (abs_nonneg _) u).trans b

def pad (f : Fin k → Fin n) : Fin (k+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ f)

theorem padded_det {G : QMat (n+1)} (p : G 0 0 ≠ 0) (f g : Fin k → Fin n) :
    (G.submatrix (pad f) (pad g)).det =
      G 0 0 * ((project G).submatrix f g).det := by
  rw [pivot_factor _ (show G.submatrix (pad f) (pad g) 0 0 ≠ 0 from p)]
  have e : project (G.submatrix (pad f) (pad g)) = (project G).submatrix f g := by
    ext i j
    simp [pad,project_entry]
  rw [e]
  rfl

theorem Minors.pivot {G : QMat (n+1)} (h : Minors G D L C) (p : G 0 0 ≠ 0) :
    ∃ u, Minors (project G) D u C := by
  have e := h.entry 0 0
  rw [Nat.cast_mul] at e
  obtain ⟨u,hp,b,r⟩ := e.nat (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.pos.ne')
    (Nat.cast_ne_zero.mpr h.den.ne')) p)
  refine ⟨u,h.den,hp,b,?_⟩
  intro k q f g
  apply (h.all (k+1) (Nat.succ_le_succ q) (pad f) (pad g)).sign
  rw [padded_det p,r,pow_succ]
  simp only [abs_mul,abs_abs]
  ring

end ECDLP.Gauss.Quotient.Recursion
