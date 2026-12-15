import Review.formal.TateSuffixTerminals

/-!
# Signed vectors indexed by a suffix and one earlier ordinal

The ordinal equal to the axis length acts as a sentinel. With this
ordinal the vector is precisely the suffix.
-/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Uniform ECDLP.Tate.Schedule.Exec
variable {I : Type} (a : Axes I) (v : I → ℤ) {k b : ℕ}

def keep (k b : ℕ) (x : I) : ℤ :=
  if k ≤ rank a x ∨ rank a x=b then v x else 0

def tail (k : ℕ) := keep a v k a.size

theorem rank_lt (x : I) : rank a x < a.size := (a.enum.symm x).isLt

theorem tail_at (k : ℕ) (x : I) :
    tail a v k x = if k ≤ rank a x then v x else 0 := by
  simp only [tail,keep,(rank_lt a x).ne,or_false]

theorem tail_empty : tail a v a.size = 0 := by
  ext x
  rw [tail_at, ite_eq_right (not_le.mpr (rank_lt a x))]
  rfl

theorem bottom (b : ℕ) : keep a v 0 b = v := by
  ext x
  simp [keep]

theorem drop (h : k ≤ b) : keep a v k b = tail a v k := by
  ext x
  rw [tail_at,keep]
  split <;> split <;> first | rfl | omega

theorem fetch (j : I) :
    keep a v (rank a j+1) (rank a j) = tail a v (rank a j) := by
  ext x
  rw [tail_at,keep]
  split <;> split <;> first | rfl | omega

theorem omit_zero (i : I) (h : v i = 0) :
    keep a v k (rank a i) = tail a v k := by
  ext x
  rw [keep,tail_at]
  by_cases s : rank a x=rank a i
  · rw [rank_injective a s,h]
    simp
  simp [s]

theorem skip (j : I) (h : v j = 0) (b : ℕ) :
    keep a v (rank a j) b = keep a v (rank a j+1) b := by
  ext x
  by_cases s : rank a x = rank a j
  · rw [rank_injective a s]
    simp [keep,h]
  rw [keep,keep]
  split <;> split <;> first | rfl | omega

theorem same (j : I) (h : rank a j ≤ b) :
    keep a v (rank a j) b = keep a v (rank a j+1) (rank a j) :=
  (drop a v h).trans (fetch a v j).symm

theorem copy (i j : I) (h : v i=0) :
    keep a v (rank a j) (rank a i) = keep a v (rank a j+1) (rank a j) :=
  (omit_zero a v i h).trans (fetch a v j).symm

theorem signed (h : Lattice.Signed v) (k b : ℕ) : Lattice.Signed (keep a v k b) := by
  intro x
  rw [keep]
  split
  · exact h x
  decide

variable [DecidableEq I]

theorem add_one (h : Lattice.Signed v) (i : I) (nz : v i ≠ 0) (le : rank a i < k) :
    keep a v k (rank a i) = tail a v k + signBasis i (v i) := by
  ext x
  rw [keep,Pi.add_apply,tail_at,sign_at nz (h i)]
  by_cases hi : x=i
  · subst x; simp [not_le.mpr le]
  have ne : rank a x ≠ rank a i := fun w => hi (rank_injective a w)
  simp [hi,ne]

theorem start (h : Lattice.Signed v) (i : I) (nz : v i ≠ 0) :
    keep a v a.size (rank a i) = signBasis i (v i) := by
  rw [add_one a v h i nz (rank_lt a i),tail_empty,zero_add]

theorem add_two (h : Lattice.Signed v) (i j : I) (l : rank a i < rank a j)
    (hi : v i ≠ 0) (hj : v j ≠ 0) :
    keep a v (rank a j) (rank a i) =
      tail a v (rank a j+1) + signBasis i (v i) + signBasis j (v j) := by
  rw [add_one a v h i hi l,←fetch a v j,add_one a v h j hj (Nat.lt_succ_self _)]
  abel
end ECDLP.Tate.Suffix
