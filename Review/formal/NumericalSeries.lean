import Review.formal.NumericalJoint

/-!
# Denominators in the Taylor state and the Fourier multiplier

The exponent for every Taylor term is linear in the iteration index
with the bound per factor fixed. Adding unreduced fractions then costs
at most a quadratic exponent. Both statements apply at every prefix.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}

theorem series_step (z : Pair) (n : ℕ) :
    series z (n+1) = ((series z n).1+(series z n).2,divNat (mul (series z n).2 z) (n+1)) := by
  rw [series,Nat.fold_succ]
  rfl

def seriesBits (a n : ℕ) := n*(n*(a+n+1)+1)

theorem state (h : Joint z a) (l : n ≤ m) :
    Joint (series z n).1 (n*(m*(a+m+1)+1)) ∧
    Joint (series z n).2 (n*(a+m+1)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact ⟨Joint.zero,Joint.unit⟩
  | succ n ih =>
    obtain ⟨s,t⟩ := ih (by omega)
    rw [series_step]
    constructor
    · apply (s.plus t).up
      rw [Nat.succ_mul]
      have := Nat.mul_le_mul_right (a+m+1) (Nat.le_of_succ_le l)
      omega
    · apply ((t.times h).divide (Nat.succ_pos n) ((Fits.self m).down l)).up
      rw [Nat.succ_mul]
      omega

theorem state_envelope (h : Joint z a) (l : n ≤ m) :
    Joint (series z n).1 (seriesBits a m) ∧
    Joint (series z n).2 (seriesBits a m) := by
  obtain ⟨s,t⟩ := state h l
  refine ⟨s.up (Nat.mul_le_mul_right _ l),t.up ?_⟩
  by_cases p : m = 0
  · have : n = 0 := by omega
    simp [this]
  exact Nat.mul_le_mul l (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero p)))

theorem taylor_size (h : Joint z a) (m t : ℕ) :
    Joint (taylor z m t) (seriesBits a (terms m t)) :=
  (state h (le_refl (terms m t))).1

theorem roots_size {l : List Pair} (h : ∀ u ∈ l, Joint u a) (v : Radical)
    (g : Joint v.2 b) : Joint (l.foldl attach v).2 (b+l.length*(a+1)) := by
  induction l generalizing v b with
  | nil => simpa using g
  | cons u l ih =>
    rw [List.foldl_cons,List.length_cons]
    have k : Joint (attach v u).2 (b+a+1) := g.times (h u (by simp))
    exact (ih (fun q t => h q (by simp [t])) _ k).up (by rw [Nat.succ_mul]; omega)

theorem folded {l : List Pair} (h : ∀ u ∈ l, Joint u a) :
    Joint (foldRoot l).2 (l.length*(a+1)) := by
  simpa [foldRoot] using roots_size h (false,(1,0)) Joint.unit


end ECDLP.Numerics.Cost
