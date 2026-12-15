import Review.formal.NumericalTranscendentals
import Review.formal.NumericalInput
import Review.formal.GaussPacketBits

/-!
# Height of the actual numerical input, its metric bound and multiplier guard
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Matrix Finset
open scoped Matrix
variable {d : ℕ} {p : Phi d} {w₀ x : Vec d} {P : QPacket (Fin d)}

theorem Short.toSize (h : Short u a) (l : a+a ≤ b) : Ambient.Size u (2^b) :=
  QPacket.size_mono (Digit.sizes h) (Nat.pow_le_pow_right (by decide) l)

theorem Short.fromSize (h : Ambient.Size u (2^a)) : Short u a :=
  Digit.of_size h

theorem Joint.fromSize (h : QPacket.PairSize z (2^a)) : Joint z (4*a) :=
  (Joint.of_digits (Digit.of_size h.1) (Digit.of_size h.2)).up (by omega)

theorem nat_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) (l : s.card ≤ k)
    (h : ∀ i ∈ s, Fits (f i) a) : Fits (∑ i ∈ s, f i) (k+a) := by
  refine ((Fits.self k).mul (show Fits (2^a) a from le_rfl)).down ?_
  apply (Finset.sum_le_sum (g:=fun _ => 2^a) h).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ l

theorem bits_le (h : Fits n k) : Parameters.bits n ≤ k+1 := by
  by_cases e : n = 0
  · rw [e]
    exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  have l : n < 2^(k+1) := by
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr l)

def dotBits (d a b : ℕ) := (a+b+1)*d

theorem short_dot {f g : Vec d} (h : ∀ i, Short (f i) a) (l : ∀ i, Short (g i) b) :
    Short (f ⬝ᵥ g) (dotBits d a b) :=
  Short.sum univ _ (by simp) fun i _ => (h i).times (l i)

theorem short_mv {M : Matrix (Fin d) (Fin d) ℚ} (h : ∀ i j, Short (M i j) a)
    (l : ∀ i, Short (x i) b) (i : Fin d) : Short ((M *ᵥ x) i) (dotBits d a b) :=
  short_dot (h i) l

structure InRange (p : Phi d) (a : ℕ) : Prop where
  mat : ∀ i j, Short (p.A i j) a
  lin : ∀ i, Short (p.b i) a
  phase : Short p.c a

def initScalar (d a : ℕ) :=
  5*a + dotBits d a a + dotBits d a (dotBits d a a) + 5

def initBits (d a : ℕ) := 2*initScalar d a

theorem initial_size (h : InRange p a) (hw : ∀ i, Short (w₀ i) a)
    (hx : ∀ i, Short (x i) a) : QPacket.Encoded (initial p w₀ x) (2^initBits d a) := by
  have tab (v : Vec d) : initial.tabQ v = v := by
    funext i
    simp [initial.tabQ,QPacket.storeVec]
  have f := short_mv h.mat hx
  have g := ((short_dot hx f).divide Short.two).plus (short_dot h.lin hx)
  rw [initial,tab,QPacket.cache_eq]
  unfold initBits initScalar
  refine ⟨fun i j => ⟨?_,?_⟩,fun i => ?_,fun i => ?_,?_⟩
  · simp only [of_apply,diagonal_apply]
    split
    · exact ((hw _).power 2).inverse.toSize (by omega)
    · exact (Short.zero 0).toSize (by omega)
  · exact (h.mat i j).neg.toSize (by omega)
  · exact (hx i).toSize (by omega)
  · exact ((h.lin i).plus (f i)).toSize (by omega)
  · exact (g.plus h.phase).toSize (by omega)

def controlBits (d a : ℕ) := d+6*a+3

theorem control_size (h : ∀ i, Short (w₀ i) a) : Fits (control w₀) (controlBits d a) := by
  have e (i : Fin d) : Fits (axisLimit w₀ i) (6*a+1) := by
    have p := (h i).power 2
    exact (p.ceil.add p.inverse.ceil).up (by omega)
  have z := nat_sum univ _ (show (univ : Finset (Fin d)).card ≤ d by simp)
    (fun i _ => e i)
  exact (Fits.two.add z).up (by unfold controlBits;omega)

def gainLimit (d a : ℕ) := d*(QPacket.commonBits d a+1)

theorem gain_size (h : QPacket.Encoded P (2^a)) : gain P ≤ gainLimit d a :=
  Nat.mul_le_mul_left _ (bits_le h.common_fits)

end ECDLP.Numerics.Cost
