import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
Streaming reconstruction of a small signed integer modulo a new modulus.
Products may be far too large to store. The input is a pair of functions
from an index to the modulus and to an integer residue. The implementations
of the three scans use only short modular products and single accumulators.
-/
namespace ECDLP.SignedCRT
open Finset

/-- Modular product, tail recursive even when the input is regenerated. -/
def prodLoop (m : ℤ) (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, a => a % m
  | i+1, a => prodLoop m f i (a * f i % m)

/-- Running sum with an initial offset. -/
def addLoop (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, a => a
  | i+1, a => addLoop f i (a+f i)

def product (m : ℤ) (f : ℕ → ℤ) (n : ℕ) := prodLoop m f n 1

def cofMod (p : ℤ) (m : ℕ → ℤ) (n i : ℕ) :=
  product p (fun j => if j=i then 1 else m j) n

def digit (m r : ℕ → ℤ) (n i : ℕ) :=
  (r i * Int.gcdA (cofMod (m i) m n i) (m i)) % m i

def scale (n : ℕ) : ℤ := 32*((n:ℤ)+1)

def fixedPoint (m r : ℕ → ℤ) (n i : ℕ) :=
  scale n * digit m r n i / m i

def correction (m r : ℕ → ℤ) (n : ℕ) :=
  (2 * addLoop (fixedPoint m r n) n 0 + scale n) / (2 * scale n)

def residue (p : ℤ) (m r : ℕ → ℤ) (n : ℕ) :=
  (addLoop (fun i => digit m r n i * cofMod p m n i % p) n 0 -
      correction m r n * product p m n) % p

theorem prodLoop_eq (m : ℤ) (f : ℕ → ℤ) (n : ℕ) (a : ℤ) :
    prodLoop m f n a = a * (∏ i ∈ range n, f i) % m := by
  induction n generalizing a with
  | zero => simp [prodLoop]
  | succ n ih =>
    rw [prodLoop, ih, prod_range_succ]
    have h (x y : ℤ) : (x%m)*y % m = x*y%m := by
      rw [Int.mul_emod (x%m), Int.emod_emod, ←Int.mul_emod]
    rw [h]
    congr 1
    ring

theorem addLoop_eq (f : ℕ → ℤ) (n : ℕ) (a : ℤ) :
    addLoop f n a = a + ∑ i ∈ range n, f i := by
  induction n generalizing a with
  | zero => simp [addLoop]
  | succ n ih => rw [addLoop, ih, sum_range_succ]; ring

theorem residue_product (p : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    product p f n = (∏ i ∈ range n, f i) % p := by rw [product, prodLoop_eq, one_mul]

/- The following three large integers are used in the proof only. -/
def modulus (m : ℕ → ℤ) (n : ℕ) := ∏ i ∈ range n, m i
def cofactor (m : ℕ → ℤ) (n i : ℕ) := ∏ j ∈ (range n).erase i, m j
def lifted (m r : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, digit m r n i * cofactor m n i

theorem cof_eq (p : ℤ) (m : ℕ → ℤ) (n i : ℕ) :
    cofMod p m n i = cofactor m n i % p := by
  rw [cofMod, residue_product, cofactor]
  congr 1
  rw [←prod_erase (a:=i) (s:=range n) (f:=fun j => if j=i then 1 else m j) (by simp)]
  exact prod_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1)

theorem mul_cofactor {m : ℕ → ℤ} {n i : ℕ} (h : i ∈ range n) :
    m i * cofactor m n i = modulus m n := mul_prod_erase _ _ h

theorem mod_eq (m x : ℤ) : x%m ≡ x [ZMOD m] := Int.emod_emod _ _

def Good (m : ℕ → ℤ) (n : ℕ) :=
  (∀ i ∈ range n, 0 < m i) ∧ (↑(range n) : Set ℕ).Pairwise (Function.onFun IsCoprime m)

variable {m r : ℕ → ℤ} {n : ℕ} {z : ℤ}

theorem digit_correct (good : Good m n) {i : ℕ} (hi : i ∈ range n) :
    digit m r n i * cofactor m n i ≡ r i [ZMOD m i] := by
  let c := cofMod (m i) m n i
  have cop : IsCoprime (cofactor m n i) (m i) :=
    IsCoprime.prod_left (fun j hj => good.2 (mem_erase.mp hj).2 hi (mem_erase.mp hj).1)
  have gd : c.gcd (m i) = 1 := by
    rw [show c=cofactor m n i % m i from cof_eq _ _ _ _, Int.gcd_emod]
    exact Int.isCoprime_iff_gcd_eq_one.mp cop
  have bez := Int.gcd_eq_gcd_ab c (m i)
  rw [gd, Nat.cast_one] at bez
  have inv : c.gcdA (m i) * c ≡ 1 [ZMOD m i] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨c.gcdB (m i), by linarith⟩
  have cm : c ≡ cofactor m n i [ZMOD m i] := by
    rw [show c=cofactor m n i % m i from cof_eq _ _ _ _]
    exact mod_eq _ _
  calc
    _ ≡ (r i * c.gcdA (m i)) * c [ZMOD m i] := (mod_eq _ _).mul cm.symm
    _ ≡ r i [ZMOD m i] := by
      rw [mul_assoc]
      simpa only [mul_one] using (Int.ModEq.refl (r i)).mul inv

theorem global_congruence (good : Good m n)
    (read : ∀ i<n, r i ≡ z [ZMOD m i]) :
    ∃ k : ℤ, lifted m r n = z + k * modulus m n := by
  have div : modulus m n ∣ lifted m r n - z := by
    apply prod_dvd_of_coprime good.2
    intro i hi
    have last := (digit_correct (r:=r) good hi).trans (read i (mem_range.mp hi))
    rw [lifted, ←sum_erase_add _ _ hi, add_sub_assoc]
    refine dvd_add (dvd_sum ?_) (Int.modEq_iff_dvd.mp last.symm)
    intro j hj
    have ne := (mem_erase.mp hj).1
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem m (mem_erase.mpr ⟨Ne.symm ne,hi⟩)) _
  obtain ⟨k,eq⟩ := div
  exact ⟨k, by linarith⟩

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem digit_bounds (good : Good m n) {i : ℕ} (hi : i ∈ range n) :
    0 ≤ digit m r n i ∧ digit m r n i < m i :=
  ⟨Int.emod_nonneg _ (good.1 _ hi).ne', Int.emod_lt_of_pos _ (good.1 _ hi)⟩

theorem fixed_bounds (good : Good m n) {i : ℕ} (hi : i ∈ range n) :
    0 ≤ fixedPoint m r n i ∧ fixedPoint m r n i < scale n := by
  have b := digit_bounds (r:=r) good hi
  have h := good.1 _ hi
  unfold fixedPoint
  exact ⟨Int.ediv_nonneg (mul_nonneg (scale_pos n).le b.1) h.le,
    (Int.ediv_lt_iff_lt_mul h).mpr (mul_lt_mul_of_pos_left b.2 (scale_pos n))⟩

theorem sum_bounds (f : ℕ → ℤ) {N B : ℕ} (h : ∀ i<N, 0≤f i ∧ f i<(B:ℤ))
    (t : ℕ) (ht : t≤N) :
    0≤addLoop f t 0 ∧ addLoop f t 0 ≤ (t:ℤ)*B := by
  rw [addLoop_eq,zero_add]
  constructor
  · exact sum_nonneg (fun i hi => (h i ((mem_range.mp hi).trans_le ht)).1)
  · have a := sum_le_sum (s:=range t)
      (fun i hi => (h i ((mem_range.mp hi).trans_le ht)).2.le)
    simpa using a

end ECDLP.SignedCRT
