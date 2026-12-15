import Review.formal.NumericalSeries

/-!
# Scalar binary budgets
The same exponent is allowed for the magnitude and denominator. A
signed numerator then needs at most twice this exponent plus two bits.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}

def Short (u : ℚ) (a : ℕ) := Digit u a a

theorem Short.up (h : Short u a) (l : a ≤ b) : Short u b :=
  Digit.raise h l l

theorem Short.encoded (h : Short u a) : Binary.Sized u (a+a) :=
  Binary.sized h

theorem Short.zero (n : ℕ) : Short 0 n := Digit.zero n n

theorem Short.unit : Short 1 0 :=
  ⟨by norm_num,by norm_num [Fits]⟩

theorem Short.two : Short 2 1 :=
  ⟨by norm_num,by norm_num [Fits]⟩

theorem Short.nat (h : Fits n a) : Short (n:ℚ) a :=
  ⟨by rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ n)]; exact_mod_cast (show n ≤ 2^a from h),
    by rw [Rat.den_natCast];exact Nat.two_pow_pos _⟩

theorem Short.integer {x : ℤ} (h : Fits x.natAbs a) : Short (x:ℚ) a := by
  have l : |x| ≤ (↑(2^a:ℕ):ℤ) := by
    rw [←Int.natCast_natAbs,Int.ofNat_le]
    exact h
  exact (Digit.int l).raise le_rfl (Nat.zero_le _)

theorem Short.natFloor (h : Short u a) : Fits ⌊u⌋₊ a := by
  have p : u ≤ (↑(2^a:ℕ):ℚ) := by
    push_cast
    exact (le_abs_self u).trans (Digit.val h)
  simpa only [Fits,Nat.floor_natCast] using Nat.floor_mono p

theorem Short.floor (h : Short u a) : Fits ⌊u⌋.natAbs a := by
  rw [Fits,←Int.ofNat_le,Int.natCast_natAbs,abs_le]
  have p := abs_le.mp (Digit.val h)
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact p.1
  · apply (Int.cast_le (R:=ℚ)).mp
    push_cast
    exact (Int.floor_le _).trans p.2

theorem Short.ceil (h : Short u a) : Fits ⌈u⌉₊ a := by
  apply Nat.ceil_le.mpr
  push_cast
  exact (le_abs_self u).trans (Digit.val h)

theorem Short.neg (h : Short u a) : Short (-u) a := Digit.neg h

theorem Short.plus (h : Short u a) (g : Short v b) :
    Short (u+v) (a+b+1) :=
  (Digit.add h g).raise (by omega) (by omega)

theorem Short.minus (h : Short u a) (g : Short v b) :
    Short (u-v) (a+b+1) :=
  (Digit.sub h g).raise (by omega) (by omega)

theorem Short.times (h : Short u a) (g : Short v b) :
    Short (u*v) (a+b) := Digit.mul h g

theorem Short.power (h : Short u a) (n : ℕ) :
    Short (u^n) (a*n) := Digit.pow h n

theorem Short.inverse (h : Short u a) : Short u⁻¹ (a+a) := Digit.inv h

theorem Short.divide (h : Short u a) (g : Short v b) :
    Short (u/v) (a+(b+b)) := by
  rw [div_eq_mul_inv]
  exact h.times g.inverse

theorem Short.fract (h : Short u a) : Short (Int.fract u) (a+a+1) :=
  h.minus (.integer h.floor)

theorem Short.sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (l : s.card ≤ n)
    (h : ∀ i ∈ s, Short (f i) a) : Short (∑ i ∈ s, f i) ((a+1)*n) := by
  classical
  have g : Short (∑ i ∈ s, f i) ((a+1)*s.card) := by
    clear l
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact .zero _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ]
      exact ((h i (by simp)).plus
        (ih (fun j hj => h j (by simp [hj])))).up (by omega)
  exact g.up (Nat.mul_le_mul_left _ l)

theorem Short.prod {ι : Type} (s : Finset ι) (f : ι → ℚ) (l : s.card ≤ n)
    (h : ∀ i ∈ s, Short (f i) a) : Short (∏ i ∈ s, f i) (a*n) := by
  classical
  have g : Short (∏ i ∈ s, f i) (a*s.card) := by
    clear l
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty];exact Short.unit.up (Nat.zero_le _)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ]
      exact ((h i (by simp)).times
        (ih (fun j hj => h j (by simp [hj])))).up (by omega)
  exact g.up (Nat.mul_le_mul_left _ l)

theorem Joint.fst (h : Joint z a) : Short z.1 a := h.digits.1
theorem Joint.snd (h : Joint z a) : Short z.2 a := h.digits.2

theorem Short.join (h : Short u a) (g : Short v b) :
    Joint (u,v) (a+a+b+b) := Joint.of_digits h g


end ECDLP.Numerics.Cost
