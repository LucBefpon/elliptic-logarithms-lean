import Review.formal.GroupRadixDigits

/-!
A scalar multiple of a digit vector has a carry-free expression over
twice as many powers of the radix. The two projections below are maps
of integer lattices, so no assumption on the point group is needed.
-/

namespace ECDLP.GroupReduction.RadixBox
open Finset
variable {d D : ℕ} {j δ : ℤ} {x : Fin d → ℤ}

abbrev Axis (d : ℕ) := Fin (2*d)
abbrev Axes (d : ℕ) := Axis d ⊕ Axis d

/-- The order query uses only the first coordinate of the lattice. -/
def orderMap (d D : ℕ) : (Fin (2*d) → ℤ) →+ (Fin 2 → ℤ) where
  toFun z i := if i = 0 then value D z else 0
  map_zero' := by ext i; simp [value_zero]
  map_add' x y := by ext i; simp only [Pi.add_apply, value_add]; split <;> simp

/-- The log query has two independent lists of powers. -/
def logMap (d D : ℕ) : (Fin (2*d) ⊕ Fin (2*d) → ℤ) →+ (Fin 2 → ℤ) where
  toFun z i := if i = 0 then value D (fun k => z (.inl k)) else value D (fun k => z (.inr k))
  map_zero' := by ext i; simp [value]
  map_add' x y := by
    ext i
    simp [value, add_mul, sum_add_distrib]
    split <;> rfl

def signedDigits (d D : ℕ) (j : ℤ) (i : Fin d) : ℤ :=
  if j < 0 then -digits d D j.natAbs i else digits d D j.natAbs i

lemma value_signed (pos : 0 < D) (room : j.natAbs < D^d) :
    value D (signedDigits d D j) = j := by
  have e := value_digits pos room
  unfold value at *
  by_cases h : j < 0
  · simp only [signedDigits, ite_eq_left h, neg_mul, sum_neg_distrib, e]
    omega
  · simp only [signedDigits, ite_eq_right h, e]
    omega

lemma signedDigits_lt (pos : 0 < D) (j : ℤ) (i : Fin d) :
    (signedDigits d D j i).natAbs < D := by
  have h := valid_digits pos d j.natAbs i
  unfold signedDigits
  split <;> omega

/-- Shift a digit polynomial by i places. The sum has at most one
nonzero term, even for a signed polynomial. -/
def shift (e : Fin d → ℤ) (i : ℕ) (k : Axis d) : ℤ :=
  ∑ h : Fin d, if i+h.val = k.val then e h else 0

lemma shift_bound {e : Fin d → ℤ} (he : ∀ h, (e h).natAbs < D)
    (i : ℕ) (k : Axis d) : (shift e i k).natAbs ≤ D := by
  by_cases q : ∃ h : Fin d, i+h.val = k.val
  · obtain ⟨h, hh⟩ := q
    rw [shift, sum_eq_single_of_mem h (mem_univ _), ite_eq_left hh]
    · exact (he h).le
    · intro t _ neq
      exact ite_eq_right (fun ht => neq (Fin.ext (by omega)))
  · rw [shift, sum_eq_zero]
    · simp
    · exact fun t _ => ite_eq_right (fun ht => q ⟨t,ht⟩)

lemma shift_value (e : Fin d → ℤ) {i : ℕ} (hi : i < d) (D : ℕ) :
    value D (shift e i) = value D e * (D : ℤ)^i := by
  simp only [value, shift, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  let k : Axis d := ⟨i+h.val, by omega⟩
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · simp only [k, ite_true, pow_add]
    ring
  · intro l _ neq
    have ne : i + h.val ≠ l.val := fun eq => neq (Fin.ext eq.symm)
    rw [ite_eq_right ne, zero_mul]

def pulse (d : ℕ) (δ : ℤ) (k : Axis d) := if k.val = 0 then δ else 0

lemma pulse_value (hd : 0 < d) (D : ℕ) (δ : ℤ) :
    value D (pulse d δ) = δ := by
  let k : Axis d := ⟨0, by omega⟩
  rw [value, sum_eq_single_of_mem k (mem_univ _)]
  · simp [pulse,k]
  · intro l _ neq
    have ne : l.val ≠ 0 := fun e => neq (Fin.ext e)
    simp [pulse,ne]

/-- The offset is one for order search and zero for logarithm search. -/
def conv (e : Fin d → ℤ) (offset δ : ℤ) (k : Axis d) : LinearIndex (Fin d) where
  base := offset * shift e 0 k + pulse d δ k
  coeff i := shift e i.val k

def eval {I : Type} (f : I → LinearIndex (Fin d)) (x : Fin d → ℤ) : I → ℤ :=
  fun k => (f k).eval x

lemma conv_value (hd : 0 < d) (D : ℕ) (e : Fin d → ℤ) (offset δ : ℤ)
    (x : Fin d → ℤ) :
    value D (eval (conv e offset δ) x) = value D e * (value D x + offset) + δ := by
  have main : (∑ k : Axis d, (∑ i : Fin d, shift e i.val k * x i) * (D : ℤ)^k.val) =
      value D e * value D x := by
    simp only [sum_mul]
    rw [sum_comm, show value D x = ∑ i, x i * (D : ℤ)^i.val from rfl, mul_sum]
    apply sum_congr rfl
    intro i _
    calc
      _ = value D (shift e i.val) * x i := by
        rw [value, sum_mul]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [shift_value e i.isLt]; ring
  have more : (∑ k : Axis d, offset * shift e 0 k * (D : ℤ)^k.val) =
      offset * value D e := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    change offset * value D (shift e 0) = _
    rw [shift_value e hd, pow_zero, mul_one]
  rw [value]
  simp only [eval, LinearIndex.eval, conv, add_mul, sum_add_distrib, main, more]
  change _ + value D (pulse d δ) + _ = _
  rw [pulse_value hd]
  ring

def orderForm (d D : ℕ) (j δ : ℤ) := conv (signedDigits d D j) 1 δ

def targetForm (e : Fin d → ℤ) (k : Axis d) : LinearIndex (Fin d) where
  base := -shift e 0 k
  coeff _ := 0

def logForm (d D : ℕ) (j δ : ℤ) : Axes d → LinearIndex (Fin d) :=
  Sum.elim (conv (signedDigits d D j) 0 δ) (targetForm (signedDigits d D j))

def lattice (u v : ℤ) (i : Fin 2) : ℤ := if i = 0 then u else v

theorem order_exact (hd : 0 < d) (pos : 0 < D) (room : j.natAbs < D^d)
    (δ : ℤ) (x : Fin d → ℤ) :
    orderMap d D (eval (orderForm d D j δ) x) = lattice (j*(value D x+1)+δ) 0 := by
  funext i
  simp [orderMap, lattice, orderForm, conv_value hd, value_signed pos room]

theorem log_exact (hd : 0 < d) (pos : 0 < D) (room : j.natAbs < D^d)
    (δ : ℤ) (x : Fin d → ℤ) :
    logMap d D (eval (logForm d D j δ) x) = lattice (j*value D x+δ) (-j) := by
  have target : value D (eval (targetForm (signedDigits d D j)) x) = -j := by
    simp only [value, eval, LinearIndex.eval, targetForm, zero_mul, sum_const_zero, add_zero,
      neg_mul, sum_neg_distrib]
    change -value D (shift (signedDigits d D j) 0) = -j
    rw [shift_value _ hd, pow_zero, mul_one, value_signed pos room]
  funext i
  change (if i = 0 then value D (eval (conv (signedDigits d D j) 0 δ) x)
    else value D (eval (targetForm (signedDigits d D j)) x)) = _
  rw [conv_value hd, target, value_signed pos room, add_zero]
  rfl

end ECDLP.GroupReduction.RadixBox
