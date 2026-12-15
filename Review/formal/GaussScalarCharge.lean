import Review.formal.GaussGrowthWord

/-!
# Exact comparisons, signed quotients, rounding and interval roots

The sign correction for Euclidean division matters when the numerator
is negative and the remainder is nonzero. Nearest-integer rounding uses
the same half-up convention as the rational size-reduction code.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}


variable {m : ℤ} {u v : ℚ}

theorem Sized.neg (h : Sized u k) : Sized (-u) k := by
  rwa [Sized,Rat.neg_num,Rat.neg_den,Int.natAbs_neg]

def minus (k : ℕ) (u v : ℚ) : Charge (ℤ × ℕ) :=
  let z := plus k u (-v)
  ⟨z.out,z.columns+frameCap k⟩

theorem minus_bound (h : Sized u k) (g : Sized v k) :
    (minus k u v).out = pair (u-v) ∧ (minus k u v).columns ≤ rationalCap k+frameCap k := by
  rw [sub_eq_add_neg]
  exact ⟨(plus_bound h g.neg).1,Nat.add_le_add_right (plus_bound h g.neg).2 _⟩

def less (k : ℕ) (u v : ℚ) : Charge Bool :=
  let a := signed k u.num v.den
  let b := signed k v.num u.den
  ⟨decide (a.out < b.out),a.columns+b.columns+frameCap (k+k+1)⟩

def lessCap (k : ℕ) := scanCap k+frameCap k+(scanCap k+frameCap k)+frameCap (k+k+1)

theorem less_bound (h : Sized u k) (g : Sized v k) :
    (less k u v).out = decide (u < v) ∧ (less k u v).columns ≤ lessCap k := by
  obtain ⟨p,a⟩ := signed_bound h.1 (show Fits (v.den:ℤ).natAbs k by rw [Int.natAbs_natCast]; exact g.2)
  obtain ⟨q,b⟩ := signed_bound g.1 (show Fits (u.den:ℤ).natAbs k by rw [Int.natAbs_natCast]; exact h.2)
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add a b) _⟩
  have l := div_lt_div_iff₀ (show (0:ℚ) < u.den by exact_mod_cast u.den_pos)
    (show (0:ℚ) < v.den by exact_mod_cast v.den_pos) (a:=(u.num:ℚ)) (c:=(v.num:ℚ))
  rw [Rat.num_div_den,Rat.num_div_den] at l
  have e : u.num * (v.den:ℤ) < v.num * (u.den:ℤ) ↔ u < v := by exact_mod_cast l.symm
  simp only [less,p,q,e]

def ediv (k : ℕ) (m : ℤ) (d : ℕ) : Charge ℤ :=
  let z := divide (k+1) m.natAbs d
  let r := if m < 0 then -((z.out.1:ℤ)+(if z.out.2 = 0 then 0 else 1)) else (z.out.1:ℤ)
  ⟨r,z.columns+frameCap k⟩

theorem ediv_bound (h : Fits m.natAbs k) (g : Fits d k) (p : 0 < d) :
    (ediv k m d).out = m / d ∧ (ediv k m d).columns ≤ scanCap k+frameCap k := by
  obtain ⟨q,w⟩ := divide_bound h g p
  refine ⟨?_,Nat.add_le_add_right w _⟩
  simp only [ediv,q]
  have t : (0:ℤ) < d := by exact_mod_cast p
  have e := Int.natAbs_ediv m d
  simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_mod_eq_zero] at e
  split
  · rename_i r
    have l := Int.ediv_neg_of_neg_of_pos r t
    split <;> split at e <;> omega
  · rename_i r
    have l := Int.ediv_nonneg (le_of_not_gt r) t.le
    split at e <;> omega

def rounder (k : ℕ) (u : ℚ) := ediv (k+2) (2*u.num+(u.den:ℤ)) (2*u.den)

theorem rounding_formula (u : ℚ) :
    round u = (2*u.num+(u.den:ℤ))/((2*u.den:ℕ):ℤ) := by
  have p : (0:ℚ) < u.den := by exact_mod_cast u.den_pos
  rw [round_eq,← Rat.floor_intCast_div_natCast]
  congr 1
  push_cast
  rw [← Rat.den_mul_eq_num]
  field_simp

theorem rounder_bound (h : Sized u k) :
    (rounder k u).out = round u ∧ (rounder k u).columns ≤ scanCap (k+2)+frameCap (k+2) := by
  have hn := h.1
  have hd := h.2
  have y := Int.natAbs_add_le (2*u.num) (u.den:ℤ)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at y
  have x : Fits (2*u.num+(u.den:ℤ)).natAbs (k+2) := by
    rw [Fits,pow_add]
    rw [Fits] at hn hd
    norm_num at y
    omega
  rw [rounding_formula]
  exact ediv_bound x ((Fits.two.mul hd).up (by omega)) (by positivity)

def floorRoot (k : ℕ) (u : ℚ) : Charge ℕ :=
  let z := ediv k u.num u.den
  let w := root (k+1) z.out.toNat
  ⟨w.out.1,z.columns+w.columns+frameCap k⟩

theorem floorRoot_bound (h : Sized u k) :
    (floorRoot k u).out = Nat.sqrt ⌊u⌋₊ ∧
    (floorRoot k u).columns ≤ scanCap k+frameCap k+scanCap k+frameCap k := by
  obtain ⟨e,p⟩ := ediv_bound h.1 h.2 u.den_pos
  rw [← Rat.floor_def'] at e
  have l : Fits ⌊u⌋₊ k := (Digit.of_size h.symm).floor
  obtain ⟨q,g⟩ := root_bound l
  simp only [floorRoot,e,Int.floor_toNat,q,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add p g) _

end ECDLP.Gauss.Quotient.Recursion.Binary
