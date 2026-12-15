import Review.formal.GaussMeasuredBuild

/-!
# Remainder divisions and register sizes in extended Euclid

Both initial unit vectors use the same remainder trace. Every two
divisions cut its first positive argument at least in half. The weighted
absolute-value invariant also controls the last update when the next
remainder is zero. No assumption about the order of the arguments is made.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Euclid

variable {a b A B k : ℕ} {s t : ℤ}

def steps (a b : ℕ) : ℕ :=
  if h : a = 0 then 0 else 1 + steps (b%a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem half (z : 0 < a) (p : a < b) : 2*(b%a) ≤ b := by
  have l := Nat.mod_lt b z
  by_cases h : 2*a ≤ b
  · omega
  rw [Nat.mod_eq_sub_mod p.le,Nat.mod_eq_of_lt (by omega : b-a < a)]
  omega

theorem steps_le (h : Fits a k) (b : ℕ) : steps a b ≤ 2*k+2 := by
  induction k generalizing a b with
  | zero =>
    have u : a ≤ 1 := h
    interval_cases a
    · rw [steps,dite_eq_left rfl]; omega
    · rw [steps,dite_eq_right (by decide : (1:ℕ) ≠ 0),Nat.mod_one,steps,dite_eq_left rfl]; omega
  | succ k ih =>
    by_cases p : a = 0
    · rw [p,steps,dite_eq_left rfl]; omega
    rw [steps,dite_eq_right p]
    by_cases q : b%a = 0
    · rw [q,steps,dite_eq_left rfl]
      omega
    have m := half (Nat.pos_of_ne_zero q) (Nat.mod_lt b (Nat.pos_of_ne_zero p))
    rw [Fits,pow_succ] at h
    have z := ih (a:=a%(b%a)) (by unfold Fits; omega) (b%a)
    rw [steps,dite_eq_right q]
    omega

structure Safe (a b : ℕ) (s t : ℤ) (A : ℕ) : Prop where
  r : a ≤ A
  prev : b ≤ A
  coeff : s.natAbs ≤ A
  old : t.natAbs ≤ A
  bound : b*s.natAbs + a*t.natAbs ≤ A

theorem Safe.step (h : Safe a b s t A) (p : a ≠ 0) :
    Safe (b%a) a (t - (b/a:ℕ)*s) s A := by
  have w := (euclid_potential a b s t).trans h.bound
  exact ⟨(Nat.mod_le _ _).trans h.prev,h.r,
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero p)).trans ((Nat.le_add_right _ _).trans w),
    h.coeff,w⟩

theorem Safe.scratch (h : Safe a b s t A) :
    b/a ≤ A ∧ ((b/a:ℕ)*s).natAbs ≤ A*A ∧ (t-(b/a:ℕ)*s).natAbs ≤ A+A*A := by
  have x := (Nat.div_le_self b a).trans h.prev
  have y : ((b/a:ℕ)*s).natAbs ≤ A*A := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul x h.coeff
  exact ⟨x,y,(Int.natAbs_sub_le _ _).trans (Nat.add_le_add h.old y)⟩

inductive Row (x y : ℕ) (u v : ℤ) : ℕ → ℕ → ℤ → ℤ → Prop where
  | start : Row x y u v x y u v
  | divide {a b : ℕ} {s t : ℤ} (h : Row x y u v a b s t) (p : a ≠ 0) :
    Row x y u v (b%a) a (t - (b/a:ℕ)*s) s

theorem Row.all {x y : ℕ} {u v : ℤ} (r : Row x y u v a b s t) (h : Safe x y u v A) :
    Safe a b s t A := by
  induction r with
  | start => exact h
  | divide _ p ih => exact ih.step p

theorem registers {x y : ℕ} (hx : Fits x k) (hy : Fits y k)
    (r : Row x y 1 0 a b s t ∨ Row x y 0 1 a b s t) : Safe a b s t (2^k) := by
  rcases r with r|r
  · exact r.all ⟨hx,hy,by rw [Int.natAbs_one]; exact Nat.two_pow_pos k,by simp,by simpa [Fits] using hy⟩
  · exact r.all ⟨hx,hy,by simp,by rw [Int.natAbs_one]; exact Nat.two_pow_pos k,by simpa [Fits] using hx⟩

end ECDLP.Gauss.Quotient.Recursion.Euclid
