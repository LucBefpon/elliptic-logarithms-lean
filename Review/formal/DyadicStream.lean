import Review.formal.NumericalGuard

/-!
# A depth-first integer stream over a finite product
Only one-dimensional sets may be materialized. The output is a rational
with known dyadic denominator. Every summand is rounded before addition.
-/
namespace ECDLP.Numerics.Stream
set_option autoImplicit false
open DLog.Precision Finset Complex

variable {α : Type} {d : ℕ}

def sum : (d : ℕ) → (Fin d → Finset α) → ((Fin d → α) → ℤ) → ℤ
  | 0, _, f => f Fin.elim0
  | d+1, s, f => ∑ i ∈ s 0, sum d (Fin.tail s) (fun x => f (Fin.cons i x))

theorem sum_eq (s : Fin d → Finset α) (f : (Fin d → α) → ℤ) :
    sum d s f = ∑ x ∈ Fintype.piFinset s, f x := by
  induction d with
  | zero =>
    rw [sum,Fintype.piFinset_of_isEmpty,Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ d ih =>
    rw [sum]
    simp_rw [ih]
    rw [←sum_product']
    refine sum_bij' (fun y _ => Fin.cons y.1 y.2) (fun x _ => (x 0,Fin.tail x))
      ?_ ?_ ?_ (fun x _ => Fin.cons_self_tail x) (fun _ _ => rfl)
    · intro y hy
      obtain ⟨i,k⟩ := mem_product.mp hy
      rw [Fintype.mem_piFinset] at k ⊢
      intro j
      cases j using Fin.cases with
      | zero => simpa using i
      | succ j => simpa [Fin.tail] using k j
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      exact mem_product.mpr ⟨hx 0,Fintype.mem_piFinset.mpr fun i => hx i.succ⟩
    · intro y _
      simp

def pack (n : ℕ) (x : ℚ) : ℤ := ⌊x*(2:ℚ)^n⌋

def out (s : Fin d → Finset α) (n : ℕ) (f : (Fin d → α) → ℚ) : ℚ :=
  (sum d s (fun x => pack n (f x)) : ℚ) / (2:ℚ)^n

theorem pack_eq (n : ℕ) (x : ℚ) : pack n x = numerator n (x:ℝ) := by
  rw [pack,numerator,←Rat.floor_cast (α:=ℝ)]
  push_cast
  rfl

theorem pack_error (n : ℕ) (x : ℚ) :
    |(x:ℝ) - (pack n x:ℝ)/(2:ℝ)^n| ≤ eps n := by
  rw [pack_eq]
  exact (numerator_error n _).le

theorem sum_error {ι : Type} (S : Finset ι) {t k n : ℕ} (f g : ι → ℝ)
    (hc : S.card ≤ 2^k) (e : ∀ i ∈ S, |f i - g i| ≤ eps t) (h : k+n ≤ t) :
    |(∑ i ∈ S, f i) - ∑ i ∈ S, g i| ≤ eps n := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have u : (S.card:ℝ) ≤ 2^k := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right u (eps_pos _).le).trans (scale_eps_le h)

theorem out_error {s : Fin d → Finset α} {n k : ℕ}
    (hc : (Fintype.piFinset s).card ≤ 2^k)
    (f : (Fin d → α) → ℝ) (g : (Fin d → α) → ℚ)
    (e : ∀ i ∈ Fintype.piFinset s, |f i - g i| ≤ eps (k+n+1)) :
    |(∑ i ∈ Fintype.piFinset s, f i) - (out s (k+n+1) g:ℝ)| ≤ eps n := by
  rw [out,sum_eq]
  push_cast
  rw [sum_div]
  refine sum_error _ _ _ hc (t:=k+n) ?_ le_rfl
  intro i hi
  exact (abs_sub_le _ (g i:ℝ) _).trans ((add_le_add (e i hi)
    (pack_error _ (g i))).trans_eq (half_eps _))

theorem power {a m : ℕ} (h : a ≤ m^d) : a ≤ 2^(d*Parameters.bits m) := by
  rw [mul_comm, pow_mul]
  exact h.trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans (Parameters.floor _)) _)

theorem pi_size (s : Fin d → Finset α) {m : ℕ} (h : ∀ i, (s i).card ≤ m) :
    (Fintype.piFinset s).card ≤ 2^(d*Parameters.bits m) := by
  apply power
  rw [Fintype.card_piFinset]
  exact (prod_le_prod (fun i _ => h i)).trans (by simp)

end ECDLP.Numerics.Stream
