import Review.formal.LiftMeasure

/-!
# Degree of the deformation and height of the integral extension lift

The coefficient estimates include addition of the entire candidate box.
They use the logarithm of its cardinality, with no degree surcharge per
candidate.
-/
namespace ECDLP.Clear
open Finset Polynomial
set_option autoImplicit false
noncomputable section

def degreeCost (R : Type) [CommRing R] : Measure R[X] where
  P n x := x.natDegree ≤ n
  up a h := a.trans h
  one := by simp
  lit k := by simp
  neg a := by rw [natDegree_neg];exact a
  add a b := (natDegree_add_le _ _).trans ((max_le a b).trans (Nat.le_succ _))
  mul a b := (natDegree_mul_le.trans (Nat.add_le_add a b)).trans (by omega)

structure Slim (n : ℕ) (p : ℤ[X]) : Prop where
  deg : p.natDegree ≤ n
  bound : ∀ j, |p.coeff j| ≤ (2:ℤ)^n

namespace Slim
variable {n m : ℕ} {x y : ℤ[X]}

theorem up (a : Slim n x) (h : n ≤ m) : Slim m x :=
  ⟨a.deg.trans h,fun j => (a.bound j).trans (by gcongr; omega)⟩

theorem one : Slim 0 1 := by
  constructor
  · simp
  · intro j
    rw [coeff_one]
    split <;> simp

theorem lit (k : Fin 5) : Slim 2 (k.val : ℤ[X]) := by
  constructor
  · simp
  · intro j
    rw [coeff_natCast_ite]
    split
    · rw [abs_of_nonneg (by positivity)]
      have := k.isLt;omega
    · norm_num

theorem neg (a : Slim n x) : Slim n (-x) :=
  ⟨by rw [natDegree_neg];exact a.deg,fun j => by rw [coeff_neg,abs_neg];exact a.bound j⟩

theorem add (a : Slim n x) (b : Slim n y) : Slim (n+1) (x+y) := by
  refine ⟨(natDegree_add_le _ _).trans ((max_le a.deg b.deg).trans (Nat.le_succ _)),?_⟩
  intro j
  rw [coeff_add,pow_succ,mul_two]
  exact (abs_add_le ..).trans (add_le_add (a.bound j) (b.bound j))

theorem sum_abs {J : Type} {s : Finset J} (f : J → ℤ) (h : ∀ i ∈ s, |f i| ≤ (2:ℤ)^m)
    (len : s.card ≤ 2^n) : |∑ i ∈ s, f i| ≤ (2:ℤ)^(n+m) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul s _ _ h).trans ?_)
  rw [nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)

theorem mul (a : Slim n x) (b : Slim m y) : Slim (2*n+m) (x*y) := by
  refine ⟨(natDegree_mul_le.trans (Nat.add_le_add a.deg b.deg)).trans (by omega),?_⟩
  intro j
  have u : x.natDegree + 1 ≤ 2^n :=
    Nat.le_trans (Nat.succ_le_succ a.deg) Nat.lt_two_pow_self
  rw [x.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_mul,finsetSum_coeff,show 2*n+m=n+(n+m) by omega]
  apply sum_abs _ _ (by rwa [card_range])
  intro i _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',abs_mul,pow_add]
  apply mul_le_mul (a.bound i) _ (abs_nonneg _) (by positivity)
  split
  · exact b.bound _
  · simp

def chip : Measure ℤ[X] where
  P := Slim
  up := up
  one := one
  lit := lit
  neg := neg
  add := add
  mul := mul

theorem sum {J : Type} {s : Finset J} {f : J → ℤ[X]} (h : ∀ j ∈ s, Slim m (f j))
    (len : s.card ≤ 2^n) : Slim (n+m) (∑ j ∈ s, f j) := by
  refine ⟨(natDegree_sum_le_of_forall_le _ _ fun j hj => (h j hj).deg).trans
    (Nat.le_add_left _ _),?_⟩
  intro k
  rw [finsetSum_coeff]
  exact sum_abs _ (fun j hj => (h j hj).bound k) len

end Slim

variable {I R Y : Type} [CommRing R] [Fintype I] [DecidableEq I]
  {Q : Y → Form (Key I)} {B c n : ℕ}

def bundle (s : Finset Y) (E : Key I → R) (P : Y → Form (Key I)) :=
  ∑ y ∈ s, Key.reduced E (P y)

theorem small_lift {s : Finset Y} (card : s.card ≤ 2^c) (mass : ∀ y, (Q y).mass ≤ B)
    {E : Key I → ℤ[X]} (h : ∀ i, Slim n (E i)) :
    Slim (c+Measure.rate n (Fintype.card I)*B) (bundle s E Q) :=
  Slim.sum (fun y _ => Slim.chip.reduce h _ (mass y)) card

theorem low_path {s : Finset Y} (mass : ∀ y, (Q y).mass ≤ B)
    {E : Key I → R[X]} (h : ∀ i, (E i).natDegree ≤ n) :
    (bundle s E Q).natDegree ≤ Measure.rate n (Fintype.card I)*B :=
  natDegree_sum_le_of_forall_le _ _ fun y _ => (degreeCost R).reduce h _ (mass y)

theorem map_bundle {T : Type} [CommRing T] (f : R →+* T)
    (s : Finset Y) (E : Key I → R) (Q : Y → Form (Key I)) :
    f (bundle s E Q) = bundle s (f ∘ E) Q := by
  simp only [bundle,map_sum,Key.map_reduced]

end
end ECDLP.Clear
