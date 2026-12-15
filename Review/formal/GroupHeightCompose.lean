import Review.formal.GroupHeightMap

/-!
Multiplicativity of the degree of a composite via homogeneous substitution.
The polynomial vectors may have a zero coordinate.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial
variable {K : Type*} [Field K] {ι : Type*}

def homogeneous (U : ι → K[X]) (d : ℕ) (x : Fin 2 → K) : ι → K :=
  fun i => ∑ j ∈ Finset.range (d+1), (U i).coeff j * (x 0^j * x 1^(d-j))

def substitute (U : ι → K[X]) (d : ℕ) (V : Fin 2 → K[X]) : ι → K[X] :=
  fun i => ∑ j ∈ Finset.range (d+1), C ((U i).coeff j) * (V 0^j * V 1^(d-j))

lemma substitute_eval (U : ι → K[X]) (d : ℕ) (V : Fin 2 → K[X]) (x : K) :
    atX (substitute U d V) x = homogeneous U d (atX V x) := by
  ext i
  simp [atX, substitute, homogeneous, eval_finsetSum]

variable {U : ι → K[X]} {V : Fin 2 → K[X]} {d e : ℕ}

lemma homogeneous_affine (h : Height U d) (a x : K) :
    homogeneous U d (a • ![x,1]) = (a^d) • atX U x := by
  ext i
  simp only [homogeneous, atX, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (h.bound i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have jd := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow, show a^d = a^j * a^(d-j) by rw [← pow_add, Nat.add_sub_of_le jd]]
  ring

lemma homogeneous_infty (U : ι → K[X]) (d : ℕ) (a : K) :
    homogeneous U d ![a,0] = (a^d) • lead U d := by
  ext i
  unfold homogeneous
  rw [Finset.sum_eq_single d]
  · simp [lead, mul_comm]
  · intro j hj ne
    have lt : 0 < d-j := by
      have := Finset.mem_range.mp hj
      omega
    simp [zero_pow lt.ne']
  · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))

lemma Height.homogeneous_nz (h : Height U d) {x : Fin 2 → K} (nz : x ≠ 0) :
    homogeneous U d x ≠ 0 := by
  by_cases hv : x 1 = 0
  · have a : x 0 ≠ 0 := by
      intro hx
      apply nz
      ext i
      fin_cases i
      · exact hx
      · exact hv
    have eq : x = ![x 0, 0] := by ext i; fin_cases i; rfl; exact hv
    rw [eq, homogeneous_infty]
    exact smul_ne_zero (pow_ne_zero d a) h.leading
  · have eq : x = x 1 • ![x 0 / x 1, 1] := by
      ext i
      fin_cases i <;> simp [mul_div_cancel₀ _ hv]
    rw [eq, homogeneous_affine h]
    exact smul_ne_zero (pow_ne_zero d hv) (h.finite _)

lemma Height.composite (h : Height U d) (k : Height V e) :
    Height (substitute U d V) (d*e) := by
  apply of_top (a := homogeneous U d (lead V e)) _ (h.homogeneous_nz k.leading)
  · intro x
    change atX (substitute U d V) x ≠ 0
    rw [substitute_eval]
    exact h.homogeneous_nz (k.finite x)
  · intro i
    apply Top.sum
    intro j hj
    have jd := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have t := (((k.top 0).pow j).mul ((k.top 1).pow (d-j))).cmul ((U i).coeff j)
    rw [← Nat.add_mul, Nat.add_sub_of_le jd] at t
    exact t

end ECDLP.GroupReduction.Trace
