import Review.formal.Polar
import Review.formal.Quadratic
import Review.formal.SingleLabel

/-!
# Small rational representatives for every frequency

Reduce the doubled cross coefficient modulo the histogram length BEFORE
multiplying by two for the matrix convention. Consequently the matrix
entries are in [0,2) and the linear and constant entries in [0,1).
-/
namespace ECDLP.Polar
set_option autoImplicit false
open Complex Matrix Finset
open scoped Real

variable {D : Type} [DecidableEq D] (F : (D → ℤ) → ℤ) (T : ℕ)

def packet : Quadratic D where
  A := Matrix.of fun i j => (2:ℚ) * (matrix F i j % (T:ℤ) : ℤ) / T
  b i := (vector F i % (T:ℤ) : ℤ) / (T:ℚ)
  c := (2*F 0 % (T:ℤ) : ℤ) / (T:ℚ)
  symm := by
    ext i j : 1
    simp only [transpose_apply,of_apply,matrix,symm F (axis j) (axis i)]

theorem small {T : ℕ} (p : 0 < T) :
    (∀ i j, 0 ≤ (packet F T).A i j ∧ (packet F T).A i j < 2) ∧
    (∀ i, 0 ≤ (packet F T).b i ∧ (packet F T).b i < 1) ∧
    0 ≤ (packet F T).c ∧ (packet F T).c < 1 := by
  have e (z : ℤ) : (0:ℚ) ≤ (z % (T:ℤ) : ℤ) ∧ ((z % (T:ℤ) : ℤ):ℚ) < T :=
    ⟨by exact_mod_cast Int.emod_nonneg z (by omega : (T:ℤ) ≠ 0),
     by exact_mod_cast Int.emod_lt_of_pos z (by omega : 0 < (T:ℤ))⟩
  have d (z : ℤ) := div_nonneg (e z).1 (by positivity : (0:ℚ) ≤ T)
  have l (z : ℤ) := (div_lt_one (by positivity : (0:ℚ) < T)).mpr (e z).2
  refine ⟨fun i j => ?_,fun i => ⟨d _,l _⟩,d _,l _⟩
  simp only [packet,of_apply,mul_div_assoc]
  exact ⟨mul_nonneg (by norm_num) (d _),by simpa using mul_lt_mul_of_pos_left (l (matrix F i j)) (by norm_num : (0:ℚ)<2)⟩

variable [Fintype D]

def residue (y : D → ℤ) : ℤ :=
  ∑ i, y i * (∑ j, (matrix F i j % (T:ℤ)) * y j) +
  (∑ i, (vector F i % (T:ℤ)) * y i) + (2*F 0 % (T:ℤ))

theorem reduce (q : Quad F) (y : D → ℤ) :
    residue F T y ≡ 2*F y [ZMOD T] := by
  have sum {f g : D → ℤ} (h : ∀ i, f i ≡ g i [ZMOD T]) :
      (∑ i, f i) ≡ (∑ i, g i) [ZMOD T] := by
    rw [Int.modEq_iff_dvd,←sum_sub_distrib]
    exact dvd_sum (fun i _ => (h i).dvd)
  rw [←twice F q y]
  exact ((sum fun i => (sum (fun j =>
    (Int.mod_modEq _ _).mul_right (y j))).mul_left (y i)).add
      (sum fun i => (Int.mod_modEq _ _).mul_right (y i))).add (Int.mod_modEq _ _)

theorem evaluate {T : ℕ} (_p : 0 < T) (y : D → ℤ) :
    (packet F T).eval (Gauss.Packet.lattice y) = (residue F T y:ℝ)/T := by
  simp only [Quadratic.eval,Quadratic.mat,Quadratic.lin,packet,Gauss.Packet.lattice,
    dotProduct,mulVec,map_apply,of_apply,residue]
  push_cast
  rw [add_div,add_div,sum_div,sum_div]
  congr 2
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum,sum_div,sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  · rw [sum_div]
    exact sum_congr rfl fun i _ => by ring

theorem character {T : ℕ} (p : 0 < T) (q : Quad F) (y : D → ℤ) :
    (packet F T).twist y = Complex.exp ((2*F y:ℂ)/T * (2*π*I)) := by
  obtain ⟨k,h⟩ := (reduce F T q y).dvd
  have e : (2:ℂ)*F y - residue F T y = (T:ℂ)*k := by exact_mod_cast h
  have nz : (T:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have u : ((2:ℂ)*F y)/T = (residue F T y:ℂ)/T + k := by
    rw [div_add' _ _ _ nz]
    congr 1
    linear_combination e
  rw [Quadratic.twist,evaluate _ p,ofReal_div,ofReal_intCast,ofReal_natCast,u,
    add_mul,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,mul_comm]

def twisted (j a : ℕ) (y : D → ℤ) := (a:ℤ)*(F y-(j:ℤ))

def phase (j a : ℕ) := packet (twisted F j a) T

theorem fourier (q : Quad F) (p : 0 < T) (j a : ℕ) (S : Finset (D → ℤ))
    (A : (D → ℤ) → ℕ) (agr : ∀ y ∈ S, F y = A y) :
    (∑ y ∈ S, (phase F T j a).twist y) =
      Histogram.inner S (Deform.phaseIndex A) (2*(j:ℤ)) T a := by
  have quad : Quad (twisted F j a) := (q.sub (Aff.const _).quad).left _
  apply sum_congr rfl
  intro y hy
  rw [phase,character _ p quad,Histogram.phase,Deform.phaseIndex,twisted,agr y hy]
  push_cast
  ring

end ECDLP.Polar
