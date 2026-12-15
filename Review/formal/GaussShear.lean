import Review.formal.GaussTheta

/-!
# Integral shears with the characteristic correction

The diagonal term is needed even when the original center vanishes.
An incorrect shear without this correction can change the sign at every
odd lattice point in dimension one.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix ComplexConjugate Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι} {K : Matrix ι ι ℤ}

private theorem parity (z : ℤ) : ∃ m : ℤ, z - z*z = 2*m := by
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · let q := z/2
    have e : z = 2*q := by unfold q; omega
    refine ⟨q-2*q*q,?_⟩
    rw [e]
    ring
  · let q := z/2
    have e : z = 2*q+1 := by unfold q; omega
    refine ⟨-q-2*q*q,?_⟩
    rw [e]
    ring

omit [Fintype ι] in
private theorem parity_sum (hk : Kᵀ=K) (x : ι → ℤ) (t : Finset ι) :
    ∃ m : ℤ, (∑ i ∈ t, K i i * x i) -
      (∑ i ∈ t, ∑ j ∈ t, x i * K i j * x j) = 2*m := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := parity (x i)
    refine ⟨m+K i i*n - ∑ j ∈ t, x i * K i j * x j,?_⟩
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib]
    have aux : (∑ j ∈ t, x j * K j i * x i) = ∑ j ∈ t, x i * K i j * x j := by
      apply Finset.sum_congr rfl
      intro j _
      have e : K j i = K i j := congrArg (fun M : Matrix ι ι ℤ => M i j) hk
      rw [e]
      ring
    rw [aux]
    linear_combination hm + K i i * hn

theorem even_difference (hk : Kᵀ = K) (x : ι → ℤ) :
    ∃ m : ℤ, (fun i => K i i) ⬝ᵥ x - x ⬝ᵥ K *ᵥ x = 2*m := by
  obtain ⟨m,hm⟩ := parity_sum hk x Finset.univ
  exact ⟨m,by simpa only [dotProduct,mulVec,Finset.mul_sum,mul_assoc] using hm⟩

def diagR (K : Matrix ι ι ℤ) := fun i => (K i i : ℝ)
def halfdiag (K : Matrix ι ι ℤ) : ι → ℝ := (2:ℝ)⁻¹ • diagR K

def twist (s : Packet ι) (K : Matrix ι ι ℤ) : Packet ι where
  H := Metric.shear s.H K
  a := s.a
  b := s.b - asR K *ᵥ s.a + halfdiag K
  c := s.c + halfdiag K ⬝ᵥ s.a - (s.a ⬝ᵥ asR K *ᵥ s.a)/2

theorem Valid.twist (hs : s.Valid) (hk : Kᵀ = K) : (s.twist K).Valid :=
  ⟨shear_symm hs.1 hk, hs.2.shear hs.1 hk⟩

theorem quad_shear (H : Matrix ι ι ℂ) (K : Matrix ι ι ℤ) (x : ι → ℝ) :
    quad (Metric.shear H K) (cV x) = quad H (cV x) + I*((x ⬝ᵥ asR K *ᵥ x : ℝ):ℂ) := by
  rw [quad, Metric.shear, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul, quad]
  simp [cV, asC, asR, dotProduct, mulVec]

theorem integral_turns (s : Packet ι) (hk : Kᵀ = K) (x : ι → ℤ) :
    ∃ m : ℤ, (s.twist K).b ⬝ᵥ s.point x + (s.twist K).c -
      (s.point x ⬝ᵥ asR K *ᵥ s.point x)/2 =
      s.b ⬝ᵥ s.point x + s.c + (m:ℝ) := by
  obtain ⟨m,hm⟩ := even_difference hk x
  have he : diagR K ⬝ᵥ lattice x - lattice x ⬝ᵥ asR K *ᵥ lattice x = 2*(m:ℝ) := by
    simpa [diagR,lattice,asR,dotProduct,mulVec] using congrArg (fun z : ℤ => (z:ℝ)) hm
  have ksym : (asR K)ᵀ = asR K := by
    rw [asR, RingHom.mapMatrix_apply, ← transpose_map, hk]
  have mix : s.a ⬝ᵥ asR K *ᵥ lattice x = lattice x ⬝ᵥ asR K *ᵥ s.a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ksym, dotProduct_comm]
  refine ⟨m,?_⟩
  simp only [twist, point, halfdiag, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, smul_eq_mul, mix]
  rw [dotProduct_comm (asR K *ᵥ s.a) (lattice x), dotProduct_comm (asR K *ᵥ s.a) s.a]
  linarith

theorem term_twist (s : Packet ι) (hk : Kᵀ = K) (x : ι → ℤ) :
    (s.twist K).term x = s.term x := by
  obtain ⟨m,hm⟩ := integral_turns s hk x
  have eq : (s.twist K).b ⬝ᵥ s.point x + (s.twist K).c =
      s.b ⬝ᵥ s.point x + s.c + (m:ℝ) + (s.point x ⬝ᵥ asR K *ᵥ s.point x)/2 :=
    sub_eq_iff_eq_add.mp hm
  have pt : (s.twist K).point x = s.point x := rfl
  rw [term, pt, show (s.twist K).H = Metric.shear s.H K from rfl,
      quad_shear, eq, term]
  conv_rhs => rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I m,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem theta_twist (s : Packet ι) (hk : Kᵀ = K) :
    s.theta = (s.twist K).theta :=
  tsum_congr fun x => (term_twist s hk x).symm

end ECDLP.Gauss.Packet

