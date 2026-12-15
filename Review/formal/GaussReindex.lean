import Review.formal.GaussTransform

/-!
# Unimodular reindexing and reduction to the inverse Gram matrix

After this step the covariance in the Gaussian exponent is literally
the inverse of the initial frame Gram matrix. The transformed lattice
has index one, so no sum over cosets and no divisibility test remain.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι} {U : Matrix ι ι ℤ}

def coord (hu : IsUnit U.det) : (ι → ℤ) ≃ (ι → ℤ) where
  toFun := U.mulVec
  invFun := U⁻¹.mulVec
  left_inv x := by rw [mulVec_mulVec, nonsing_inv_mul U hu, one_mulVec]
  right_inv x := by rw [mulVec_mulVec, mul_nonsing_inv U hu, one_mulVec]

def basis (s : Packet ι) (U : Matrix ι ι ℤ) : Packet ι where
  H := (asC U⁻¹)ᵀ * s.H * asC U⁻¹
  a := asR U *ᵥ s.a
  b := (asR U⁻¹)ᵀ *ᵥ s.b
  c := s.c

theorem basis_re (s : Packet ι) (U : Matrix ι ι ℤ) :
    (s.basis U).H.map re = (asR U⁻¹)ᵀ * s.H.map re * asR U⁻¹ := by
  ext i j
  simp [basis,Matrix.mul_apply,asR,asC,Complex.re_sum]

theorem conj_mul (U : Matrix ι ι ℤ) (x : ι → ℂ) :
    conj (asC U *ᵥ x) = asC U *ᵥ conj x := by
  funext i
  simp [asC, Matrix.mulVec, dotProduct]

theorem energy_basis (s : Packet ι) (U : Matrix ι ι ℤ) (z : ι → ℂ) :
    energy (s.basis U).H z = energy s.H (asC U⁻¹ *ᵥ z) := by
  have dot (H : Matrix ι ι ℂ) (w : ι → ℂ) :
      energy H w = (conj w ⬝ᵥ H *ᵥ w).re := by
    simp [energy,dotProduct,Complex.re_sum]
  rw [dot, dot, basis, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, conj_mul]

theorem Valid.basis (hs : s.Valid) (hu : IsUnit U.det) : (s.basis U).Valid := by
  constructor
  · simp only [Packet.basis,transpose_mul,transpose_transpose,hs.1,Matrix.mul_assoc]
  intro z hz
  rw [energy_basis]
  apply hs.2
  intro h
  apply hz
  calc
    z = asC U *ᵥ asC U⁻¹ *ᵥ z := by
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv U hu, map_one, one_mulVec]
    _ = 0 := by rw [h,mulVec_zero]

theorem lattice_mul (U : Matrix ι ι ℤ) (x : ι → ℤ) :
    lattice (U *ᵥ x) = asR U *ᵥ lattice x := by
  funext j
  simp [lattice, asR, mulVec, dotProduct]

theorem cV_mul (U : Matrix ι ι ℤ) (x : ι → ℝ) :
    cV (asR U *ᵥ x) = asC U *ᵥ cV x := by
  funext j
  simp [cV,asR,asC,mulVec,dotProduct]

theorem basis_point (s : Packet ι) (hu : IsUnit U.det) (x : ι → ℤ) :
    asR U⁻¹ *ᵥ (s.basis U).point (U *ᵥ x) = s.point x := by
  rw [point,lattice_mul]
  simp only [basis, ← Matrix.mulVec_sub,mulVec_mulVec, ← map_mul,
    nonsing_inv_mul U hu,map_one,one_mulVec,point]

theorem term_basis (s : Packet ι) (hu : IsUnit U.det) (x : ι → ℤ) :
    (s.basis U).term (U *ᵥ x) = s.term x := by
  let t := s.basis U
  let v := t.point (U *ᵥ x)
  have pt : asR U⁻¹ *ᵥ v = s.point x := basis_point s hu x
  have pc : asC U⁻¹ *ᵥ cV v = cV (s.point x) := by rw [← cV_mul,pt]
  have q : quad t.H (cV v) = quad s.H (cV (s.point x)) := by
    change cV v ⬝ᵥ ((asC U⁻¹)ᵀ * s.H * asC U⁻¹) *ᵥ cV v = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, pc, quad]
  have b : t.b ⬝ᵥ v = s.b ⬝ᵥ s.point x := by
    change ((asR U⁻¹)ᵀ *ᵥ s.b) ⬝ᵥ v = _
    rw [mulVec_transpose, ← dotProduct_mulVec, pt]
  rw [term, q, b]
  rfl

theorem theta_basis (s : Packet ι) (hu : IsUnit U.det) :
    s.theta = (s.basis U).theta := by
  rw [theta,theta, ← (coord hu).tsum_eq (s.basis U).term]
  exact tsum_congr fun x => (term_basis s hu x).symm

def result (s : Packet ι) (F : Frame ι) (l : List (Move ι)) : Packet ι :=
  (s.transform l).2.basis (F.walk l).pᵀ

theorem reduce (hs : s.Valid) {F : Frame ι} (hi : F.Isotropic) (hp : F.Primitive)
    {B : ℕ} (hb : F.Bounded B) :
    ∃ l : List (Move ι),
      l.length ≤ Frame.maxMoves (Fintype.card ι) B ∧
      (∀ m ∈ l, Move.Small (Frame.maxShear (Fintype.card ι) B) m) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
      (s.transform l).1 ≠ 0 ∧ (s.result F l).Valid ∧
      s.theta = (s.transform l).1 * (s.result F l).theta ∧
      (s.result F l).H.map re = (gram s.H F)⁻¹ := by
  obtain ⟨l,ll,sl,q,u,k,g⟩ := dual hs hi hp hb
  let P := (F.walk l).p
  have ut : IsUnit (Pᵀ).det := by rw [det_transpose]; exact u
  refine ⟨l,ll,sl,q,u,k.nonzero,k.valid.basis ut,
    k.exact_sum.trans (congrArg _ (theta_basis _ ut)),?_⟩
  have inv : (asR P)ᵀ * asR (Pᵀ)⁻¹ = 1 := by
    rw [show (asR P)ᵀ = asR Pᵀ by rw [asR,RingHom.mapMatrix_apply,
       RingHom.mapMatrix_apply,transpose_map], ← map_mul,mul_nonsing_inv _ ut,map_one]
  have inv' := congrArg transpose inv
  rw [transpose_mul,transpose_transpose,transpose_one] at inv'
  rw [result, basis_re, g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv', one_mul,
    Matrix.mul_assoc, inv, mul_one]

end ECDLP.Gauss.Packet

