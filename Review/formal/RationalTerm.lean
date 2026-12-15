import Review.formal.NumericalGuard

/-!
# One term of a transformed packet
The real quadratic is nonnegative. The imaginary quadratic enters the
phase with coefficient −1/2. Both evaluations are exact over ℚ.
-/
namespace ECDLP.Gauss.QPacket
set_option autoImplicit false
open ECDLP.Numerics DLog.RationalInput DLog.Exponentials DLog.Precision
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix Real

variable {d : ℕ} (p : QPacket (Fin d)) (x : Fin d → ℤ)

def offset := fun i => (x i:ℚ) - p.a i
def widthSq := p.offset x ⬝ᵥ p.H.map Prod.fst *ᵥ p.offset x
def angle := p.b ⬝ᵥ p.offset x + p.c - (p.offset x ⬝ᵥ p.H.map Prod.snd *ᵥ p.offset x)/2

theorem width_eq : (p.widthSq x:ℝ) =
    p.val.point x ⬝ᵥ p.val.H.map re *ᵥ p.val.point x := by
  simp [widthSq,offset,Packet.point,Packet.lattice,val,value,mulVec,dotProduct]

theorem angle_eq : (p.angle x:ℝ) =
    p.val.b ⬝ᵥ p.val.point x + p.val.c -
    (p.val.point x ⬝ᵥ p.val.H.map im *ᵥ p.val.point x)/2 := by
  simp [angle,offset,Packet.point,Packet.lattice,val,value,mulVec,dotProduct]

theorem width_nonneg (h : p.val.Valid) : 0 ≤ p.widthSq x := by
  obtain ⟨δ,hd,e⟩ := Packet.lower_bound h
  apply (Rat.cast_nonneg (K:=ℝ)).mp
  rw [width_eq]
  exact (mul_nonneg hd.le (sq_nonneg _)).trans (e _)

theorem split_quad (H : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ) :
    quad H (cV v) =
    (↑(v ⬝ᵥ H.map re *ᵥ v):ℂ) + ↑(v ⬝ᵥ H.map im *ᵥ v)*I := by
  apply Complex.ext
  · simp [Packet.real_quad]
  · have e : imV (H *ᵥ cV v) = H.map im *ᵥ v := by simp [Metric.im_mul]
    rw [←e]
    simp [quad,cV,dotProduct,imV]

theorem term_formula :
    p.val.term x = (Real.exp (-π*(p.widthSq x:ℝ)):ℂ) *
      Complex.exp (2*π*I*(p.angle x:ℂ)) := by
  rw [Packet.term,Complex.ofReal_exp,←Complex.exp_add,split_quad,width_eq,
    ←ofReal_ratCast,angle_eq]
  congr 1
  push_cast
  ring

theorem term_le (h : p.val.Valid) : ‖p.val.term x‖ ≤ 1 := by
  rw [Packet.norm_term,←width_eq,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (by exact_mod_cast p.width_nonneg x h)

/-- The same exponent arguments can be reused for both components. -/
def approximate (n : ℕ) : Pair :=
  mul (gaussian (p.widthSq x) (n+2),0) (unitRoot (p.angle x) (n+2))

theorem rational_real (q : ℚ) : value (q,0) = (q:ℂ) := by
  apply Complex.ext <;> simp [value]

theorem term_error (h : p.val.Valid) (n : ℕ) :
    ‖p.val.term x - value (p.approximate x n)‖ ≤ eps n := by
  rw [term_formula,approximate,value_mul,rational_real]
  have pos := p.width_nonneg x h
  refine small_product ?_ (phase_norm _).le (gaussian_complex_error pos _) ?_
  · rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by exact_mod_cast pos)
  · rw [norm_sub_rev];exact unitRoot_error _ _

end ECDLP.Gauss.QPacket
