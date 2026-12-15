import Review.formal.GroupGeneric

/-!
Coordinate rationality on the cofinite filter. The usual field expressions
and equality branches preserve it. No function-field extension is needed.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter
variable {K : Type*} [Field K] {W : Affine K}

def RatCoord (f : W.Point → K) : Prop :=
  ∃ A B D : K[X], D ≠ 0 ∧ ∀ᶠ P : W.Point in cofinite,
    f P * D.eval (abscissa P) = A.eval (abscissa P) + B.eval (abscissa P) * ordinate P

namespace RatCoord
variable {f g : W.Point → K}

lemma congr (hf : RatCoord f) (e : ∀ᶠ P in cofinite, f P = g P) : RatCoord g := by
  obtain ⟨A,B,D,nd,a⟩ := hf
  refine ⟨A,B,D,nd,?_⟩
  filter_upwards [a,e] with P hp eq
  rw [← eq, hp]

lemma const (a : K) : RatCoord (W:=W) (fun _ => a) :=
  ⟨C a,0,1,one_ne_zero,by simp⟩

lemma x : RatCoord (W:=W) abscissa := ⟨X,0,1,one_ne_zero,by simp⟩
lemma y : RatCoord (W:=W) ordinate := ⟨0,1,1,one_ne_zero,by simp⟩

lemma neg (hf : RatCoord f) : RatCoord fun P => -f P := by
  obtain ⟨A,B,D,nd,a⟩ := hf
  refine ⟨-A,-B,D,nd,?_⟩
  filter_upwards [a] with P h
  rw [neg_mul, h, eval_neg, eval_neg]
  ring

lemma add (hf : RatCoord f) (hg : RatCoord g) : RatCoord fun P => f P + g P := by
  obtain ⟨A,B,D,nd,a⟩ := hf
  obtain ⟨E,F,L,nl,b⟩ := hg
  refine ⟨A*L+E*D,B*L+F*D,D*L,mul_ne_zero nd nl,?_⟩
  filter_upwards [a,b] with P ha hb
  simp only [eval_mul, eval_add]
  linear_combination L.eval (abscissa P) * ha + D.eval (abscissa P) * hb

lemma sub (hf : RatCoord f) (hg : RatCoord g) : RatCoord fun P => f P - g P := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : RatCoord f) (hg : RatCoord g) : RatCoord fun P => f P * g P := by
  obtain ⟨A,B,D,nd,a⟩ := hf
  obtain ⟨E,F,L,nl,b⟩ := hg
  refine ⟨A*E+B*F*cub W,A*F+B*E-B*F*lin W,D*L,mul_ne_zero nd nl,?_⟩
  filter_upwards [a,b,generic_equation (W:=W)] with P ha hb eq
  simp only [eval_mul, eval_add, eval_sub]
  rw [mul_mul_mul_comm (f P) (g P), ha, hb, ← eq]
  ring

lemma pow (hf : RatCoord f) (n : ℕ) : RatCoord fun P => f P ^ n := by
  induction n with
  | zero => simpa using (const (W:=W) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma dichotomy (hf : RatCoord f) :
    (∀ᶠ P in cofinite, f P = 0) ∨ (∀ᶠ P in cofinite, f P ≠ 0) := by
  obtain ⟨A,B,D,nd,a⟩ := hf
  by_cases nz : A ≠ 0 ∨ B ≠ 0
  · right
    filter_upwards [a, generic_numerator W nz] with P hp h
    exact left_ne_zero_of_mul (hp ▸ h : f P * D.eval (abscissa P) ≠ 0)
  · left
    push Not at nz
    filter_upwards [a, generic_nonzero W nd] with P hp h
    rw [nz.1, nz.2, eval_zero, zero_mul, zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_right h

lemma inv (hf : RatCoord f) : RatCoord fun P => (f P)⁻¹ := by
  rcases hf.dichotomy with hz|hn
  · apply (const 0).congr
    filter_upwards [hz] with P hp
    simp [hp]
  obtain ⟨A,B,D,nd,a⟩ := hf
  by_cases nz : A ≠ 0 ∨ B ≠ 0
  swap
  · push Not at nz
    apply (const 0).congr
    filter_upwards [a, generic_nonzero W nd] with P hp hd
    rw [nz.1, nz.2, eval_zero, zero_mul, zero_add] at hp
    simp [(mul_eq_zero.mp hp).resolve_right hd]
  refine ⟨D*(A-B*lin W),-(D*B),norm W A B,norm_ne_zero W nz,?_⟩
  filter_upwards [a, hn, norm_eval W A B] with P hp nf eq
  rw [eq, ← hp, ← mul_assoc, inv_mul_cancel_left₀ nf]
  simp only [eval_mul, eval_sub, eval_neg]
  ring

lemma div (hf : RatCoord f) (hg : RatCoord g) : RatCoord fun P => f P / g P := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

lemma branch [DecidableEq K] {s t : W.Point → K}
    (hf : RatCoord f) (hg : RatCoord g) (hs : RatCoord s) (ht : RatCoord t) :
    RatCoord fun P => if f P = g P then s P else t P := by
  rcases (hf.sub hg).dichotomy with eq|ne
  · apply hs.congr
    filter_upwards [eq] with P e
    rw [ite_eq_left (sub_eq_zero.mp e)]
  · apply ht.congr
    filter_upwards [ne] with P e
    rw [ite_eq_right (mt sub_eq_zero.mpr e)]

lemma even_quotient [IsAlgClosed K] [W.IsElliptic] (hf : RatCoord f)
    (even : ∀ P, f (-P) = f P) :
    ∃ A D : K[X], D ≠ 0 ∧ IsCoprime A D ∧
      ∀ᶠ P in cofinite, f P * D.eval (abscissa P) = A.eval (abscissa P) := by
  obtain ⟨A,B,D,nd,a⟩ := hf
  have bz : B = 0 := by
    by_contra nz
    have neg : Tendsto (fun P : W.Point => -P) cofinite cofinite :=
      neg_injective.tendsto_cofinite
    obtain ⟨P,hp,hm,nx,ny⟩ := (a.and ((neg.eventually a).and
      ((generic_nonzero W nz).and distinct_ordinate))).exists
    rw [even, neg_abscissa, hp] at hm
    exact ny (mul_left_cancel₀ nx (add_left_cancel hm))
  obtain ⟨U,V,nv,cop,e⟩ := Height.reduce (P:=A) nd
  refine ⟨U,V,nv,cop,?_⟩
  filter_upwards [a, generic_nonzero W nd] with P hp hd
  rw [bz, eval_zero, zero_mul, add_zero] at hp
  have he := congrArg (Polynomial.eval (abscissa P)) e
  rw [eval_mul, eval_mul] at he
  apply mul_right_cancel₀ hd
  rw [he, mul_right_comm, hp]

end RatCoord
end ECDLP.GroupReduction.Trace
