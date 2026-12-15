import Review.formal.GaussRatCharge
import Review.formal.RootProduct

/-!
# A joint binary budget for rational complex multiplication

Repeatedly charging two independent coordinate denominators at the next
multiplication can produce an exponential estimate. Track one denominator
for both coordinates. It is a witness and need never be constructed.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}

def Joint (z : Pair) (k : ℕ) : Prop :=
  |z.1| ≤ (2:ℚ)^k ∧ |z.2| ≤ (2:ℚ)^k ∧
  ∃ D : ℕ, 0 < D ∧ Fits D k ∧ Whole ((D:ℚ)*z.1) ∧ Whole ((D:ℚ)*z.2)

theorem Joint.of_digits (h : Digit z.1 a b) (g : Digit z.2 m n) :
    Joint z (a+b+m+n) := by
  refine ⟨(h.raise (b:=a+b+m+n) (by omega) le_rfl).val,
    (g.raise (b:=a+b+m+n) (by omega) le_rfl).val,z.1.den*z.2.den,
    Nat.mul_pos z.1.den_pos z.2.den_pos,(h.den.mul g.den).up (by omega),?_,?_⟩
  · rw [Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]
    exact Whole.mul ⟨_,rfl⟩ (Whole.nat _)
  · rw [Nat.cast_mul,mul_assoc,Rat.den_mul_eq_num]
    exact (Whole.nat _).mul ⟨_,rfl⟩

theorem Joint.up (h : Joint z a) (l : a ≤ b) : Joint z b := by
  obtain ⟨x,y,D,p,f,r,i⟩ := h
  have u := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) l
  exact ⟨x.trans u,y.trans u,D,p,f.up l,r,i⟩

theorem Joint.digits (h : Joint z a) : Digit z.1 a a ∧ Digit z.2 a a := by
  obtain ⟨x,y,D,p,f,r,i⟩ := h
  exact ⟨⟨x,f.down (Nat.le_of_dvd p (r.den_dvd p))⟩,
    ⟨y,f.down (Nat.le_of_dvd p (i.den_dvd p))⟩⟩

theorem Joint.unit : Joint (1,0) 0 :=
  ⟨by norm_num,by norm_num,1,Nat.one_pos,le_rfl,
    ⟨1,by norm_num⟩,⟨0,by norm_num⟩⟩

theorem Joint.zero : Joint (0,0) 0 :=
  ⟨by norm_num,by norm_num,1,Nat.one_pos,le_rfl,
    ⟨0,by norm_num⟩,⟨0,by norm_num⟩⟩

theorem Joint.neg (h : Joint z a) : Joint (-z) a := by
  obtain ⟨x,y,D,p,f,⟨r,hr⟩,⟨i,hi⟩⟩ := h
  exact ⟨by simpa using x,by simpa using y,D,p,f,⟨-r,by simp [hr]⟩,⟨-i,by simp [hi]⟩⟩

theorem Joint.plus (h : Joint z a) (g : Joint w b) : Joint (z+w) (a+b+1) := by
  have r := h.digits.1.add g.digits.1
  have i := h.digits.2.add g.digits.2
  obtain ⟨_,_,D,p,f,⟨x,hx⟩,⟨y,hy⟩⟩ := h
  obtain ⟨_,_,E,q,j,⟨s,hs⟩,⟨t,ht⟩⟩ := g
  refine ⟨(r.raise (by omega) le_rfl).val,(i.raise (by omega) le_rfl).val,
    D*E,Nat.mul_pos p q,(f.mul j).up (by omega),⟨E*x+D*s,?_⟩,⟨E*y+D*t,?_⟩⟩
  · simp only [Prod.fst_add]
    push_cast
    rw [←hx,←hs]
    ring
  · simp only [Prod.snd_add]
    push_cast
    rw [←hy,←ht]
    ring

theorem Joint.times (h : Joint z a) (g : Joint w b) :
    Joint (mul z w) (a+b+1) := by
  have r := (h.digits.1.mul g.digits.1).sub (h.digits.2.mul g.digits.2)
  have i := (h.digits.1.mul g.digits.2).add (h.digits.2.mul g.digits.1)
  obtain ⟨_,_,D,p,f,⟨x,hx⟩,⟨y,hy⟩⟩ := h
  obtain ⟨_,_,E,q,j,⟨s,hs⟩,⟨t,ht⟩⟩ := g
  refine ⟨(r.raise (by omega) le_rfl).val,(i.raise (by omega) le_rfl).val,
    D*E,Nat.mul_pos p q,(f.mul j).up (by omega),⟨x*s-y*t,?_⟩,⟨x*t+y*s,?_⟩⟩
  · simp only [mul]
    push_cast
    rw [←hx,←hy,←hs,←ht]
    ring
  · simp only [mul]
    push_cast
    rw [←hx,←hy,←hs,←ht]
    ring

theorem Joint.divide (h : Joint z a) (hn : 0 < n) (f : Fits n b) :
    Joint (divNat z n) (a+b) := by
  obtain ⟨x,y,D,p,g,r,i⟩ := h
  have pos : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have nz : (n:ℚ) ≠ 0 := by positivity
  have s (u : ℚ) (e : |u| ≤ (2:ℚ)^a) : |u/(n:ℚ)| ≤ (2:ℚ)^(a+b) := by
    rw [abs_div,abs_of_pos (show 0 < (n:ℚ) by positivity)]
    exact ((div_le_self (abs_nonneg u) pos).trans e).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have d (u : ℚ) : ((D*n:ℕ):ℚ) * (u/n) = (D:ℚ)*u := by
    rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ nz]
  refine ⟨s _ x,s _ y,D*n,Nat.mul_pos p hn,g.mul f,?_,?_⟩
  · simpa only [divNat,d] using r
  · simpa only [divNat,d] using i


end ECDLP.Numerics.Cost
