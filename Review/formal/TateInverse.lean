import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Finite coefficient inversion without division by the index

For a nilpotent Z the functional S(G)=∑ Z^j [V^j](G Ψ^j)
satisfies S(VG)=Z S(ΨG). Its multiplicative defect acquires a factor
of Z at each step. Thus S/S(1) is evaluation at a fixed point V=Z Ψ(V).
Both numerator and denominator are finite coefficient sums of explicit
polynomial powers. There is no recursive coefficient computation.
-/
namespace ECDLP.Tate.Inversion
set_option autoImplicit false
noncomputable section
open Polynomial Finset
variable {R : Type} [CommRing R]

def geometric (H : Nat) (x : R) := ∑ i ∈ range (H+1), x^i

theorem geometric_mul (H : Nat) (x : R) :
    (1-x)*geometric H x=1-x^(H+1) := by
  induction H with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric,sum_range_succ,←geometric,mul_add,ih,pow_succ x (n+1)]
    ring

def S (H : Nat) (z : R) (ψ g : R[X]) :=
  ∑ j ∈ range (H+1), z^j*(g*ψ^j).coeff j

variable (H : Nat) (z : R) (ψ : R[X])

theorem add (g h : R[X]) : S H z ψ (g+h)=S H z ψ g+S H z ψ h := by
  simp only [S,add_mul,coeff_add,mul_add,sum_add_distrib]

theorem scale (a : R) (g : R[X]) : S H z ψ (C a*g)=a*S H z ψ g := by
  rw [S,S,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,coeff_C_mul]
  ring

theorem constant (a : R) : S H z ψ (C a)=a*S H z ψ 1 := by
  simpa only [mul_one] using scale H z ψ a 1

theorem remainder (g : R[X]) : ∃ v, S H z ψ g=g.coeff 0+z*v := by
  refine ⟨∑ i ∈ range H, z^i*(g*ψ^(i+1)).coeff (i+1),?_⟩
  rw [S,sum_range_succ',pow_zero,pow_zero,mul_one,one_mul,add_comm,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

variable {H z} (nil : z^(H+1)=0)
include nil

theorem shift (g : R[X]) : S H z ψ (X*g)=z*S H z ψ (ψ*g) := by
  rw [S,S,sum_range_succ',pow_zero,pow_zero,mul_one,coeff_X_mul_zero,mul_zero,add_zero,
    sum_range_succ _ H,mul_add,←mul_assoc,←pow_succ',nil,zero_mul,add_zero,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,coeff_X_mul,pow_succ z,pow_succ ψ]
  rw [show g*(ψ^i*ψ)=ψ*g*ψ^i by ring]
  ring

omit nil in
def defect (H : Nat) (z : R) (ψ g h : R[X]) :=
  S H z ψ (g*h)*S H z ψ 1-S H z ψ g*S H z ψ h

theorem recurrence (g h : R[X]) :
    defect H z ψ g h=z*defect H z ψ (ψ*g.divX) h := by
  have a : S H z ψ g=z*S H z ψ (ψ*g.divX)+g.coeff 0*S H z ψ 1 := by
    rw [←shift ψ nil,←constant,←add,X_mul_divX_add]
  have b : S H z ψ (g*h)=z*S H z ψ (ψ*g.divX*h)+g.coeff 0*S H z ψ h := by
    rw [mul_assoc ψ,←shift ψ nil,←scale,←add,←mul_assoc,←add_mul,X_mul_divX_add]
  rw [defect,defect,a,b]
  ring

theorem vanishing (g h : R[X]) : defect H z ψ g h=0 := by
  have div (j : Nat) (p : R[X]) : z^j ∣ defect H z ψ p h := by
    induction j generalizing p with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ i ih =>
      rw [recurrence ψ nil,pow_succ']
      exact mul_dvd_mul_left z (ih _)
  have v := div (H+1) g
  rw [nil,zero_dvd_iff] at v
  exact v

omit nil in
def normalizer (H : Nat) (z : R) (ψ : R[X]) := geometric H (1-S H z ψ 1)

theorem normalize : S H z ψ 1*normalizer H z ψ=1 := by
  obtain ⟨v,h⟩ := remainder H z ψ 1
  have e : 1-S H z ψ 1=z*(-v) := by rw [h]; simp
  have u := geometric_mul H (1-S H z ψ 1)
  rw [sub_sub_cancel,e,mul_pow,nil,zero_mul,sub_zero] at u
  rw [normalizer,e]
  exact u

omit nil in
def root (H : Nat) (z : R) (ψ : R[X]) := S H z ψ X * normalizer H z ψ

theorem evaluation (g : R[X]) : S H z ψ g=S H z ψ 1*g.eval (root H z ψ) := by
  induction g using Polynomial.induction_on with
  | C a => rw [constant,eval_C,mul_comm]
  | add f g a b => rw [add,a,b,eval_add,mul_add]
  | monomial n a ih =>
    have h := sub_eq_zero.mp (vanishing ψ nil (C a*X^n) X)
    rw [pow_succ,←mul_assoc,eval_mul,eval_X,←mul_assoc,←ih]
    calc
      _ = S H z ψ (C a*X^n*X)*(S H z ψ 1*normalizer H z ψ) := by rw [normalize ψ nil,mul_one]
      _ = _ := by rw [←mul_assoc,h,mul_assoc,root]

theorem fixed : root H z ψ=z*ψ.eval (root H z ψ) := by
  have h := shift ψ nil 1
  rw [mul_one,mul_one,evaluation ψ nil ψ] at h
  change S H z ψ X*normalizer H z ψ = _
  rw [h]
  calc
    _ = z*ψ.eval (root H z ψ)*(S H z ψ 1*normalizer H z ψ) := by ring
    _ = _ := by rw [normalize ψ nil,mul_one]

theorem nil_root : (root H z ψ)^(H+1)=0 := by
  rw [fixed ψ nil,mul_pow,nil,zero_mul]
end
end ECDLP.Tate.Inversion
