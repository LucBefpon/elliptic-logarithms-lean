import Review.formal.TateInverse
import Review.formal.Jet

/-!
# Solving a single polynomial equation over a nilpotent base
The input polynomial can itself be given by an outer jet. Its constant
term need only be nilpotent and its linear term a unit. An inner series
variable may be present in the coefficient ring.
-/
namespace ECDLP.Tate.Inversion
set_option autoImplicit false
noncomputable section
open Polynomial Finset
variable {R : Type} [CommRing R] {H : Nat}

def reciprocal (H : Nat) (D : R[X]) (i : R) := C i * geometric H (1-C i*D)

theorem eval_split (D : R[X]) (v : R) :
    v*D.divX.eval v + D.coeff 0=D.eval v := by
  simpa only [eval_add,eval_mul,eval_X,eval_C] using
    congrArg (Polynomial.eval v) (X_mul_divX_add D)

theorem reciprocal_eval {D : R[X]} {v i : R} (e : D.coeff 0*i=1) (h : v^(H+1)=0) :
    D.eval v * (reciprocal H D i).eval v = 1 := by
  have m : (1-C i*D).eval v=v*(-i*D.divX.eval v) := by
    rw [eval_sub,eval_one,eval_mul,eval_C,←eval_split]
    linear_combination -e
  have z := congrArg (Polynomial.eval v) (geometric_mul H (1-C i*D))
  rw [eval_mul,eval_sub,eval_one,m,eval_sub,eval_one,eval_pow,m,mul_pow,h,zero_mul,
    sub_zero] at z
  have b : 1-v*(-i*D.divX.eval v)=D.eval v*i := by
    rw [←eval_split D v]
    linear_combination -e
  rw [b] at z
  rw [reciprocal,eval_mul,eval_C,←mul_assoc,z]

def solve (H : Nat) (F : R[X]) (i z : R) :=
  root H z (reciprocal H F.divX i)

theorem solve_nil (F : R[X]) (i : R) {z : R} (h : z^(H+1)=0) :
    (solve H F i z)^(H+1)=0 := nil_root _ h

theorem solve_dvd (F : R[X]) (i : R) {z : R} (h : z^(H+1)=0) :
    z ∣ solve H F i z := ⟨_,fixed _ h⟩

theorem solve_eq {F : R[X]} {i z : R} (e : F.coeff 1*i=1) (h : z^(H+1)=0) :
    F.eval (solve H F i z) = F.coeff 0 + z := by
  have hi : F.divX.coeff 0*i=1 := by rw [coeff_divX]; exact e
  have r := reciprocal_eval hi (solve_nil F i h)
  rw [←eval_split,add_comm]
  congr 1
  calc
    _ = (z*(reciprocal H F.divX i).eval (solve H F i z))*F.divX.eval (solve H F i z) :=
      congrArg (· * _) (fixed _ h)
    _ = _ := by rw [mul_assoc,mul_comm _ (F.divX.eval _),r,mul_one]

def revert (F : Jet R H) (i : R) := solve H (Jet.rep F) i (-Jet.const F)

theorem revert_nil (F : Jet R H) (i : R) (h : (Jet.const F)^(H+1)=0) :
    (revert F i)^(H+1)=0 :=
  solve_nil _ _ (by rw [neg_pow,h,mul_zero])

theorem revert_dvd (F : Jet R H) (i : R) (h : (Jet.const F)^(H+1)=0) :
    Jet.const F ∣ revert F i := neg_dvd.mp (solve_dvd _ _ (by rw [neg_pow,h,mul_zero]))

theorem revert_eq {F : Jet R H} {i : R} (e : Jet.coeff F 1*i=1)
    (h : (Jet.const F)^(H+1)=0) :
    Jet.lift (RingHom.id R) (revert F i) (revert_nil F i h) F=0 := by
  have m := Jet.lift_mk (RingHom.id R) _ (revert_nil F i h) (Jet.rep F)
  rw [Jet.mk_rep] at m
  rw [m]
  change (Jet.rep F).eval (solve H (Jet.rep F) i (-Jet.const F))=0
  rw [solve_eq (F:=Jet.rep F) e (by rw [neg_pow,h,mul_zero])]
  rw [show (Jet.rep F).coeff 0=Jet.const F from Jet.coeff_zero F,add_neg_cancel]

theorem reciprocal_degree (H : Nat) (D : R[X]) (i : R) :
    (reciprocal H D i).natDegree ≤ H*D.natDegree := by
  have d : (1-C i*D).natDegree ≤ D.natDegree := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one,max_eq_right (Nat.zero_le _)]
    exact natDegree_C_mul_le _ _
  apply (natDegree_C_mul_le _ _).trans
  refine natDegree_sum_le_of_forall_le _ _ (fun k h => natDegree_pow_le.trans ?_)
  exact Nat.mul_le_mul (Nat.le_of_lt_succ (mem_range.mp h)) d

theorem sample_degree {F G : R[X]} (i : R) {j : Nat} (hj : j≤H) (hg : G.natDegree≤1) :
    (G*(reciprocal H F.divX i)^j).natDegree ≤ 1+H*(H*F.natDegree) := by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add hg
  apply natDegree_pow_le.trans
  apply Nat.mul_le_mul hj
  apply (reciprocal_degree _ _ _).trans
  exact Nat.mul_le_mul_left _ natDegree_divX_le

end
end ECDLP.Tate.Inversion
