import Review.formal.TateFolds
import Review.formal.TatePathBase

/-!
# Scalar formulas for jet operations
Products with many factors are first evaluated on untruncated representatives
and interpolated over labels in the base field. Binary multiplication may
instead use the short convolution. Both formulas apply to the outer layer
of a nested jet without a multivariate polynomial representation.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset Polynomial
noncomputable section

structure Room (K : Type) [Fintype K] (H : Nat) : Prop where
  loops : H+4≤Fintype.card K
  product : (H+4)*H<Fintype.card K-1
  inner : 1+H*(H*H)<Fintype.card K-1
  outer : Inversion.outerBound H<Fintype.card K-1

namespace Series
variable {H j m : Nat} {R : Type} [CommRing R]

theorem nontrivial [Nontrivial R] : Nontrivial (Jet R H) :=
  ⟨⟨0,1,fun eq => zero_ne_one (α:=R) (by
    simpa only [map_zero,map_one] using congrArg Jet.const eq)⟩⟩

theorem high [Nontrivial R] (a : Jet R H) (h : H<j) : Jet.coeff a j=0 :=
  coeff_eq_zero_of_natDegree_lt ((Jet.rep_small a).trans_lt h)

theorem constant (x : R) (h : j≤H) :
    Jet.coeff (Jet.C x : Jet R H) j=if j=0 then x else 0 := by
  rw [←Jet.mk_C,Jet.coeff_mk _ h,coeff_C]

theorem variableX (h : j≤H) :
    Jet.coeff (Jet.X : Jet R H) j=if 1=j then 1 else 0 := by
  rw [←Jet.mk_X,Jet.coeff_mk _ h,coeff_X]

theorem neg (a : Jet R H) (h : j≤H) : Jet.coeff (-a) j= -Jet.coeff a j := by
  rw [←Jet.mk_rep a,←map_neg,Jet.coeff_mk _ h,Jet.coeff_mk _ h,coeff_neg]

theorem add (a b : Jet R H) (h : j≤H) : Jet.coeff (a+b) j=Jet.coeff a j+Jet.coeff b j := by
  rw [←Jet.mk_rep a,←Jet.mk_rep b,←map_add,Jet.coeff_mk _ h,coeff_add,
    Jet.coeff_mk _ h,Jet.coeff_mk _ h]

theorem sub (a b : Jet R H) (h : j≤H) : Jet.coeff (a-b) j=Jet.coeff a j-Jet.coeff b j := by
  rw [sub_eq_add_neg,add _ _ h,neg _ h,sub_eq_add_neg]

theorem mul (a b : Jet R H) (h : j≤H) :
    Jet.coeff (a*b) j=∑ i ∈ range (j+1), Jet.coeff a i * Jet.coeff b (j-i) := by
  rw [show a*b=Jet.mk (Jet.rep a*Jet.rep b) by simp,Jet.coeff_mk _ h,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem sum {A : Type} (s : Finset A) (a : A → Jet R H) (h : j≤H) :
    Jet.coeff (∑ i ∈ s, a i) j=∑ i ∈ s, Jet.coeff (a i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,←map_zero Jet.C,constant _ h]; simp
  | @insert i t ni ih => rw [sum_insert ni,sum_insert ni,add _ _ h,ih]

theorem value [Nontrivial R] (a : Jet R H) (x : R) :
    (Jet.rep a).eval x=∑ i ∈ range (H+1), Jet.coeff a i*x^i := by
  have t := (Jet.rep a).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (Jet.rep_small a))
  simpa only [Jet.coeff,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
    congrArg (Polynomial.eval x) t

theorem product_degree [Nontrivial R] (a : Nat → Jet R H) :
    (∏ i ∈ range m, Jet.rep (a i)).natDegree≤m*H := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul (range m)
    (fun i => (Jet.rep (a i)).natDegree) H (fun i _ => Jet.rep_small _)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem product [Nontrivial R] (f : K →+* R) (room : Room K H)
    (a : Nat → Jet R H) (hm : m≤H+4) (h : j≤H) :
    Jet.coeff (∏ i ∈ range m, a i) j =
      Inversion.recover f j (fun x => ∏ i ∈ range m, (Jet.rep (a i)).eval (f x)) := by
  have low : j<Fintype.card K-1 := by have := room.loops; omega
  have deg := ((product_degree a).trans (Nat.mul_le_mul_right H hm)).trans_lt room.product
  have e := Inversion.recover_eq f _ low deg
  simp only [eval_prod] at e
  rw [e,←Jet.coeff_mk _ h,map_prod]
  simp only [Jet.mk_rep]

end Series
end
end ECDLP.Tate.Schedule
