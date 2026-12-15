import Review.formal.TateRevert
import Review.formal.Interpolation

/-!
# Streaming the inversion over a finite auxiliary field
The inner interpolation works over any coefficient ring receiving the
auxiliary field. The sampled formulas use only field labels, finite sums,
and bounded powers. A second interpolation will extract the requested
coefficient in a nested path variable.
-/
namespace ECDLP.Tate.Inversion
set_option autoImplicit false
open Polynomial Finset
variable {K R W : Type} [Field K] [Fintype K] [DecidableEq K] [CommRing R] [CommRing W]
  (f : K →+* R)

def recover (j : Nat) (g : K → R) : R :=
  -∑ x : Kˣ, f ((x:K)^(Fintype.card K - 1 - j)) * g x

private theorem compare {d i j : Nat} (hi : i < d) (hj : j < d) :
    d ∣ d - j + i ↔ i = j := by
  constructor
  · intro dvd
    have ge := Nat.le_of_dvd (by omega) dvd
    obtain ⟨k,hk⟩ := dvd
    by_cases h : k < 2
    · interval_cases k <;> simp at hk <;> omega
    have := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
    omega
  · rintro rfl
    rw [Nat.sub_add_cancel hi.le]

theorem recover_eq (P : R[X]) {j : Nat} (hj : j < Fintype.card K - 1)
    (deg : P.natDegree < Fintype.card K - 1) :
    recover f j (fun x => P.eval (f x))=P.coeff j := by
  have eval (x : K) :
      P.eval (f x) = ∑ i ∈ range (Fintype.card K-1), P.coeff i * f (x^i) := by
    calc
      _ = (∑ i ∈ range (Fintype.card K-1), C (P.coeff i)*X^i).eval (f x) :=
        congrArg (Polynomial.eval (f x)) (P.as_sum_range_C_mul_X_pow' deg)
      _ = _ := by simp [eval_finsetSum]
  unfold recover
  simp_rw [eval,mul_sum]
  rw [sum_comm]
  have term (i : Nat) (hi : i ∈ range (Fintype.card K - 1)) :
      ∑ x : Kˣ, f ((x:K)^(Fintype.card K-1-j)) * (P.coeff i * f ((x:K)^i)) =
        if i=j then -P.coeff i else 0 := by
    simp_rw [mul_left_comm _ (P.coeff i),←map_mul,←pow_add,←mul_sum,←map_sum,
      FiniteField.sum_pow_units,compare (mem_range.mp hi) hj]
    split <;> simp
  rw [sum_congr rfl term]
  simp [hj]

/-- Sample the reciprocal of the difference quotient. The value a j
is the j-th outer coefficient and i inverts the first one. -/
def reciprocalAt (H : Nat) (a : Nat → R) (i x : R) : R :=
  i*geometric H (1-i*(∑ j ∈ range (H+1), a (j+1)*x^j))

def sampledS (H : Nat) (a : Nat → R) (i : R) (G : R → R) :=
  ∑ j ∈ range (H+1), (-a 0)^j *
    recover f j (fun x => G (f x) * reciprocalAt H a i (f x)^j)

/-- Streaming formula. The two calls to sampledS need no polynomial-valued
storage when the arguments lie in the base field. -/
def sampled (H : Nat) (a : Nat → R) (i : R) :=
  sampledS f H a i id * geometric H (1-sampledS f H a i (fun _ => 1))

variable {H : Nat}

theorem reciprocalAt_eq (F : R[X]) (deg : F.natDegree≤H) (i x : R) :
    reciprocalAt H F.coeff i x=(reciprocal H F.divX i).eval x := by
  have p : F.divX.eval x=∑ j ∈ range (H+1), F.coeff (j+1)*x^j := by
    have e := F.divX.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (natDegree_divX_le.trans deg))
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,coeff_divX] using
      congrArg (Polynomial.eval x) e
  simp only [reciprocalAt,reciprocal,geometric,eval_mul,eval_C,eval_finsetSum,eval_pow,
    eval_sub,eval_one,p]

theorem sampledS_eq (F G : R[X]) (deg : F.natDegree≤H) (low : G.natDegree≤1)
    (room : 1+H*(H*H)<Fintype.card K-1) (i : R) :
    sampledS f H F.coeff i (fun x => G.eval x)=S H (-F.coeff 0) (reciprocal H F.divX i) G := by
  unfold sampledS S
  apply sum_congr rfl
  intro j h
  have hj := Nat.le_of_lt_succ (mem_range.mp h)
  have le : H≤1+H*(H*H) := by
    by_cases zero : H=0
    · omega
    have := Nat.le_mul_of_pos_right H (Nat.mul_pos (Nat.pos_of_ne_zero zero) (Nat.pos_of_ne_zero zero))
    omega
  have d := (sample_degree (F:=F) i hj low).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ deg)) _)
  rw [←recover_eq f _ ((hj.trans le).trans_lt room) (d.trans_lt room)]
  simp only [eval_mul,eval_pow,reciprocalAt_eq _ deg]

theorem sampled_eq (F : R[X]) (deg : F.natDegree≤H)
    (room : 1+H*(H*H)<Fintype.card K-1) (i : R) :
    sampled f H F.coeff i=solve H F i (-F.coeff 0) := by
  have a := sampledS_eq f F X deg natDegree_X_le room i
  have b := sampledS_eq f F 1 deg (by simp) room i
  simp only [eval_X,eval_one] at a b
  rw [sampled,show id=(fun x : R => x) from rfl,a,b]
  rfl

theorem sampled_revert [Nontrivial R] (F : Jet R H)
    (room : 1+H*(H*H)<Fintype.card K-1) (i : R) :
    sampled f H (Jet.coeff F) i=revert F i := by
  change sampled f H (Jet.rep F).coeff i=_
  rw [sampled_eq f _ (Jet.rep_small F) room,revert,←Jet.coeff_zero]
  rfl

theorem sampled_map (g : R →+* W) (n : Nat) (a : Nat → R) (i : R) :
    g (sampled f n a i)=sampled (g.comp f) n (fun j => g (a j)) (g i) := by
  simp only [sampled,sampledS,recover,reciprocalAt,geometric,map_mul,map_sum,map_sub,
    map_pow,map_neg,map_one,RingHom.comp_apply,id_eq]

end ECDLP.Tate.Inversion
