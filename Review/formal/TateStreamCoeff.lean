import Review.formal.TateStream

/-!
# Extracting one coefficient of a nested inversion
Only scalar operations occur in the final evaluator. The two sums over
field labels and the bounded sums over indices can be implemented by
the same fixed-depth accumulator loops as in ECDLP.Interpolation.
-/
namespace ECDLP.Tate.Inversion
set_option autoImplicit false
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def innerBound (H : Nat) := H*H + H*(H + H*(H+H))
def outerBound (H : Nat) := innerBound H + H*innerBound H

section Bounds
variable {H d : Nat}

omit [Fintype K] [DecidableEq K] in
theorem geometric_degree {x : K[X]} (h : x.natDegree ≤ d) :
    (geometric H x).natDegree ≤ H*d := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_pow_le.trans ?_
  exact Nat.mul_le_mul (Nat.le_of_lt_succ (mem_range.mp hj)) h

omit [Fintype K] [DecidableEq K] in
theorem reciprocalAt_degree {a : Nat → K[X]} {i : K[X]}
    (ha : ∀ j, (a j).natDegree ≤ H) (hi : i.natDegree ≤ H) (x : K) :
    (reciprocalAt H a i (C x)).natDegree ≤ H+H*(H+H) := by
  refine natDegree_mul_le.trans (Nat.add_le_add hi (geometric_degree ?_))
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_one,max_eq_right (Nat.zero_le _)]
  refine natDegree_mul_le.trans (Nat.add_le_add hi ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [←map_pow,mul_comm]
  exact (natDegree_C_mul_le _ _).trans (ha _)

theorem recover_degree {g : K → K[X]} (b : ∀ x, (g x).natDegree ≤ d) (j : Nat) :
    (recover C j g).natDegree ≤ d := by
  rw [recover,natDegree_neg]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (b _)

theorem sampledS_degree {a : Nat → K[X]} {i : K[X]} {g : K[X] → K[X]}
    (ha : ∀ j, (a j).natDegree ≤ H) (hi : i.natDegree ≤ H)
    (hg : ∀ x : K, (g (C x)).natDegree=0) :
    (sampledS C H a i g).natDegree ≤ innerBound H := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have t := Nat.le_of_lt_succ (mem_range.mp hj)
  apply natDegree_mul_le.trans
  refine Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul t ?_)) (recover_degree ?_ _)
  · rw [natDegree_neg]
    exact ha _
  · intro x
    apply natDegree_mul_le.trans
    rw [hg,zero_add]
    exact natDegree_pow_le.trans (Nat.mul_le_mul t (reciprocalAt_degree ha hi x))

theorem sampled_degree {a : Nat → K[X]} {i : K[X]}
    (ha : ∀ j, (a j).natDegree ≤ H) (hi : i.natDegree ≤ H) :
    (sampled C H a i).natDegree ≤ outerBound H := by
  refine natDegree_mul_le.trans
    (Nat.add_le_add (sampledS_degree ha hi (fun x => natDegree_C _)) (geometric_degree ?_))
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_one,max_eq_right (Nat.zero_le _)]
  exact sampledS_degree ha hi (fun _ => natDegree_one)

end Bounds

def atLabel (H : Nat) (a : Nat → K) (x : K) := ∑ j ∈ range (H+1), a j * x^j

/-- Only finite field elements and bounded loop counters are stored. -/
def stream (H : Nat) (a : Nat → Nat → K) (i : Nat → K) (j : Nat) : K :=
  Interpolation.recover j (fun x =>
    sampled (RingHom.id K) H (fun n => atLabel H (a n) x) (atLabel H i x))

omit [Fintype K] [DecidableEq K] in
theorem label_eq {H : Nat} (p : Jet K H) (x : K) :
    atLabel H (Jet.coeff p) x=(Jet.rep p).eval x := by
  have e := (Jet.rep p).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (Jet.rep_small p))
  simpa only [atLabel,Jet.coeff,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
    (congrArg (Polynomial.eval x) e).symm

variable {H : Nat}
noncomputable section
def labelPoly (F : Jet (Jet K H) H) (i : Jet K H) : K[X] :=
  sampled C H (fun n => Jet.rep (Jet.coeff F n)) (Jet.rep i)

theorem labelPoly_eval (F : Jet (Jet K H) H) (i : Jet K H) (x : K) :
    (labelPoly F i).eval x=sampled (RingHom.id K) H
      (fun n => atLabel H (Jet.coeff (Jet.coeff F n)) x) (atLabel H (Jet.coeff i) x) := by
  have h : (Polynomial.evalRingHom x).comp C=RingHom.id K := by ext; simp
  simp only [label_eq,labelPoly,←coe_evalRingHom,sampled_map,h]

theorem project (F : Jet (Jet K H) H) (i : Jet K H)
    (room : 1+H*(H*H)<Fintype.card K-1) :
    Jet.mk (labelPoly F i)=revert F i := by
  have h : (Jet.mk : K[X] →+* Jet K H).comp C=Jet.C := by ext; simp
  rw [labelPoly,sampled_map,h]
  simp only [Jet.mk_rep]
  have : Nontrivial (Jet K H) := ⟨⟨0,1,fun eq => zero_ne_one (α:=K) (by
    simpa only [map_zero,map_one] using congrArg Jet.const eq)⟩⟩
  exact sampled_revert _ _ room _

theorem stream_eq (F : Jet (Jet K H) H) (i : Jet K H)
    (room : 1+H*(H*H)<Fintype.card K-1) (size : outerBound H<Fintype.card K-1)
    {j : Nat} (hj : j≤H) :
    stream H (fun n => Jet.coeff (Jet.coeff F n)) (Jet.coeff i) j=Jet.coeff (revert F i) j := by
  have bound : (labelPoly F i).natDegree < Fintype.card K-1 :=
    (sampled_degree (fun _ => Jet.rep_small _) (Jet.rep_small _)).trans_lt size
  have low : j < Fintype.card K-1 := by
    by_cases z : H=0
    · omega
    have := Nat.le_mul_of_pos_right H (Nat.mul_pos (Nat.pos_of_ne_zero z) (Nat.pos_of_ne_zero z))
    omega
  rw [←project F i room,Jet.coeff_mk _ hj,←Interpolation.coeff _ low bound]
  simp only [stream,labelPoly_eval]
end
end ECDLP.Tate.Inversion
