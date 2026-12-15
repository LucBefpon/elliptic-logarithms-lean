import Review.formal.SharpDyadic
import Review.formal.SharpProof

/-! Evaluate with the doubled matrix when the requested phase has no half. -/
namespace SharpQuadraticSum.Dyadic
set_option autoImplicit false
open ECDLP ECDLP.Numerics ECDLP.BoxSum
open Finset Matrix
variable {d : ℕ}

def adjust (half : Bool) (p : Phi d) : Phi d where
  A := p.A.map (fun q => if half then q else 2*q)
  symm := by rw [←transpose_map,p.symm]
  b := p.b
  c := p.c

theorem adjusted (half : Bool) (p : Phi d) (a B : Fin d → ℤ) :
    phaseSum half p.A p.b p.c a B = exactSum (adjust half p) a B := by
  cases half
  · apply sum_congr (s₁ := Poisson.box a B) rfl
    intro x _
    simp only [adjust,Quadratic.twist,Quadratic.eval,Quadratic.mat,Quadratic.lin,
      Gauss.Packet.lattice,Matrix.map_apply,dotProduct,Matrix.mulVec,
      Bool.false_eq_true,ite_false,Rat.cast_mul,Rat.cast_ofNat]
    simp_rw [mul_assoc (2:ℝ),←Finset.mul_sum,mul_left_comm _ (2:ℝ),←Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · rfl

def output (half : Bool) (p : Phi d) (a B : Fin d → ℤ) (t : ℕ) : ℚ × ℚ :=
  if ∀ i, 0 < B i then evaluate (adjust half p) a B t else (0,0)

theorem accuracy (half : Bool) (p : Phi d) (a B : Fin d → ℤ) (t : ℕ) :
    ‖phaseSum half p.A p.b p.c a B - value (output half p a B t)‖ ≤ 1/(2:ℝ)^t := by
  by_cases h : ∀ i, 0 < B i
  · rw [adjusted,output,ite_eq_left h]
    exact verified _ a B t h
  · rw [output,ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have no : Fintype.piFinset (fun i => Ico (a i) (a i + B i)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have := mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
      omega
    simp only [phaseSum,no,sum_empty,value,Rat.cast_zero,zero_mul,add_zero,sub_zero,norm_zero]
    positivity

def grid (B : Fin d → ℤ) (t : ℕ) := tileBits d (sizeArg B t) + (t+2) + 1

theorem real_dyadic (p : Phi d) (a B : Fin d → ℤ) (t : ℕ) :
    ∃ s : ℤ, BoxSum.realPart p a B t = (s:ℚ)/2^grid B t := by
  unfold BoxSum.realPart mixture Stream.out
  exact ⟨_,rfl⟩

theorem form (half : Bool) (p : Phi d) (a B : Fin d → ℤ) (t : ℕ) :
    let z := output half p a B t
    ∃ s r : ℤ, z.1 = (s:ℚ)/2^grid B t ∧ z.2 = (r:ℚ)/2^grid B t := by
  unfold output
  by_cases h : ∀ i, 0 < B i
  · rw [ite_eq_left h]
    obtain ⟨s,hs⟩ := real_dyadic (reduce (adjust half p)) a B t
    obtain ⟨r,hr⟩ := real_dyadic (shifted (reduce (adjust half p))) a B t
    exact ⟨s,r,hs,hr⟩
  · rw [ite_eq_right h]
    exact ⟨0,0,by simp⟩
end SharpQuadraticSum.Dyadic
