import Review.formal.FixedLiteralMachine
import Review.formal.FixedLiteralWords

/-!
# Seven fixed-width tests of one machine

The public solution is used once, before any specialization. In every case
the checked result includes the Mathlib input, group answer, exact response,
bounded run, and uniqueness of both the answer and the timed output.
-/

namespace EllipticLogarithm.FixedLiteral
set_option autoImplicit false
open Turing
open ECDLP.Literal (small2 small3 valid2 valid3 P2 Q2 P3 Q3 order2 order3 pk2 pn2 nonmember3)

private theorem zero_base {G : Type} [AddCommGroup G] {P : G} (h : P ≠ 0) :
    expected 0 P 1 0 := by
  refine ⟨addOrderOf_zero,?_⟩
  change P ∉ AddSubgroup.zmultiples (0 : G)
  simpa [AddSubgroup.zmultiples_zero_eq_bot] using h

theorem literal :
    ∃ (m n : ℕ) (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D : ℕ),
      solves M C D ∧
      checked M C D (monic valid2) P2 Q2 3 3 request2 response2 ∧
      checked M C D (monic valid3) P3 Q3 2 0 request3 response3 ∧
      checked M C D (monic valid4) P4 Q4 5 3 request4 response4 ∧
      checked M C D (monic valid5) P5 P5 2 2 request5 response5 ∧
      checked M C D (monic valid2) 0 P2 1 0 requestZeroBase responseZeroBase ∧
      checked M C D (monic valid2) P2 0 3 1 requestZeroTarget responseZeroTarget ∧
      checked M C D (monic valid2) (W:=small2.curve) 0 0 1 1 requestZeroBoth responseZeroBoth := by
  obtain ⟨m,n,M,C,D,ok⟩ := statement_iff.mp EllipticLogarithm.solution
  let _ : small2.curve.IsElliptic := valid2.nonsingular
  let _ : small3.curve.IsElliptic := valid3.nonsingular
  let _ : small4.curve.IsElliptic := valid4.nonsingular
  let _ : small5.curve.IsElliptic := valid5.nonsingular
  obtain ⟨a,b,c,d,e,f,g⟩ := responses
  refine ⟨m,n,M,C,D,ok,check ok input2 a ?_,check ok input3 b ?_,check ok input4 c ?_,
    check ok input5 d ?_,check ok inputZeroBase e ?_,check ok inputZeroTarget f ?_,
    check ok inputZeroBoth g ?_⟩
  · exact ⟨order2,by decide,pk2⟩
  · exact ⟨order3,nonmember3⟩
  · exact ⟨order4,by decide,pk4⟩
  · exact ⟨order5,by decide,one_smul ℕ P5⟩
  · exact zero_base pn2
  · exact ⟨order2,by decide,zero_nsmul P2⟩
  · exact ⟨addOrderOf_zero,by decide,zero_nsmul (0 : small2.curve.Point)⟩

/-- The seven exact equalities in Mathlib's ordinary partial evaluator. -/
theorem literal_eval :
    ∃ (m n : ℕ) (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D : ℕ),
      solves M C D ∧
      TM0.eval M (tape m request2) = Part.some (ListBlank.mk (tape m response2)) ∧
      TM0.eval M (tape m request3) = Part.some (ListBlank.mk (tape m response3)) ∧
      TM0.eval M (tape m request4) = Part.some (ListBlank.mk (tape m response4)) ∧
      TM0.eval M (tape m request5) = Part.some (ListBlank.mk (tape m response5)) ∧
      TM0.eval M (tape m requestZeroBase) = Part.some (ListBlank.mk (tape m responseZeroBase)) ∧
      TM0.eval M (tape m requestZeroTarget) = Part.some (ListBlank.mk (tape m responseZeroTarget)) ∧
      TM0.eval M (tape m requestZeroBoth) = Part.some (ListBlank.mk (tape m responseZeroBoth)) := by
  obtain ⟨m,n,M,C,D,ok,a,b,c,d,e,f,g⟩ := literal
  exact ⟨m,n,M,C,D,ok,checked_eval a,checked_eval b,checked_eval c,
    checked_eval d,checked_eval e,checked_eval f,checked_eval g⟩

#print axioms literal
#print axioms literal_eval
#print axioms outside4
#print axioms card4
#print axioms signed5
#print axioms lengths
#print axioms compact_comparison

end EllipticLogarithm.FixedLiteral
