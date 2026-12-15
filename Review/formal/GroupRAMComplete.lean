import Review.formal.GroupRAMSchoof
import Review.formal.TateRAMBoxes
import Review.formal.RAMSharp

/-!
# Uniform group, marker and numerical composition

The denotational answer and its mathematical specification require
no premise. The fixed-program synthesis below is parameterized only
by the first-order implementation of rational frame reduction.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.RadixBox

def decodeAnswer (d : Data) : Answer :=
  ⟨d.first.num,if d.second.num=0 then none else some (d.second.num-1)⟩

theorem decode_answer (a : Answer) : decodeAnswer (answerData a) = a := by
  rcases a with ⟨n,_|k⟩ <;> rfl

theorem answerData_injective : Function.Injective answerData :=
  Function.LeftInverse.injective decode_answer

namespace Problem

noncomputable def answer (i : Problem) : Answer := PolynomialField.answer i.P i.Q

theorem correct (i : Problem) : Solved i.P i.Q i.answer :=
  PolynomialField.answer_correct i.P i.Q

theorem oracle (o : OracleE Numerics.sharp) : AnswerE env answer :=
  (Tate.Uniform.boxPlan o).solve

theorem computed (r : ReductionE) : AnswerE env answer := oracle (sharpE r)

/-- One finite command for every valid input, with no auxiliary advice. -/
theorem uniform (r : ReductionE) :
    ∃ c : Cmd, (∀ i : Problem, Solved i.P i.Q (decodeAnswer (c.eval i.input).out)) ∧
      Subexp scale (fun i => (c.eval i.input).ticks) ∧
      Poly scale (fun i => (c.eval i.input).peak) := by
  obtain ⟨c,h,t,p⟩ := computed r
  refine ⟨c,fun i => ?_,t,p⟩
  have u : (c.eval i.input).out = answerData i.answer := h i
  rw [u,decode_answer]
  exact i.correct

end Problem
end ECDLP.RAM
