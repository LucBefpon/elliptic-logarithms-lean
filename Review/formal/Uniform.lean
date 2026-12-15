import Review.formal.GaussRAMReduction
import Review.formal.GroupRAMComplete
import Review.formal.GroupRAMHeader
import Review.formal.BitCorrect
import Review.formal.ChargedAsymptotic

/-!
# A single deterministic finite-control machine for elliptic logarithms

The input is a polynomial basis, a nonsingular long Weierstrass equation
and two rational points. The field and point promises are hypotheses on
the represented instance. There is no computation witness on the input.
The output encodes the order and the least logarithm or nonmembership.
All physical stacks other than this output are empty upon termination.
-/
namespace ECDLP.Verified
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
open ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open ECDLP.BitStacks.FiniteControl
open ECDLP.BitStacks (binaryWord wire sym)

theorem uniform : AnswerE Problem.env Problem.answer := Problem.computed reductionE

theorem withHeader : AnswerE Problem.headerEnv Problem.answer :=
  Build.lift (r:=id) uniform Problem.discardHeader

def b (x : Problem) := bits x.F.q

theorem cardinality (x : Problem) : Nat.card x.F.K = x.F.q := PolynomialField.size x.F.c

theorem field_bits (x : Problem) : b x = bits (Nat.card x.F.K) := by rw [cardinality];rfl

theorem time_bound {t : Problem → ℕ} (q : Subexp Problem.scale t) :
    ∃ C : ℕ, ∀ x, t x ≤ 2^(C*width (b x)) := by
  obtain ⟨k,h⟩ := q.explicit
  refine ⟨k*2,fun x => (h x).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Certification.shift (b x) (Nat.succ_pos _)))

theorem space_bound {t : Problem → ℕ} (q : Poly Problem.scale t) :
    ∃ A : ℕ, ∀ x, 5*t x ≤ (b x+1)^A := by
  obtain ⟨k,h⟩ := (Bound.lit _ 5).mul q
  refine ⟨2*k,fun x => (h x).trans ?_⟩
  rw [pow_mul]
  have p : 0 < b x := Nat.succ_pos _
  exact Nat.pow_le_pow_left (show b x+1+1 ≤ (b x+1)^2 by nlinarith) _

def input (record : Problem → Data) (x : Problem) := (binaryWord (record x)).map sym
def output (a : Answer) := (binaryWord (answerData a)).map sym

theorem output_injective : Function.Injective output := by
  intro a b h
  simp only [output,BitStacks.binary_wire] at h
  exact answerData_injective (BitStacks.wire_injective h)

def Meets (record : Problem → Data) (T : Machine) (C A : ℕ) : Prop :=
  ∀ x : Problem, ∃ a : Answer, Solved x.P x.Q a ∧
    T.Realizes (input record x) (output a) (2^(C*width (b x))) ((b x+1)^A/5)

theorem on_records {env : Env Problem} (scale : env.s=Problem.scale)
    (p : AnswerE env Problem.answer) :
    ∃ (T : Machine) (C A : ℕ), Meets env.arg T C A := by
  obtain ⟨T,t,m,u,v,l⟩ := BitStacks.realize p
  rw [scale] at u v
  obtain ⟨C,h⟩ := time_bound u
  obtain ⟨A,g⟩ := space_bound v
  refine ⟨T,C,A,fun x => ⟨x.answer,x.correct,?_⟩⟩
  simp only [input,output,BitStacks.binary_wire]
  exact (l x).grow (h x) ((Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    (by rw [Nat.mul_comm]; exact g x))

/-- The same finite machine and constants work for all valid inputs. -/
theorem deterministic : ∃ (T : Machine) (C A : ℕ), Meets Problem.input T C A :=
  on_records (env:=Problem.env) rfl uniform

/-- A redundant field-cardinality header can also be used. -/
theorem deterministic_header : ∃ (T : Machine) (C A : ℕ), Meets Problem.header T C A :=
  on_records (env:=Problem.headerEnv) rfl withHeader

#print axioms deterministic
#print axioms deterministic_header

end ECDLP.Verified

