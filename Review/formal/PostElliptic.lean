import Review.formal.PostBuild
import Review.formal.GroupRAMUniversality
import Review.formal.GroupRAMGrowth

/-!
# Uniform deterministic single-tape computation of elliptic logarithms
All binary strings below are left-to-right and self-delimiting.
The tape head starts and stops on the initial mark. At most S+1 tape
positions can be visited, including the mark and the entire input.
-/
namespace ECDLP.Conclusion
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
open ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open ECDLP.BitStacks (binaryWord wire sym)
open ECDLP.Verified ECDLP.Post WeierstrassCurve Turing

def query (record : Problem → Data) (x : Problem) := binaryWord (record x)
def reply (a : Answer) := binaryWord (answerData a)

theorem reply_unique : Function.Injective reply :=
  BitStacks.binary_injective.comp answerData_injective

theorem query_unique : Function.Injective (query Problem.input) :=
  BitStacks.binary_injective.comp Problem.input_injective

theorem header_unique : Function.Injective (query Problem.header) :=
  BitStacks.binary_injective.comp Problem.header_injective

def Within (T : Binary) (C D b : ℕ) (x : List Bool) (a : Answer) :=
  ∃ t S : ℕ, T.Runs x (reply a) t S ∧ t ≤ 2^(C*width b) ∧ S+1 ≤ (b+1)^D

theorem Within.mono {T : Binary} {C D b n : ℕ} {x : List Bool} {a : Answer}
    (v : Within T C D b x a) (p : b ≤ n) : Within T C D n x a := by
  obtain ⟨t,S,h,u,z⟩ := v
  exact ⟨t,S,h,u.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (width_mono p))),z.trans (Nat.pow_le_pow_left (Nat.succ_le_succ p) D)⟩

theorem Within.read {T : Binary} {C D b : ℕ} {x : List Bool} {a : Answer}
    (v : Within T C D b x a) (a' : Answer) :
    ListBlank.mk (T.code (reply a')) ∈ TM0.eval T.M (T.code x) ↔ a'=a := by
  obtain ⟨_,_,h,_⟩ := v
  exact ⟨fun w => reply_unique (h.unique w).symm,fun e => e.symm ▸ h.evaluates⟩

def Implements (record : Problem → Data) (T : Binary) (C D : ℕ) : Prop :=
  ∀ x : Problem, ∃ a : Answer, Solved x.P x.Q a ∧ Within T C D (b x) (query record x) a

theorem on_records {env : Env Problem} (scale : env.s=Problem.scale)
    (p : AnswerE env Problem.answer) : ∃ T C D, Implements env.arg T C D := by
  obtain ⟨T,t,m,u,v,l⟩ := Post.compile p
  rw [scale] at u v
  obtain ⟨C,h⟩ := time_bound u
  obtain ⟨D,g⟩ := space_bound v
  refine ⟨T,C,D,fun x => ⟨x.answer,x.correct,t x,m x,l x,h x,?_⟩⟩
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<5)) (g x)

theorem compact : ∃ T C D, Implements Problem.input T C D :=
  on_records (env:=Problem.env) rfl uniform

theorem with_header : ∃ T C D, Implements Problem.header T C D :=
  on_records (env:=Problem.headerEnv) rfl withHeader

/-- The padded records give the same bound in actual input length,
with the same machine and constants as for field length. -/
theorem by_length : ∃ T C D, Implements Problem.header T C D ∧
    ∀ x : Problem, ∃ a : Answer, Solved x.P x.Q a ∧
      Within T C D (query Problem.header x).length (query Problem.header x) a := by
  obtain ⟨T,C,D,h⟩ := with_header
  refine ⟨T,C,D,h,fun x => ?_⟩
  obtain ⟨a,v,t⟩ := h x
  exact ⟨a,v,t.mono (length_bounds x).1⟩

#print axioms compact
#print axioms by_length

end ECDLP.Conclusion
