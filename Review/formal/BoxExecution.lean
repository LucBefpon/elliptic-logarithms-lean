import Review.formal.BoxScale
import Review.formal.BoxRequest

/-!
# The direct binary instance of the costed quadratic procedure
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM ECDLP.Numerics
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Numerics.Cost
open Finset Matrix
open scoped Matrix

namespace Request

theorem enough (q : Request) : 2 ≤ q.length := Nat.le_add_left ..

def schedule := scale enough lower

def env : Env Request :=
  ⟨schedule,data,⟨1,fun q => by rw [pow_one]; exact q.room⟩⟩

theorem small : SmallDim schedule d := ⟨1,fun _ => by rw [one_mul]; exact Nat.le_succ _⟩

theorem precision : Poly schedule t := by
  refine ⟨1,fun i => ?_⟩
  rw [pow_one]
  change i.t ≤ i.length
  unfold length
  omega

theorem compute (R : ReductionE) : Build env (fun i => answerData (respond i)) := by
  have a : Build env data := Build.arg env
  unfold data at a
  have h : NatE env d := a.fst
  have u : NatE env t := a.snd.fst
  have p : PhaseE env p := ⟨a.snd.snd.fst,a.snd.snd.snd.fst,a.snd.snd.snd.snd.fst⟩
  have b := a.snd.snd.snd.snd.snd
  exact evaluateE R h small b.fst b.snd p positive u precision

end Request

theorem resources {t s : Request → ℕ}
    (z : Subexp Request.schedule t) (u : Poly Request.schedule (fun i => s i + 1)) :
    ∃ C D : ℕ, ∀ i, t i ≤ i.length^(C*(i.d+1)) ∧ s i + 1 ≤ i.length^D := by
  obtain ⟨C,h⟩ := to_polynomial Request.enough Request.lower z
  obtain ⟨D,w⟩ := u
  exact ⟨C,D,fun i => ⟨h i,w i⟩⟩


end ECDLP.BoxSum

