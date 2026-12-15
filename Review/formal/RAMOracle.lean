import Review.formal.GaussRAMMatrix
import Review.formal.TateLaurentOracle

/-!
# Uniform program contract for a rational quadratic table
The period is an additional natural input. The program receives
the box endpoints and all entries of the symmetric phase as data.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}

open Poisson FourierBox
variable {e : Env ι} {d : ι → ℕ}

structure PhaseE (e : Env ι) {d : ι → ℕ} (p : ∀ i, Quadratic (Fin (d i))) : Prop where
  mat : QMatE e (fun i => (p i).A)
  lin : QVecE e (fun i => (p i).b)
  scalar : RatE e (fun i => (p i).c)

theorem PhaseE.lift {f : Env κ} {r : κ → ι} {p : ∀ i, Quadratic (Fin (d i))}
    (a : PhaseE e p) (w : Over e f r) : PhaseE f (fun j => p (r j)) :=
  ⟨a.mat.lift w,a.lin.lift w,a.scalar.lift w⟩

def OracleE (g : TableOracle) : Prop :=
  ∀ {ι : Type} {e : Env ι} {d T : ι → ℕ} {lo B : ∀ i, Fin (d i) → ℤ}
    {p : ∀ i, Quadratic (Fin (d i))},
    NatE e d → SmallDim e.s d → NatE e T → ZVecE e lo → ZVecE e B → PhaseE e p →
    (∀ i j, 0 < B i j) → (∀ i j k, |(p i).A j k| ≤ 2) →
    IntE e (fun i => g (lo i) (B i) (T i) (p i))

end ECDLP.RAM

