import Review.formal.RAMOracle
import Review.formal.RationalWord
import Review.formal.GaussTables

/-!
# Interface for the first-order reduction to scalar Fourier moves
The word and the two integral basis matrices are explicit outputs.
The input contains positive widths, the symmetric phase and a bound
on the selected frame. It contains no packet or analytic witness.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}

open ECDLP.Gauss Matrix
open scoped Matrix

def moveData {n : ℕ} : Move (Fin n) → Data
  | .all => .n 0
  | .one i => .pair (.n 0) (.n i.val)
  | .shear K _ => .pair (.n 1) (matrixData encI K)

def wordData {n : ℕ} (l : QPacket.Word n) := pack (l.map moveData)

abbrev MoveE (e : Env ι) {d : ι → ℕ} (m : ∀ i, Move (Fin (d i))) :=
  Build e (fun i => moveData (m i))

abbrev WordE (e : Env ι) {d : ι → ℕ} (L : ∀ i, QPacket.Word (d i)) :=
  Build e (fun i => wordData (L i))

def ReductionE : Prop :=
  ∀ {ι : Type} {e : Env ι} {d B : ι → ℕ} {w : ∀ i, Fin (d i) → ℚ}
    {M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ},
    NatE e d → SmallDim e.s d → NatE e B → QVecE e w → QMatE e M →
    (∀ i j, w i j ≠ 0) → (∀ i, (M i)ᵀ = M i) →
    (∀ i, (Quotient.Ambient.cachedFrame (w i) (M i)).Bounded (B i)) →
    let F i := Quotient.Ambient.cachedFrame (w i) (M i)
    let L i := (F i).select (B i)
    let U i := ((F i).eval (L i)).pᵀ
    WordE e L ∧ ZMatE e U ∧ ZMatE e (fun i => QPacket.inverse (U i))

end ECDLP.RAM

