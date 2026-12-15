import Review.formal.NumericalGrowth

/-!
# Cost interface for lattice reduction and word selection
Convert the widths and symmetric matrix into a symplectic frame, a
list of scalar moves, and the terminal integral change of basis. Both
budget exponents are public functions of the numerical input.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open Scalar
variable {ι κ : Type*} {s : Scale ι} {d n t k u a b e r j : ι → ℕ}
variable {q : ι → Fee}

open Matrix
open scoped Matrix

structure Route (d : ℕ) where
  frame : Frame (Fin d)
  word : QPacket.Word d
  basis : QPacket.ZMat d

abbrev SymInput (d : ℕ) := Matrix (Fin d) (Fin d) ℚ

def route {d : ℕ} (w : Vec d) (M : SymInput d) (B : ℕ) : Route d :=
  let F := Ambient.cachedFrame w M
  let L := F.select B
  ⟨F,L,(F.eval L).pᵀ⟩

structure Price where
  time : ℕ
  space : ℕ
  word : ℕ

structure Reasonable (s : Scale ι) (q : ι → Price) : Prop where
  time : Subexp s (fun i => (q i).time)
  space : Poly s (fun i => (q i).space)
  word : Poly s (fun i => (q i).word)

structure Reduction where
  run : ∀ {d : ℕ}, Vec d → SymInput d → ℕ → ℕ → ℕ → Run (Route d)
  price : ℕ → ℕ → ℕ → Price
  correct : ∀ {d : ℕ} {w : Vec d} {M : SymInput d} {B c h : ℕ},
    (∀ i, w i ≠ 0) → Mᵀ = M → Ambient.Input w M (2^c) → Fits B h →
    (Ambient.cachedFrame w M).Bounded B →
    let p := price d c h
    Paid (run w M B c h) (route w M B) p.time p.space p.word
  growth : ∀ {ι : Type} {s : Scale ι} {d c h : ι → ℕ},
    SmallDim s d → Poly s c → Poly s h → Reasonable s (fun i => price (d i) (c i) (h i))

end ECDLP.Numerics.Cost
