import Review.formal.ClearPublic

/-!
# Clearing before the entire choice of specialization rings

A direct product gives identical formulas on an arbitrary small family.
To move the quantifier over formulas before that over *all* small models,
use a product indexed by the candidate formulas, with one hypothetical
counterexample per candidate. This avoids forming a product over all rings.
-/

namespace ECDLP.Clear
open ECDLP.Tate ECDLP.Tate.Lattice
open MathProofs.EllipticThreshold.ThetaMarker
set_option autoImplicit false

theorem universal {I Y : Type} [DecidableEq I] [Fintype I] (pick : Picker I)
    (T : Tree) (g : I → ℤ) (x : Y → ℕ → I → ℤ)
    {D k l d : ℕ} (ok : T.Bounded D) (hd : D < 2^l)
    (dep : T.depthOK d) (short : T.leaves ≤ 2*d)
    (h : ∀ y, ∀ u ∈ Marker.code T, ∀ z ∈ u, Fits k g (x y) z) :
    ∃ p : Y → Form (Key I), (∀ y, (p y).mass ≤ Model.budget I k l d) ∧
      ∀ (R : Type) [CommRing R] (M : Model I R) (y : Y),
        (p y).eval M.env = (common pick M.env)^(2^Model.bill I k l d) * total (M.gate g (x y)) T := by
  classical
  let F := {p : Y → Form (Key I) // ∀ y, (p y).mass ≤ Model.budget I k l d}
  by_contra hn
  have counter (p : F) : ∃ (R : Type) (_ : CommRing R) (M : Model I R) (y : Y),
      (p.1 y).eval M.env ≠ (common pick M.env)^(2^Model.bill I k l d) * total (M.gate g (x y)) T := by
    by_contra! all
    exact hn ⟨p.1,p.2,all⟩
  choose R rings M y bad using counter
  let _ : ∀ p, CommRing (R p) := rings
  obtain ⟨p,small,same⟩ := joint pick M T g x ok hd dep short h
  let q : F := ⟨p,small⟩
  exact bad q (same q (y q))

#print axioms universal

end ECDLP.Clear
