import Review.formal.ClearProduct

/-!
A certificate polynomial for each summand, with a shared multiplier
independent of the argument. The full sum may contain vastly more
terms than the mass bound. We retain that count separately.
-/
namespace ECDLP.Clear.Model
set_option autoImplicit false
open ECDLP.Tate MathProofs.EllipticThreshold.ThetaMarker
variable {I J Y : Type} [DecidableEq I] [Fintype I] {R : J → Type}
  [∀ j, CommRing (R j)] (M : (j : J) → Model I (R j))

def height (I : Type) [Fintype I] (k l d : ℕ) := 20*Fintype.card I+55+2*bill I k l d

def budget (I : Type) [Fintype I] (k l d : ℕ) := 2^height I k l d

theorem height_eq (I : Type) [Fintype I] (k l d : ℕ) :
    height I k l d = 38*Fintype.card I+18*k+18*l+10*d+113 := by
  unfold height bill gateCost cost
  omega

theorem common (pick : Lattice.Picker I) (T : Tree) (g : I → ℤ) (x : Y → ℕ → I → ℤ)
    {D k l d : ℕ} (ok : T.Bounded D) (hd : D < 2^l)
    (dep : T.depthOK d) (short : T.leaves ≤ 2*d)
    (h : ∀ y, ∀ u ∈ Marker.code T, ∀ z ∈ u, Fits k g (x y) z) :
    ∃ w : Form (Key I), ∃ p : Y → Form (Key I),
      w.mass ≤ 2^(20*Fintype.card I+54) ∧
      (∀ j, IsUnit (w.eval (M j).env)) ∧
      (∀ y, (p y).mass ≤ budget I k l d) ∧
      (∀ j y, (p y).eval (M j).env =
        (w.eval (M j).env)^(2^bill I k l d) * total ((M j).gate g (x y)) T) := by
  let s := (pack M).scale pick
  obtain ⟨w,hw,ew⟩ := witness M s.bound
  have eh (y : Y) := witness M ((pack M).cleared pick ok hd dep short (h y))
  choose p hp ep using eh
  refine ⟨w,p,?_,?_,hp,?_⟩
  · rw [←(pack M).limit_eq pick]
    exact hw
  · intro j
    rw [ew j]
    exact Pi.isUnit_iff.mp s.unit j
  · intro j y
    rw [ep y j,ew j,Pi.mul_apply,Pi.pow_apply,total_pack]

end ECDLP.Clear.Model
