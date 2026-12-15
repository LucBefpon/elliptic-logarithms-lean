import Review.formal.NumericalDispatch

/-!
# Uniformity of the chosen gain, reduction price and short setup loops
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open Scalar
variable {ι : Type} {s : Scale ι} {d n t k u a b e r j : ι → ℕ}
variable {q : ι → Fee}

local macro "polyfee" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

variable (D : Reduction)

theorem growth_init (p : Poly s d) (h : Poly s a) :
    Poly s (fun i => initBits (d i) (a i)) := by
  unfold initBits initScalar dotBits
  polyfee

theorem growth_frame (p : Poly s d) (h : Poly s a) :
    Poly s (fun i => frameLimit (d i) (a i)) := by
  unfold frameLimit
  apply p.frame
  unfold controlBits
  polyfee

theorem growth_gain (p : Poly s d) (h : Poly s a) :
    Poly s (fun i => gainLimit (d i) (initBits (d i) (a i))) := by
  have u := p.tag (growth_init p h)
  unfold gainLimit
  polyfee

theorem growth_every (p : SmallDim s d) (w : Poly s n) (h : Poly s t) (v : Poly s a) :
    Affordable s (fun i => everyGain (d i) (n i) (t i) (a i)) := by
  let f : ι → ℕ := fun i => gainLimit (d i) (initBits (d i) (a i))
  let h₁ (z : Child f) := z.1
  have l := pick_poly (growth_gain p.poly v)
  unfold everyGain
  refine upper_growth (n:=f) ?_
  exact growth_core (pull_dim p h₁) (pull w h₁) l (pull h h₁)
    (pull (growth_init p.poly v) h₁) (pull (growth_frame p.poly v) h₁)

theorem growth_dispatch (p : SmallDim s d) (w : Poly s n) (h : Poly s t) (v : Poly s a) :
    Affordable s (fun i => dispatchFee D (d i) (n i) (t i) (a i)) := by
  have l := growth_frame p.poly v
  have g := D.growth p (v.add v) l
  have t := p.poly
  have u := t.moves l
  exact (growth_every p w h v).before g.time g.space g.word
    (show Poly s (fun i => routeSlots (d i) (frameLimit (d i) (a i))) by
      unfold routeSlots
      polyfee)

theorem growth_prepare (p : SmallDim s d) (w : Poly s n) (h : Poly s t) (v : Poly s a) :
    Affordable s (fun i => prepareFee D (d i) (n i) (t i) (a i)) := by
  have g := growth_dispatch D p w h v
  have u := p.poly
  have i := growth_init u v
  have c : Poly s (fun i => commonTime (d i)) := by unfold commonTime rowsTime rowTime foldTime;polyfee
  have a₁ : Poly s (fun i => commonWord (d i) (initBits (d i) (a i))) := by
    unfold commonWord rowsWord rowWord foldWord
    polyfee
  have c₀ : Poly s (fun i => controlTime (d i)) := by unfold controlTime foldTime;polyfee
  have a₂ : Poly s (fun i => controlWord (d i) (a i)) := by unfold controlWord foldWord;polyfee
  have t₀ : Poly s (fun i => initTime (d i)) := by
    unfold initTime packetTime innerTime foldTime
    polyfee
  have a₃ : Poly s (fun i => initWord (d i) (a i)) := by
    unfold initWord initScalar innerWord foldWord dotBits
    polyfee
  have l : Poly s (fun i => packetSlots (d i)) := by unfold packetSlots QPacket.count;polyfee
  exact ((g.scalar c a₁ (Bound.lit _ 2)).scalar c₀ a₂ (Bound.lit _ 2)).scalar t₀ a₃ l

end ECDLP.Numerics.Cost
