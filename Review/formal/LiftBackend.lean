import Review.formal.LiftRadix

/-!
# Replacing the marked finite boxes by auxiliary branch coefficients
Neither orders nor membership proofs are supplied to these implementations.
An unpromised public instance is allowed arbitrary auxiliary replies.
-/
namespace ECDLP.Clear.Radix
set_option autoImplicit false
open ECDLP.Parameters ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox

variable {K : Type} [Field K] [DecidableEq K] {b p : ℕ}
  {W : WeierstrassCurve.Affine K} {extra : ℕ → ℕ → ℕ}

abbrev One (b : ℕ) (extra : ℕ → ℕ → ℕ) :=
  BoxFeeds (Axis (dim b)) (single b extra).cut (single b extra).bits

abbrev Two (b : ℕ) (extra : ℕ → ℕ → ℕ) :=
  BoxFeeds (Axes (dim b)) (pair b extra).cut (pair b extra).bits

structure Source (b : ℕ) (extra : ℕ → ℕ → ℕ) (W : WeierstrassCurve.Affine K) where
  one : ℕ → ℕ → W.Point → Digits b → Digits b → One b extra
  two : ℕ → ℕ → W.Point → W.Point → Digits b → Digits b → Two b extra

variable (L : BasisLift K b) (src : Source b extra W)
noncomputable section

def backend (p : ℕ) : BoxBackend b W where
  order n D P _ lo B :=
    (single b extra).evaluate L p (Signed.half n P) (Signed.half n P) (orderMap _ D)
      (src.one n D P lo B)
  logarithm n D P Q _ lo B :=
    (pair b extra).evaluate L p (Signed.half n P) (Signed.half n Q) (logMap _ D)
      (src.two n D P Q lo B)

structure Accurate (L : BasisLift K b) (src : Source b extra W) (p : ℕ) : Prop where
  one : ∀ {n D} (hb : 0 < b) (a : RadixData b p n D) (P : W.Point)
    {lo B : Digits b} (h : ValidBox D lo B),
    ExactFeeds (orderRequest hb a h)
      ((single b extra).table L (Signed.half n P) (Signed.half n P) (orderMap _ D))
      (src.one n D P lo B)
  two : ∀ {n D} (hb : 0 < b) (a : RadixData b p n D) (P Q : W.Point)
    {lo B : Digits b} (h : ValidBox D lo B),
    ExactFeeds (logRequest hb a h)
      ((pair b extra).table L (Signed.half n P) (Signed.half n Q) (logMap _ D))
      (src.two n D P Q lo B)

theorem boxes [CharP K p] (hb : 0 < b) (good : Accurate L src p) :
    ExactBoxes p (backend L src p) := by
  constructor
  · intro n D a _ P hp pn free _ _ lo B h
    rw [Finset.sum_subtype _ (p:=fun v => v ∈ Poisson.box lo B) (fun _ => Iff.rfl)]
    exact Plan.result (orderMap _ D) (order_input a hp pn)
      (order_small free _) (single b extra) p L (orderRequest hb a h)
      (card a h) (chooseRecipe (orderPicker _) (precision _)) (good.one hb a P h)
  · intro n D a _ P Q hp hq pn qn free member _ _ lo B h
    rw [Finset.sum_subtype _ (p:=fun v => v ∈ Poisson.box lo B) (fun _ => Iff.rfl)]
    exact Plan.result (logMap _ D) (log_input a hp hq pn qn free member)
      (log_small free) (pair b extra) p L (logRequest hb a h)
      (card a h) (chooseRecipe (logPicker _) (precision _)) (good.two hb a P Q h)

theorem solver [CharP K p] {P Q : W.Point} {n : ℕ}
    (hb : 0 < b) (prime : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : W.Point → W.Point → Option ℕ}
    (digit : Signed.threshold b (horizon b) < p → DigitSpec p pDigit)
    (good : Accurate L src p) :
    let answer := Signed.Guarded.solve b p n pDigit (backend L src p).queries P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  box_contract hb prime pos size hp hq digit (boxes L src hb good)

end
end ECDLP.Clear.Radix
