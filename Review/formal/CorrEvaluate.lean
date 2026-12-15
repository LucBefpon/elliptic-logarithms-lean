import Review.formal.CorrModes

/-!
# Build the restricted-correlation estimator

This is a finite expression in rational operations, finite sums and
oracle calls. The only calls on real-valued mathematical objects occur
in its specification and proof.
-/
noncomputable section
namespace Correlation.Reduction
open Finset Window
set_option autoImplicit false

variable {d p L R : ℕ}

def modes (p : ℕ) (X : Packet d) := Polar.windowModes p X.scale X.len X.start

def weighted (O : Oracle d p) (X : Packet d) (k : Vec d) :=
  times d fun i => coeffs O X i (k i)

def evaluate (A : Form d) (O : Oracle d p) (D : Fin d → Polar.Axis) (X Y : Packet d) : Cq :=
  let S := modes p X
  let T := modes p Y
  ∑ k ∈ S.tuples, ∑ l ∈ T.tuples,
    pairMul (pairMul (weighted O X k) (starQ (weighted O Y l)))
      (∑ r : Polar.Bits (Fin d), Polar.rationalBox p O
        (Polar.paddedInterval (Polar.sumAP D r)) (Polar.paddedInterval (Polar.diffAP D r))
        (Polar.queryMatrix D r A (X.linear + S.shift k) (Y.linear + T.shift l)
          X.constant Y.constant))

theorem evaluate_value (A : Form d) (O : Oracle d p) (D : Fin d → Polar.Axis)
    (X Y : Packet d) :
    pairVal (evaluate A O D X Y) =
    Polar.approxQueries D (modes p X) (modes p Y) A X.linear Y.linear X.constant Y.constant
      (asMasks O X) (asMasks O Y) (Polar.rationalQuery D p O) := by
  simp only [evaluate, pairVal_sum, pairVal_mul, starQ_val, weighted, times_val,
    Polar.approxQueries, Polar.paired, Polar.productMask, asMasks, Polar.rationalQuery]

def estimate (A : Form d) (O : Oracle d p) (R : ℕ) : Estimator d := by
  intro X Y e
  let _ : Decidable (0 < p ∧ Allowed p R X ∧ Allowed p R Y ∧ Near X Y) := by
    unfold Allowed Near
    infer_instance
  exact if h : 0 < p ∧ Allowed p R X ∧ Allowed p R Y ∧ Near X Y then
    evaluate A O (axes e h.1 h.2.1 h.2.2.1 h.2.2.2) X Y else (0,0)

theorem estimate_value (A : Form d) (O : Oracle d p) {X Y : Packet d}
    (hp : 0 < p) (hx : Allowed p R X) (hy : Allowed p R Y) (hn : Near X Y)
    (e : Fin d → ℕ) :
    estimate A O R X Y e = evaluate A O (axes e hp hx hy hn) X Y := by
  unfold estimate
  rw [dite_eq_left (show 0 < p ∧ Allowed p R X ∧ Allowed p R Y ∧ Near X Y from ⟨hp,hx,hy,hn⟩)]

theorem reliable (b : Budget d p R) (A : Form d) (hA : ∀ i j, A i j = A j i)
    (O : Oracle d p) : Reliable p R A (estimate A O R) := by
  intro X Y hx hy hn e _
  have hp : 0 < p := by have := b.ord; have := b.pos; omega
  let D := axes e hp hx hy hn
  have hw (i : Fin d) : (D i).w = ↑(p*X.scale i) := by
    simp only [D,axes,Polar.Axis.ofScales,Nat.cast_mul]
  have hv (i : Fin d) : (D i).v = ↑(p*Y.scale i) := by
    simp only [D,axes,Polar.Axis.ofScales,Nat.cast_mul]
  have hd : 4*Fintype.card (Fin d) ≤ R := by rw [Fintype.card_fin]; exact b.dim
  have cap : side R * (Fintype.card (Fin d)+1) ≤ 4*p := by
    rw [Fintype.card_fin]
    exact b.fits
  have count : 2^Fintype.card (Fin d) * (32*p+1)^(2*Fintype.card (Fin d)) ≤ 2^(3*R) := by
    rw [Fintype.card_fin]
    exact b.count
  have hq := Polar.rationalQuery_error D b.ord X.scale hw hx.2.2.1 hx.2.2.2
    b.pos hd b.width b.small cap O
  have safe := Polar.window_approx_error D b.ord X.scale Y.scale X.len Y.len hw hv
    (fun i => (hx.2.1 i).2) (fun i => (hy.2.1 i).2) hx.2.2.1 hy.2.2.1 b.pos hd count
    A hA X.linear Y.linear X.constant Y.constant (asMasks O X) (asMasks O Y)
    (Polar.rationalQuery D p O) (coeffs_accurate b O hx) (coeffs_accurate b O hy) hq
  rw [estimate_value A O hp hx hy hn, as_pair, evaluate_value, norm_sub_rev,
    to_polar A e hp hx hy hn]
  have ht : (Twist.tolerance R : ℝ) = (1/2:ℝ)^(10*R) := by
    simp [Twist.tolerance]
  rw [ht]
  exact safe

end Correlation.Reduction
end
