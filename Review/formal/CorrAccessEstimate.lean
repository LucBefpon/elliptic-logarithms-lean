import Review.formal.CorrAccess

/-!
# Oracle access for one restricted correlation estimate

For each pair of frequency tuples, two geometric sums per axis give the
coefficients on each side. One additional box per parity vector evaluates
the shifted phase. This counts repeated queries separately.
-/

namespace Correlation.Reduction
open Finset Window
set_option autoImplicit false

def estimateCost (d p : ℕ) := (32*p+1)^d * ((32*p+1)^d * (d*2 + d*2 + 2^d))

variable {d p R : ℕ}

private theorem geom_access (b : Budget d p R) (i : Fin d) (s B : ℕ)
    (hB : B ≤ 2^side R) (a k : ℤ) :
    Access (fun O : Oracle d p => geom O i s B a k) 1 :=
  Access.box b _ _ (geometricMatrix i p s a k)
    (geometric_cap i b.width hB) (geometric_cap i b.width Nat.one_le_two_pow)

private theorem coeffs_access (b : Budget d p R) {X : Packet d} (hx : Allowed p R X)
    (i : Fin d) (k : ℤ) : Access (fun O : Oracle d p => coeffs O X i k) 2 := by
  have hp : 0 < p := by have := b.ord; have := b.pos; omega
  have hc : p * X.scale i ≤ 2^side R :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (show 0 < 16 by decide))).trans
      (hx.2.2.2 i)
  have hs : X.scale i ≤ 2^side R := (Nat.le_mul_of_pos_left _ hp).trans hc
  exact (geom_access b i (X.scale i) (X.len i) ((hx.2.1 i).2.trans hc) (X.start i) k).zip
    (geom_access b i (X.scale i) (X.scale i) hs 0 k) (roundedCoefficient p (X.scale i))

private theorem weighted_access (b : Budget d p R) {X : Packet d} (hx : Allowed p R X)
    (k : Vec d) : Access (fun O : Oracle d p => weighted O X k) (d*2) :=
  Access.times (fun O i => coeffs O X i (k i)) fun i => coeffs_access b hx i (k i)

private theorem parity_access (b : Budget d p R) (D : Fin d → Polar.Axis)
    (hc : ∀ i, 2*(D i).w + 2*(D i).v - 1 ≤ (2:ℤ)^side R)
    (M : Polar.Bits (Fin d) → Table d) :
    Access (fun O : Oracle d p => ∑ r : Polar.Bits (Fin d), Polar.rationalBox p O
      (Polar.paddedInterval (Polar.sumAP D r)) (Polar.paddedInterval (Polar.diffAP D r)) (M r))
      (2^d) := by
  have h (r : Polar.Bits (Fin d)) (_ : r ∈ univ) :=
    Access.box b _ _ (M r)
      (Polar.paddedInterval_cap b.width (Polar.sumAP D r)
        (fun i => ((D i).widths (r i)).1.trans (hc i)))
      (Polar.paddedInterval_cap b.width (Polar.diffAP D r)
        (fun i => ((D i).widths (r i)).2.trans (hc i)))
  have ha := Access.sum univ (fun O r => Polar.rationalBox p O
    (Polar.paddedInterval (Polar.sumAP D r)) (Polar.paddedInterval (Polar.diffAP D r)) (M r)) h
  rw [card_univ, Polar.parity_count, Fintype.card_fin, mul_one] at ha
  exact ha

private theorem tuple_access {n : ℕ} (X : Packet d) (f : Oracle d p → Vec d → Cq)
    (h : ∀ k, Access (fun O => f O k) n) :
    Access (fun O => ∑ k ∈ (modes p X).tuples, f O k) ((32*p+1)^d*n) := by
  have hc := (modes p X).tuple_bound (32*p+1) (fun i =>
    (Polar.window_band p X.scale X.len X.start i).trans_le (min_le_right _ _))
  rw [Fintype.card_fin] at hc
  exact (Access.sum _ f (fun k _ => h k)).weaken (Nat.mul_le_mul_right _ hc)

private theorem evaluate_access (b : Budget d p R) (A : Form d) (X Y : Packet d)
    (hx : Allowed p R X) (hy : Allowed p R Y) (D : Fin d → Polar.Axis)
    (hc : ∀ i, 2*(D i).w + 2*(D i).v - 1 ≤ (2:ℤ)^side R) :
    Access (fun O : Oracle d p => evaluate A O D X Y) (estimateCost d p) := by
  unfold estimateCost
  dsimp only [evaluate]
  refine tuple_access X _ fun k => tuple_access Y _ fun l => ?_
  have hw := (weighted_access b hx k).zip (weighted_access b hy l)
    (fun u v => pairMul u (starQ v))
  exact hw.zip (parity_access b D hc (fun r =>
    Polar.queryMatrix D r A (X.linear + (modes p X).shift k)
      (Y.linear + (modes p Y).shift l) X.constant Y.constant)) pairMul

/-- Every branch of the estimator has a legal decision tree, including its
constant fallback on inadmissible pairs. No symmetry or accuracy is used. -/
theorem estimate_access (b : Budget d p R) (A : Form d) (X Y : Packet d) (e : Fin d → ℕ) :
    Access (fun O : Oracle d p => estimate A O R X Y e) (estimateCost d p) := by
  by_cases h : 0 < p ∧ Allowed p R X ∧ Allowed p R Y ∧ Near X Y
  · obtain ⟨hp,hx,hy,hn⟩ := h
    let D := axes e hp hx hy hn
    have hw (i : Fin d) : (D i).w = ↑(p*X.scale i) := by
      simp only [D, axes, Polar.Axis.ofScales, Nat.cast_mul]
    have hc (i : Fin d) : 2*(D i).w + 2*(D i).v - 1 ≤ (2:ℤ)^side R := by
      have hi := Polar.window_width_cap D hw (N := 2^side R) hx.2.2.2 i
      rw [Nat.cast_pow, Nat.cast_ofNat] at hi
      exact hi
    have he : (fun O : Oracle d p => estimate A O R X Y e) =
        fun O => evaluate A O D X Y := funext fun O => estimate_value A O hp hx hy hn e
    rw [he]
    exact evaluate_access b A X Y hx hy D hc
  · have he : (fun O : Oracle d p => estimate A O R X Y e) = fun _ => (0,0) := by
      funext O
      unfold estimate
      rw [dite_eq_right h]
    rw [he]
    exact Access.pure _ _

end Correlation.Reduction
