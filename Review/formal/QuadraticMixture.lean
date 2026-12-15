import Review.formal.Quadratic
import Review.formal.GridAtoms

/-!
The reduction from a sharp rational quadratic box sum to a finite, bounded
mixture of valid complete Gaussian packets. All coefficients of the
packets are obtained from rational data. The scalar weight of each packet
is at most one in magnitude.
-/

noncomputable section
namespace ECDLP.Quadratic
open Complex Matrix Gauss Gauss.Metric Poisson Finset
open scoped Real Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Quadratic ι) (s a : ι → ℝ)

theorem damped (x : ι → ℤ) :
    (p.packet s a).term x = (↑(∏ i, gauss (s i) (a i) (x i)):ℂ) * p.twist x := by
  let z := Packet.lattice x - a
  have factors :
      (∏ i, gauss (s i) (a i) (x i)) = Real.exp (-π * ∑ i, (z i / s i)^2) := by
    rw [mul_sum, Real.exp_sum]
    rfl
  change exp (-π * quad (p.gramian s) (cV z) +
    2*π*I*(((p.lin+p.mat *ᵥ a) ⬝ᵥ z+p.eval a : ℝ):ℂ)) = _
  rw [factors, ofReal_exp, twist, ←Complex.exp_add,p.complex_form, p.recenter a (Packet.lattice x)]
  change _ = exp (↑(-π * ∑ i, (z i / s i)^2:ℝ) + 2*π*I*
    ((z ⬝ᵥ p.mat *ᵥ z / 2 + (p.lin+p.mat *ᵥ a) ⬝ᵥ z + p.eval a:ℝ):ℂ))
  congr 1
  push_cast
  ring

variable (n : ℕ) (lo B : ι → ℤ)

def tiles (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  Fintype.piFinset (fun _ : ι => nodes n)

def tile (t : ι → Atom) : Packet ι :=
  p.packet (fun i => span n (B i) (t i)) (fun i => center (lo i) (B i) (t i))

def weight (n : ℕ) (t : ι → Atom) : ℂ := ↑(∏ i, amplitude n (t i))

def approximation : ℂ := ∑ t ∈ tiles ι n, weight n t * (p.tile n lo B t).theta

theorem tile_valid (hb : ∀ i, 0<B i) (t : ι → Atom) : (p.tile n lo B t).Valid :=
  p.valid (fun i => by exact_mod_cast span_pos n (hb i) (t i)) _

omit [DecidableEq ι] in
theorem weight_bound (t : ι → Atom) : ‖weight n t‖ ≤ 1 := by
  rw [weight,norm_real,Real.norm_eq_abs,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => amplitude_le _ _)

def limit (n : ℕ) := 1 + levels n * (8*(width n)^2)

theorem tile_count (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (tiles ι n).card ≤ (limit n)^(Fintype.card ι) := by
  simp only [tiles,Fintype.card_piFinset,prod_const,card_univ]
  exact Nat.pow_le_pow_left (node_count n) _

theorem distribute (hb : ∀ i, 0<B i) (x : ι → ℤ) :
    (smooth n lo B x:ℂ) * p.twist x =
      ∑ t ∈ tiles ι n, weight n t * (p.tile n lo B t).term x := by
  have mix (i : ι) := mixture n (lo i) (hb i) (x i)
  unfold smooth
  simp_rw [mix]
  rw [prod_univ_sum, ofReal_sum,sum_mul]
  refine sum_congr rfl (fun t _ => ?_)
  rw [tile, damped,prod_mul_distrib,ofReal_mul,mul_assoc]
  rfl

theorem mixture_eq (hb : ∀ i, 0<B i) :
    (∑' x, (smooth n lo B x:ℂ) * p.twist x) = p.approximation n lo B := by
  simp_rw [p.distribute n lo B hb]
  rw [Summable.tsum_finsetSum (fun t _ =>
      (Packet.summable (p.tile_valid n lo B hb t)).mul_left _)]
  simp only [approximation, Packet.theta,tsum_mul_left]

theorem sharp_box (dim : Fintype.card ι ≤ n) (hb : ∀ i, 0<B i)
    (size : ∀ i, B i ≤ 2^n) :
    ‖(∑ x ∈ box lo B, p.twist x) - p.approximation n lo B‖ ≤ 1/(2:ℝ)^(n+8) := by
  rw [←p.mixture_eq n lo B hb]
  exact (twisted n lo B dim hb size p.twist (fun x => (p.unit_twist x).le)).2

end ECDLP.Quadratic
