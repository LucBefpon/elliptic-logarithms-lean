import Review.formal.GridTail

/-!
The finite windows and the one-dimensional refinement formula.
Only windows of polynomial length will be used by the actual correction
algorithm. The long inner grid serves as a telescoping reference.
-/

namespace ECDLP.Poisson
open Finset Real

def line (m : ℤ) := Ico (0:ℤ) m
def window (L r : ℤ) := Ico (2*r-L) (2*r+L)
def domain (m L : ℤ) := Ico (-L) (2*m+L)
def band (m L : ℤ) := window L 0 ∪ window L m

/-- The candidates for a single coefficient can be found locally. -/
def localRange (m L s : ℤ) :=
  (Icc (s/2-L) (s/2+L)).filter (fun r => r ∈ line m ∧ s ∈ window L r)

theorem local_eq (m L s : ℤ) : localRange m L s = (line m).filter (fun r => s ∈ window L r) := by
  ext r
  simp only [localRange, window, mem_filter, mem_Icc, mem_Ico]
  constructor
  · exact And.right
  · rintro ⟨hm,lo,hi⟩
    exact ⟨⟨by omega, by omega⟩, hm, lo, hi⟩

theorem local_card (m L s : ℤ) : (localRange m L s).card ≤ 2*L.toNat+1 := by
  unfold localRange
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  omega

theorem band_card (m L : ℤ) : (band m L).card ≤ 4*L.toNat := by
  refine (card_union_le (window L 0) (window L m)).trans ?_
  rw [window,window,Int.card_Ico,Int.card_Ico]
  omega

theorem window_sub {m L r : ℤ} (h : r ∈ line m) : window L r ⊆ domain m L := by
  intro s hs
  simp only [line, window, domain, mem_Ico] at *
  omega

theorem band_sub {m : ℤ} (L : ℤ) (h : 0 ≤ m) : band m L ⊆ domain m L := by
  intro s hs
  simp only [band, window, domain, mem_Ico, mem_union] at *
  omega

theorem fine_sub (m : ℤ) {L : ℤ} (h : 0 ≤ L) : line (2*m) ⊆ domain m L := by
  intro s hs
  simp only [line,domain,mem_Ico] at *
  omega

theorem interior {m L s : ℤ} (hs : s ∈ domain m L) (hb : s ∉ band m L)
    :
    s ∈ line (2*m) ∧ ∀ r : ℤ, r ∉ localRange m L s → L ≤ |s-2*r| := by
  rw [local_eq]
  simp only [line, domain, band, window, mem_union, mem_filter, mem_Ico, le_abs] at *
  constructor
  · constructor <;> omega
  intro r hr
  omega

theorem outside {L r s : ℤ} (hs : s ∉ window L r) : L ≤ |s-2*r| := by
  simp only [window,mem_Ico,le_abs] at *
  omega

/-- A common witness for the two Gaussian grids used during refinement. -/
structure Scale where
  k : ℝ
  R : ℝ
  L : ℤ
  large : 8 ≤ k
  lower : k/2 ≤ R
  square : 4*R^2 = 3*k^2
  wide : 2*k*R ≤ (L:ℝ)

namespace Scale
variable (p : Scale)

theorem kp : 0 < p.k := by linarith [p.large]
theorem rp : 0 < p.R := by linarith [p.large, p.lower]
theorem lp : 0 ≤ p.L := by
  exact_mod_cast ((mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) p.kp) p.rp).le.trans p.wide)

noncomputable def weight (r s : ℤ) : ℝ :=
  bell (((r:ℝ)-(s:ℝ)/2)/p.R)/p.R

theorem far {s r : ℤ} (hs : p.L ≤ |s-2*r|) :
    p.k^2 ≤ (((r:ℝ)-(s:ℝ)/2)/p.R)^2 := by
  have w : 2 * p.k * p.R ≤ |(s:ℝ)-2*r| :=
    p.wide.trans (by exact_mod_cast hs)
  have w2 : (2 * p.k * p.R)^2 ≤ ((s:ℝ)-2*r)^2 := by
    rw [←sq_abs ((s:ℝ)-2*r)]
    exact pow_le_pow_left₀ (by have := p.kp; have := p.rp; positivity) w _
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos p.rp)]
  nlinarith

theorem identity (r s : ℤ) (u : ℝ) :
    (((r:ℝ)-u)/p.k)^2 + (((s:ℝ)-((r:ℝ)+3*u)/2)/p.R)^2 =
    (((r:ℝ)-(s:ℝ)/2)/p.R)^2 + (((s:ℝ)-2*u)/p.k)^2 := by
  have kr := p.kp.ne'
  have rr := p.rp.ne'
  field_simp
  linear_combination ((r:ℝ)-s+u)*((r:ℝ)+s-3*u) * p.square

theorem factor (r s : ℤ) (u : ℝ) :
    bell (((r:ℝ)-u)/p.k)*bell (((s:ℝ)-((r:ℝ)+3*u)/2)/p.R)/p.R =
    p.weight r s * bell (((s:ℝ)-2*u)/p.k) := by
  rw [weight, div_mul_eq_mul_div]
  congr 1
  unfold bell
  rw [←exp_add, ←exp_add, ←mul_add, ←mul_add, p.identity]

theorem refine_one (r : ℤ) (u : ℝ) :
    |bell (((r:ℝ)-u)/p.k) -
      ∑ s ∈ window p.L r, p.weight r s * bell (((s:ℝ)-2*u)/p.k)| ≤
      8 * exp (-p.k) * bell (((r:ℝ)-u)/(2*p.k)) := by
  simp_rw [←p.factor r _ u]
  rw [show ((r:ℝ)-u)/(2*p.k) = (((r:ℝ)-u)/p.k)/2 by ring]
  refine restricted_grid p.large p.lower _ (fun n hn => ?_)
  rw [p.identity]
  exact (p.far (outside hn)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem refine_interior {m s : ℤ} (hs : s ∈ domain m p.L) (hb : s ∉ band m p.L) :
    |1 - ∑ r ∈ localRange m p.L s, p.weight r s| ≤ 8*exp (-p.k) := by
  have e := restricted_grid (a:=(s:ℝ)/2) (v:=0) p.large p.lower (localRange m p.L s)
    (fun r hr => by simpa using p.far ((interior hs hb).2 r hr))
  simpa [weight,bell] using e

end Scale
end ECDLP.Poisson
