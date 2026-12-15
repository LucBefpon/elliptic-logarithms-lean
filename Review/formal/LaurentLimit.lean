import Review.formal.LaurentHeight

/-!
# Bounds for flattened rectangles and shifted exponents
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open Finset

variable {H n D : ℕ} {I J : Type} {a : Gates} {z : Marker.Gate}
  {g : Vec I} {x : ℕ → Vec I} {s : Slots} {b : Fin 4}

theorem rect_bounds (hz : z.fits n D) (hd : D ≤ H) (b : Fin 4) (i : Fin 4) :
    let r := rect H z b
    r.lo i ∈ Set.Icc (-((H:ℤ)+1)) 0 ∧ 0 < r.len i ∧ r.len i ≤ 2*(H:ℤ)+3 ∧
      r.lo i + r.len i ≤ (H:ℤ)+2 := by
  cases z with
  | step j f =>
    have hf : f.m ≤ D := hz.2
    have hp : 0 < f.m := by
      have h := f.odd
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,zero_mul] at h
      omega
    have hu : 0 < H := by omega
    simp only [rect]
    split
    · fin_cases i <;> simp [Rect.center] <;> omega
    · fin_cases i <;> simp [Rect.side] <;> omega
  | delta | left | right =>
    simp [rect,Rect.wild]
    omega

theorem rect_slots (hz : z.fits n D) (hd : D ≤ H) (h : s ∈ (rect H z b).points) :
    ∀ i, Tiny H 1 (s i) := by
  rw [Rect.points,Poisson.box,Fintype.mem_piFinset] at h
  intro i
  obtain ⟨⟨a,_⟩,_,_,k⟩ := rect_bounds hz hd b i
  have u := mem_Ico.mp (h i)
  apply Tiny.base
  omega

theorem gate_height (hg : ∀ i, Tiny H 1 (g i)) (hx : ∀ j i, Tiny H 1 (x j i))
    (hz : z.fits n D) (hd : D ≤ H) (hs : ∀ i, Tiny H 1 (s i)) :
    Limited H 10 (gate g x z b s) := by
  have p (i : I) := (hg i).up (by decide : 1 ≤ 3)
  have pp (i : I) := (hg i).add (hg i)
  cases z with
  | step j f =>
    have lim : f.m ≤ D := hz.2
    simp only [gate]
    split
    · exact Limited.central (hx j) (by omega) (by omega) hs
    · exact Limited.sides (hx j) (by omega) _ hs
  | delta i j =>
    exact Limited.product p (v:=x i-x j+(g+g))
      (fun k => ((hx i k).sub (hx j k)).add (pp k)) p hs
  | left i j =>
    exact Limited.product p (v:=x i+(g+g)) (fun k => (hx i k).add (pp k))
      (w:=x j-g) (fun k => ((hx j k).sub (hg k)).up (by decide)) hs
  | right i j =>
    exact Limited.product p (v:=x j-(g+g)) (fun k => (hx j k).sub (pp k))
      (w:=x i+g) (fun k => ((hx i k).add (hg k)).up (by decide)) hs

def cap (H : ℕ) := (H+4)^11+1

structure Small (a : Gates) (H n D : ℕ) : Prop where
  len : a.length ≤ H
  bound : ∀ z ∈ a, z.fits n D
  base : D ≤ H

namespace Small
variable (h : Small a H n D) {b : Choice a} {y : Vec (Ax J a)} {x : Vec J → ℕ → Vec I}
include h

theorem exp (hg : ∀ i, Tiny H 1 (g i)) (hx : ∀ j i, Tiny H 1 (x (rest y) j i))
    (hs : ∀ i j, Tiny H 1 (slots y i j)) :
    ∀ k, |entry g x a b y k| < (cap H:ℤ) := by
  intro k
  have e : (entry g x a b y k).natAbs ≤ (H+4)^11 := by
    rw [entry,Finset.sum_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    have w : (univ : Finset (Row a)).card ≤ H+4 := by
      have := h.len
      simp [Row]
      omega
    refine (Finset.sum_le_card_nsmul _ _ ((H+4)^10) ?_).trans ?_
    · intro i _
      exact gate_height hg hx (h.bound _ (a.get_mem i)) h.base (hs i) k
    · rw [smul_eq_mul,pow_succ' _ 10]
      exact Nat.mul_le_mul_right _ w
  rw [←Int.natCast_natAbs]
  unfold cap
  omega

variable [Fintype J] [DecidableEq J] {lo B : Vec J}

theorem on_box (hg : ∀ i, Tiny H 1 (g i)) (hx : ∀ v ∈ Poisson.box lo B, ∀ j i, Tiny H 1 (x v j i))
    (hy : y ∈ region lo B H a b) : ∀ k, |entry g x a b y k| < (cap H:ℤ) := by
  obtain ⟨hv,hs⟩ := (mem_region _).mp hy
  exact h.exp hg (hx _ hv) (fun i => rect_slots (h.bound _ (a.get_mem i)) h.base
    (Fintype.mem_piFinset.mp hs i))

omit [Fintype J] [DecidableEq J] in
theorem shape (size : ∀ i, 0 ≤ lo i ∧ 0 < B i ∧ lo i+B i ≤ D) (b : Choice a) (i : Ax J a) :
    |lower H a b lo i| ≤ (H:ℤ)+1 ∧ 0 < length H a b B i ∧ length H a b B i ≤ 2*(H:ℤ)+3 := by
  rcases i with i|⟨i,j⟩
  · change |lo i| ≤ _ ∧ 0 < B i ∧ B i ≤ _
    rw [abs_of_nonneg (size i).1]
    have := size i
    have := h.base
    omega
  · have ⟨⟨u,v⟩,p,q,_⟩ := rect_bounds (h.bound _ (a.get_mem i)) h.base (b i) j
    exact ⟨abs_le.mpr ⟨u,v.trans (by omega)⟩,p,q⟩

end Small
end ECDLP.Laurent
