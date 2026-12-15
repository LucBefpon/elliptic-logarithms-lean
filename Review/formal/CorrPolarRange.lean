import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integer geometry of the finite correlation reduction.  All intervals are
half-open.  The two enclosing lengths on an axis are `2*w` and `2*v`,
where `w = p*s` and `v = p*t`.
-/

namespace Correlation.Polar
set_option autoImplicit false
open Finset

/-- An arithmetic progression indexed from zero, including the empty case. -/
structure AP where
  start : ℤ
  step : ℤ
  count : ℤ
  pos : 0 < step
  nonneg : 0 ≤ count

namespace AP

def indices (P : AP) : Finset ℤ := Ico 0 P.count

def atIndex (P : AP) (k : ℤ) := P.start + P.step * k

theorem injective (P : AP) : Function.Injective P.atIndex := by
  intro i j h
  exact mul_left_cancel₀ P.pos.ne' (add_left_cancel h)

def empty : AP := ⟨0, 1, 0, by decide, le_rfl⟩

theorem empty_indices : empty.indices = ∅ := by simp [indices, empty]

/-- First integer in the specified residue class at or above `lo`. -/
def first (lo r d : ℤ) := lo + (r - lo) % d

def clipped (lo hi r d : ℤ) (hd : 0 < d) : AP :=
  ⟨first lo r d, d, max 0 ((hi - 1 - first lo r d) / d + 1), hd, le_max_left _ _⟩

variable {lo hi r d : ℤ}

theorem first_bounds (lo r : ℤ) (hd : 0 < d) :
    lo ≤ first lo r d ∧ first lo r d < lo + d := by
  unfold first
  have := Int.emod_nonneg (r - lo) hd.ne'
  have := Int.emod_lt_of_pos (r - lo) hd
  omega

theorem step_count (lo hi r : ℤ) (hd : 0 < d) (k : ℤ) :
    k ∈ (clipped lo hi r d hd).indices ↔
    0 ≤ k ∧ first lo r d + d * k < hi := by
  rw [indices, mem_Ico]
  simp only [clipped]
  refine and_congr_right fun hk => ?_
  have h := Int.le_ediv_iff_mul_le (a := k) (b := hi - 1 - first lo r d) hd
  rw [mul_comm k d] at h
  omega

theorem mem_clipped (lo hi r : ℤ) (hd : 0 < d) (x : ℤ) :
    (∃ k ∈ (clipped lo hi r d hd).indices, (clipped lo hi r d hd).atIndex k = x) ↔
    (lo ≤ x ∧ x < hi) ∧ x % d = r % d := by
  have hf : first lo r d % d = r % d := by
    rw [first, Int.add_emod_emod, add_sub_cancel]
  obtain ⟨hlo,hlt⟩ := first_bounds lo r hd
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk,hx⟩ := (step_count lo hi r hd k).mp hk
    exact ⟨⟨hlo.trans (le_add_of_nonneg_right (mul_nonneg hd.le hk)), hx⟩,
      (Int.add_mul_emod_self_left _ _ _).trans hf⟩
  · rintro ⟨⟨hx,hy⟩,he⟩
    have hm : d ∣ x - first lo r d := Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (he.trans hf.symm))
    obtain ⟨k,hk⟩ := hm
    have kn : 0 ≤ k := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hd.le
      rw [mul_neg_one] at this
      omega
    exact ⟨k, (step_count lo hi r hd k).mpr ⟨kn, by omega⟩,
      show first lo r d + d*k = x by omega⟩

theorem clipped_count (r : ℤ) (hd : 0 < d) (h : lo ≤ hi) :
    (clipped lo hi r d hd).count ≤ hi - lo := by
  have hf := (first_bounds lo r hd).1
  have hmul : hi - lo ≤ (hi - lo) * d := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (sub_nonneg.mpr h)
  have he := (Int.ediv_lt_iff_lt_mul (a := hi - 1 - first lo r d) (b := hi - lo) hd).mpr
    (by omega)
  simp only [clipped]
  omega

end AP

/-- Choose the unique parity bit for a possibly negative integer. -/
def parity (n : ℤ) : Fin 2 := ⟨(n % 2).toNat, by omega⟩

theorem parity_spec (n : ℤ) : n % 2 = (parity n).val := by
  change n % 2 = ((n % 2).toNat:ℤ)
  omega

def plusHalf (u z : ℤ) := (u + z) / 2

def minusHalf (u z : ℤ) := (u - z) / 2

theorem undo_sum_diff (x y : ℤ) :
    plusHalf (x+y) (x-y) = x ∧ minusHalf (x+y) (x-y) = y := by
  unfold plusHalf minusHalf
  omega

theorem undo_halves {u z : ℤ} (h : u % 2 = z % 2) :
    plusHalf u z + minusHalf u z = u ∧ plusHalf u z - minusHalf u z = z := by
  unfold plusHalf minusHalf
  omega

/-- An axis allows any positive even divisor, or the trivial divisor. -/
structure Axis where
  a : ℤ
  b : ℤ
  w : ℤ
  v : ℤ
  m : ℤ
  pw : 0 < w
  pv : 0 < v
  vw : v ≤ 2*w
  wv : w ≤ 2*v
  pm : 0 < m
  dm : m = 1 ∨ 2 ∣ m

namespace Axis

def ofScales (a b p s t : ℤ) (e : ℕ) (hp : 0 < p) (hs : 0 < s) (ht : 0 < t)
    (hts : t ≤ 2*s) (hst : s ≤ 2*t) : Axis where
  a := a
  b := b
  w := p*s
  v := p*t
  m := 2^e
  pw := mul_pos hp hs
  pv := mul_pos hp ht
  vw := by simpa [mul_left_comm p 2] using mul_le_mul_of_nonneg_left hts hp.le
  wv := by simpa [mul_left_comm p 2] using mul_le_mul_of_nonneg_left hst hp.le
  pm := by positivity
  dm := by
    cases e with
    | zero => exact Or.inl (pow_zero _)
    | succ n => exact Or.inr ⟨2^n, pow_succ' _ _⟩

variable (D : Axis)

def left : Finset ℤ := Ico D.a (D.a + 2*D.w)

def right : Finset ℤ := Ico D.b (D.b + 2*D.v)

def sums (r : Fin 2) := AP.clipped (D.a + D.b)
  (D.a + D.b + 2*D.w + 2*D.v - 1) r.val 2 (by decide)

def diffs (r : Fin 2) : AP :=
  if D.m = 1 then AP.clipped (D.a - D.b + 1 - 2*D.v) (D.a - D.b + 2*D.w)
    r.val 2 (by decide)
  else if r = 0 then AP.clipped (D.a - D.b + 1 - 2*D.v) (D.a - D.b + 2*D.w)
    0 D.m D.pm
  else AP.empty

theorem mem_sums (r : Fin 2) (u : ℤ) :
    (∃ k ∈ (D.sums r).indices, (D.sums r).atIndex k = u) ↔
    (D.a + D.b ≤ u ∧ u < D.a + D.b + 2*D.w + 2*D.v - 1) ∧ u % 2 = r.val := by
  rw [sums, AP.mem_clipped, Int.emod_eq_of_lt (a := (r.val:ℤ)) (by omega) (by omega)]

theorem mem_diffs (r : Fin 2) (z : ℤ) :
    (∃ l ∈ (D.diffs r).indices, (D.diffs r).atIndex l = z) ↔
    (D.a - D.b + 1 - 2*D.v ≤ z ∧ z < D.a - D.b + 2*D.w) ∧
    z % 2 = r.val ∧ D.m ∣ z := by
  unfold diffs
  split
  · rename_i hm
    rw [AP.mem_clipped, Int.emod_eq_of_lt (a := (r.val:ℤ)) (by omega) (by omega), hm]
    simp
  · rename_i hm
    have hp (hz : D.m ∣ z) : z % 2 = 0 :=
      Int.emod_eq_zero_of_dvd (dvd_trans (D.dm.resolve_left hm) hz)
    split
    · rename_i hr
      rw [AP.mem_clipped, Int.zero_emod, hr]
      simp only [Fin.val_zero, Nat.cast_zero, ← Int.dvd_iff_emod_eq_zero]
      exact and_congr_right fun _ => ⟨fun hz => ⟨dvd_trans (D.dm.resolve_left hm) hz, hz⟩,
        fun h => h.2⟩
    · rename_i hr
      rw [AP.empty_indices]
      simp only [notMem_empty, false_and, exists_false, false_iff]
      rintro ⟨_,he,hz⟩
      have := hp hz
      omega

theorem widths (r : Fin 2) :
    (D.sums r).count ≤ 2*D.w + 2*D.v - 1 ∧
    (D.diffs r).count ≤ 2*D.w + 2*D.v - 1 := by
  have := D.pw
  have := D.pv
  constructor
  · unfold sums
    exact (AP.clipped_count _ _ (by omega)).trans (by omega)
  · unfold diffs
    split
    · exact (AP.clipped_count _ _ (by omega)).trans (by omega)
    · split
      · exact (AP.clipped_count _ _ (by omega)).trans (by omega)
      · change (0:ℤ) ≤ _
        omega

/-- A sum and difference in the larger rectangle, including its two
congruence conditions.  Inverse points may be outside the original support. -/
structure Rect (r : Fin 2) (u z : ℤ) : Prop where
  hu : D.a + D.b ≤ u ∧ u < D.a + D.b + 2*D.w + 2*D.v - 1
  hz : D.a - D.b + 1 - 2*D.v ≤ z ∧ z < D.a - D.b + 2*D.w
  pu : u % 2 = r.val
  pz : z % 2 = r.val
  div : D.m ∣ z

theorem in_rect {r : Fin 2} {k l : ℤ}
    (hk : k ∈ (D.sums r).indices) (hl : l ∈ (D.diffs r).indices) :
    D.Rect r ((D.sums r).atIndex k) ((D.diffs r).atIndex l) := by
  obtain ⟨hu,pu⟩ := (D.mem_sums r _).mp ⟨k,hk,rfl⟩
  obtain ⟨hz,pz,hm⟩ := (D.mem_diffs r _).mp ⟨l,hl,rfl⟩
  exact ⟨hu,hz,pu,pz,hm⟩

theorem lift_pair {x y : ℤ} (hx : x ∈ D.left) (hy : y ∈ D.right)
    (hm : D.m ∣ x-y) :
    ∃ k ∈ (D.sums (parity (x+y))).indices, ∃ l ∈ (D.diffs (parity (x+y))).indices,
      (D.sums (parity (x+y))).atIndex k = x+y ∧
      (D.diffs (parity (x+y))).atIndex l = x-y := by
  rw [left, mem_Ico] at hx
  rw [right, mem_Ico] at hy
  have hp := parity_spec (x+y)
  obtain ⟨k,hk,hu⟩ := (D.mem_sums (parity (x+y)) (x+y)).mpr ⟨by omega,hp⟩
  obtain ⟨l,hl,hz⟩ := (D.mem_diffs (parity (x+y)) (x-y)).mpr ⟨by omega,by omega,hm⟩
  exact ⟨k,hk,l,hl,hu,hz⟩

variable {D} {r : Fin 2} {u z : ℤ}

theorem Rect.inverse (h : D.Rect r u z) :
    plusHalf u z + minusHalf u z = u ∧ plusHalf u z - minusHalf u z = z :=
  undo_halves (h.pu.trans h.pz.symm)

theorem Rect.unique_parity (h : D.Rect r u z) : r = parity u := by
  apply Fin.ext
  exact Int.ofNat_inj.mp (h.pu.symm.trans (parity_spec _))

theorem Rect.envelope (h : D.Rect r u z) :
    (-2*D.w ≤ plusHalf u z - D.a ∧ plusHalf u z - D.a ≤ 4*D.w) ∧
    (-2*D.v ≤ minusHalf u z - D.b ∧ minusHalf u z - D.b ≤ 4*D.v) := by
  have hu := h.hu
  have hz := h.hz
  have hw := D.wv
  have hv := D.vw
  unfold plusHalf minusHalf
  omega

end Axis

/-- No nonzero translate of a support interval meets the tested envelope. -/
theorem no_wrap {a w x y n : ℤ} (hw : 0 < w)
    (hx : -2*w ≤ x-a ∧ x-a ≤ 4*w) (hy : y ∈ Ico a (a+2*w))
    (he : x = y + 16*w*n) : n = 0 := by
  rw [mem_Ico] at hy
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have h := mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) (show 0 ≤ 16*w by omega)
    rw [mul_neg_one] at h
    omega
  · exact hn
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ n by omega) (show 0 ≤ 16*w by omega)
    rw [mul_one] at h
    omega

def residue (a w x : ℤ) : ℤ := a + (x-a) % (16*w)

theorem residue_support {a w x : ℤ} (hw : 0 < w)
    (hx : -2*w ≤ x-a ∧ x-a ≤ 4*w) :
    residue a w x ∈ Ico a (a+2*w) ↔ x ∈ Ico a (a+2*w) := by
  constructor
  · intro hy
    have he : x = residue a w x + 16*w*((x-a)/(16*w)) := by
      unfold residue
      have := Int.emod_add_mul_ediv (x-a) (16*w)
      omega
    rw [no_wrap hw hx hy he, mul_zero, add_zero] at he
    exact he.symm ▸ hy
  · intro hy
    have := mem_Ico.mp hy
    rw [residue, Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel]
    exact hy

/-- On the entire envelope a supported function agrees with its periodic copy. -/
theorem periodized_eq {R : Type} [Zero R] {a w x : ℤ} (hw : 0 < w)
    (hx : -2*w ≤ x-a ∧ x-a ≤ 4*w) (f : ℤ → R)
    (hf : ∀ y, y ∉ Ico a (a+2*w) → f y = 0) :
    f (residue a w x) = f x := by
  by_cases h : x ∈ Ico a (a+2*w)
  · have := mem_Ico.mp h
    rw [residue, Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel]
  · rw [hf _ ((residue_support hw hx).not.mpr h), hf x h]

end Correlation.Polar
