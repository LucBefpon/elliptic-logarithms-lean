import Review.formal.CorrPolarRange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Reindex a restricted double sum over arbitrary finite axes by parity and
two independent boxes.  The enclosing rectangle generally contains extra
points.  The summand has to vanish off the original support.
-/

namespace Correlation.Polar
set_option autoImplicit false
open Finset

abbrev Point (ι : Type) := ι → ℤ
abbrev Bits (ι : Type) := ι → Fin 2
abbrev Tag (ι : Type) := Σ _ : Bits ι, Point ι × Point ι

variable {ι : Type}

def sumAP (D : ι → Axis) (r : Bits ι) (i : ι) := (D i).sums (r i)

def diffAP (D : ι → Axis) (r : Bits ι) (i : ι) := (D i).diffs (r i)

def coord (P : ι → AP) (k : Point ι) : Point ι := fun i => (P i).atIndex (k i)

theorem coord_injective (P : ι → AP) : Function.Injective (coord P) :=
  fun _ _ h => funext fun i => (P i).injective (congrFun h i)

def invX (D : ι → Axis) (r : Bits ι) (k l : Point ι) : Point ι :=
  fun i => plusHalf (coord (sumAP D r) k i) (coord (diffAP D r) l i)

def invY (D : ι → Axis) (r : Bits ι) (k l : Point ι) : Point ι :=
  fun i => minusHalf (coord (sumAP D r) k i) (coord (diffAP D r) l i)

def decode (D : ι → Axis) (t : Tag ι) : Point ι × Point ι :=
  (invX D t.1 t.2.1 t.2.2, invY D t.1 t.2.1 t.2.2)

variable [Fintype ι] [DecidableEq ι]

def leftBox (D : ι → Axis) := Fintype.piFinset fun i => (D i).left

def rightBox (D : ι → Axis) := Fintype.piFinset fun i => (D i).right

def pairs (D : ι → Axis) :=
  ((leftBox D) ×ˢ (rightBox D)).filter fun p => ∀ i, (D i).m ∣ p.1 i - p.2 i

def box (P : ι → AP) := Fintype.piFinset fun i => (P i).indices

def tags (D : ι → Axis) : Finset (Tag ι) :=
  univ.sigma fun r => (box (sumAP D r)) ×ˢ (box (diffAP D r))

theorem mem_tags (D : ι → Axis) (t : Tag ι) :
    t ∈ tags D ↔ t.2.1 ∈ box (sumAP D t.1) ∧ t.2.2 ∈ box (diffAP D t.1) := by
  rw [tags, mem_sigma, mem_product, and_iff_right (mem_univ _)]

variable {D : ι → Axis} {r : Bits ι} {k l : Point ι}

theorem rect_of_mem (hk : k ∈ box (sumAP D r)) (hl : l ∈ box (diffAP D r)) (i : ι) :
    (D i).Rect (r i) (coord (sumAP D r) k i) (coord (diffAP D r) l i) :=
  (D i).in_rect (Fintype.mem_piFinset.mp hk i) (Fintype.mem_piFinset.mp hl i)

theorem inv_coords (hk : k ∈ box (sumAP D r)) (hl : l ∈ box (diffAP D r)) :
    invX D r k l + invY D r k l = coord (sumAP D r) k ∧
    invX D r k l - invY D r k l = coord (diffAP D r) l :=
  ⟨funext fun i => (rect_of_mem hk hl i).inverse.1,
    funext fun i => (rect_of_mem hk hl i).inverse.2⟩

theorem decode_inj : Set.InjOn (decode D) (tags D : Set (Tag ι)) := by
  rintro ⟨r,k,l⟩ ht ⟨s,p,q⟩ hv he
  obtain ⟨hk,hl⟩ := (mem_tags D _).mp ht
  obtain ⟨hp,hq⟩ := (mem_tags D _).mp hv
  have hu : coord (sumAP D r) k = coord (sumAP D s) p :=
    (inv_coords hk hl).1.symm.trans
      ((congrArg (fun e : Point ι × Point ι => e.1 + e.2) he).trans (inv_coords hp hq).1)
  have hz : coord (diffAP D r) l = coord (diffAP D s) q :=
    (inv_coords hk hl).2.symm.trans
      ((congrArg (fun e : Point ι × Point ι => e.1 - e.2) he).trans (inv_coords hp hq).2)
  have hrs : r = s := funext fun i =>
    (rect_of_mem hk hl i).unique_parity.trans
      ((congrArg parity (congrFun hu i)).trans (rect_of_mem hp hq i).unique_parity.symm)
  subst s
  rw [coord_injective _ hu, coord_injective _ hz]

theorem decode_div {t : Tag ι} (ht : t ∈ tags D) (i : ι) :
    (D i).m ∣ (decode D t).1 i - (decode D t).2 i := by
  obtain ⟨hk,hl⟩ := (mem_tags D _).mp ht
  have hr := rect_of_mem hk hl i
  exact hr.inverse.2.symm ▸ hr.div

theorem decode_surj {p : Point ι × Point ι} (h : p ∈ pairs D) :
    ∃ t ∈ tags D, decode D t = p := by
  rcases p with ⟨x,y⟩
  rw [pairs, mem_filter, mem_product, leftBox, rightBox,
    Fintype.mem_piFinset, Fintype.mem_piFinset] at h
  let r : Bits ι := fun i => parity (x i + y i)
  have ex (i : ι) : ∃ k l, k ∈ (sumAP D r i).indices ∧ l ∈ (diffAP D r i).indices ∧
      (sumAP D r i).atIndex k = x i + y i ∧ (diffAP D r i).atIndex l = x i - y i := by
    obtain ⟨k,hk,l,hl,hu,hz⟩ := (D i).lift_pair (h.1.1 i) (h.1.2 i) (h.2 i)
    exact ⟨k,l,hk,hl,hu,hz⟩
  choose k l hk hl hu hz using ex
  refine ⟨⟨r,k,l⟩, (mem_tags D _).mpr ⟨Fintype.mem_piFinset.mpr hk,
    Fintype.mem_piFinset.mpr hl⟩, Prod.ext ?_ ?_⟩
  · change invX D r k l = x
    funext i
    rw [invX, coord, coord, hu, hz]
    exact (undo_sum_diff _ _).1
  · change invY D r k l = y
    funext i
    rw [invY, coord, coord, hu, hz]
    exact (undo_sum_diff _ _).2

/-- The bijection is with those tagged points landing back on the support. -/
theorem decode_bij (D : ι → Axis) :
    Set.BijOn (decode D) (↑((tags D).filter fun t => decode D t ∈ pairs D) : Set (Tag ι))
      (↑(pairs D) : Set (Point ι × Point ι)) := by
  refine ⟨fun _ h => (mem_filter.mp h).2, decode_inj.mono ?_, ?_⟩
  · exact fun _ h => (mem_filter.mp h).1
  · intro p hp
    obtain ⟨t,ht,he⟩ := decode_surj hp
    exact ⟨t, mem_filter.mpr ⟨ht,he.symm ▸ hp⟩, he⟩

/-- The zero extension allows both boxes to run over all their indices. -/
theorem sum_rectangles {R : Type} [AddCommMonoid R] (D : ι → Axis)
    (F : Point ι → Point ι → R)
    (hF : ∀ x y, x ∉ leftBox D ∨ y ∉ rightBox D → F x y = 0) :
    ∑ p ∈ pairs D, F p.1 p.2 =
    ∑ r : Bits ι, ∑ k ∈ box (sumAP D r), ∑ l ∈ box (diffAP D r),
      F (invX D r k l) (invY D r k l) := by
  let s := (tags D).filter fun t => decode D t ∈ pairs D
  let f (t : Tag ι) := F (decode D t).1 (decode D t).2
  have h := decode_bij D
  calc
    _ = ∑ t ∈ s, f t := by
      symm
      exact sum_bij (fun t _ => decode D t) (fun _ ht => h.1 ht)
        (fun _ ha _ hb he => h.2.1 ha hb he) (fun _ hp => by
          obtain ⟨t,ht,he⟩ := h.2.2 hp
          exact ⟨t,ht,he⟩) (fun _ _ => rfl)
    _ = ∑ t ∈ tags D, f t := by
      refine sum_subset (filter_subset _ _) ?_
      intro t ht hn
      apply hF
      by_contra! he
      exact hn (mem_filter.mpr ⟨ht, mem_filter.mpr ⟨mem_product.mpr he, decode_div ht⟩⟩)
    _ = _ := by
      rw [tags, sum_sigma]
      exact sum_congr rfl fun _ _ => sum_product _ _ _

end Correlation.Polar
