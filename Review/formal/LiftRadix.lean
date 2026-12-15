import Review.formal.LiftFinite
import Review.formal.GroupTateBackend

/-!
# Concrete plans for the two digit boxes
All precision parameters are fixed from the padded input bit length.
The last allowance depends on the auxiliary scalar interpolation used
in the unscaled sum.
-/
namespace ECDLP.Clear.Radix
set_option autoImplicit false
open ECDLP.Parameters ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open MathProofs.EllipticThreshold.ThetaMarker

abbrev Digits (b : ℕ) := Fin (dim b) → ℤ
abbrev Domain {b : ℕ} (lo B : Digits b) := ↥(Poisson.box lo B)

def level (b : ℕ) := 2*width b+9
def cardBits (b : ℕ) := level b*dim b

def bothIndex {d : ℕ} : Axes d → ℕ
  | .inl i => i.val
  | .inr i => 2*d+i.val

theorem both_lt {d : ℕ} (i : Axes d) : bothIndex i < Fintype.card (Axes d) := by
  cases i <;> simp only [Axes,Axis,Fintype.card_sum,Fintype.card_fin,bothIndex] <;> omega

theorem both_inj {d : ℕ} : Function.Injective (bothIndex (d := d)) := by
  intro x y e
  cases x <;> cases y <;> simp only [bothIndex] at e <;> first | omega | congr 1;ext;omega

def single (b : ℕ) (extra : ℕ → ℕ → ℕ) : Plan (Axis (dim b)) where
  k := precision b
  l := level b
  d := dim b
  c := cardBits b
  n := b
  extra := extra (2*dim b)
  pick := orderPicker _
  rank := Fin.val
  lt i := by simp [Axis]
  inj := Fin.val_injective

def pair (b : ℕ) (extra : ℕ → ℕ → ℕ) : Plan (Axes (dim b)) where
  k := precision b
  l := level b
  d := dim b
  c := cardBits b
  n := b
  extra := extra (4*dim b)
  pick := logPicker _
  rank := bothIndex
  lt := both_lt
  inj := both_inj

variable {b p n D : ℕ} {lo B : Digits b}

theorem tree_mono {T : Tree} {n : ℕ} (h : T.Bounded D) (le : D ≤ n) : T.Bounded n := by
  induction T with
  | leaf l => exact fun u hu => (h u hu).trans le
  | join _ _ f g => exact ⟨f h.1,g h.2⟩

theorem tree_fits (a : RadixData b p n D) :
    (tree b n D).Bounded (2^level b-1) ∧ (tree b n D).depthOK (dim b) ∧
    (tree b n D).leaves ≤ 2*dim b := by
  have bound : D < 2^level b := a.upper
  refine ⟨tree_mono (tree_data a).2.1 (by omega),?_,?_⟩
  · have odd := Nat.odd_iff.mp a.odd
    rw [tree,dite_eq_left odd]
    exact (radix_spec (MathProofs.EllipticThreshold.ThetaMarker.factor D odd) ((Nat.two_pow_pos _).trans a.lower) _ _ a.positive
      (a.size.trans_lt a.room)).2.2.1
  · rw [← (Marker.count _).1];exact (tree_data a).2.2.1

theorem card (a : RadixData b p n D) (h : ValidBox D lo B) :
    Fintype.card (Domain lo B) ≤ 2^cardBits b := by
  rw [Fintype.card_coe,Poisson.box,Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin (dim b), D := by
      apply Finset.prod_le_prod
      intro i _
      have := h i
      rw [Poisson.strip,Int.card_Ico]
      omega
    _ = D^dim b := by simp
    _ ≤ (2^level b)^dim b := Nat.pow_le_pow_left a.upper.le _
    _ = _ := (pow_mul ..).symm

def orderRequest (hb : 0 < b) (a : RadixData b p n D) (h : ValidBox D lo B) :
    Request (Axis (dim b)) (Domain lo B) (precision b) (level b) (dim b) where
  T := tree b n D
  g := orderG b
  x y := orderIndices D y.val
  dig := (tree_fits a).1
  dep := (tree_fits a).2.1
  short := (tree_fits a).2.2
  fit y := order_fit hb a (inside h y.property)

def logRequest (hb : 0 < b) (a : RadixData b p n D) (h : ValidBox D lo B) :
    Request (Axes (dim b)) (Domain lo B) (precision b) (level b) (dim b) where
  T := tree b n D
  g := logG b
  x y := logIndices D y.val
  dig := (tree_fits a).1
  dep := (tree_fits a).2.1
  short := (tree_fits a).2.2
  fit y := log_fit hb a (inside h y.property)

end ECDLP.Clear.Radix
