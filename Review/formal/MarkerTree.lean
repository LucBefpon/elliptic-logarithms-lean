import MathProofs.ThetaRadix
import Review.formal.Marker
import Mathlib.Tactic

/-!
Field-independent specialization of the digit trees from the snapshot.
Each addition contributes one gate and the denominator of the unused
branch. The only use of nonvanishing of that denominator is on a hit.
-/
namespace ECDLP.Marker
open MathProofs.EllipticThreshold.ThetaMarker
variable {K : Type} [Field K]

theorem factor_odd (f : Factor) : 2*(f.m/2)+1 = f.m := by
  have h := f.odd
  have u : (f.m*f.m)%2=1 := by omega
  rw [Nat.mul_mod] at u
  have : f.m%2 ≠ 0 := fun e => by rw [e] at u; contradiction
  omega

def leaf (t : Marker K) : List Factor → K
  | [] => 1
  | f :: l => t.step (weight l) (f.m/2) * leaf t l

def denom (t : Marker K) : Tree → K
  | .leaf _ => 1
  | .join a b => t.delta a.order b.order * denom t a * denom t b

def num (t : Marker K) : Tree → K
  | .leaf l => leaf t l
  | .join a b => t.left a.order b.order * denom t b * num t a +
      t.right a.order b.order * denom t a * num t b

variable {t : Marker K} {s w : ℕ → K}

theorem Walk.leaf_eq (h : t.Walk s) (l : List Factor) : s 1 * t.leaf l = s (weight l) := by
  induction l with
  | nil => simp [leaf,weight]
  | cons f l ih =>
    rw [leaf, mul_left_comm, ih, mul_comm, h.step, factor_odd, weight]

theorem Hit.leaf_eq (h : t.Hit w) (l : List Factor) :
    w 1 * t.leaf l = (weight l:K) * w (weight l) := by
  induction l with
  | nil => simp [leaf,weight]
  | cons f l ih =>
    rw [leaf,mul_left_comm,ih,weight]
    have e := h.step (weight l) (f.m/2)
    rw [factor_odd] at e
    push_cast
    linear_combination (weight l:K) * e

theorem Walk.cleared (h : t.Walk s) (T : Tree) :
    s 1 * t.num T = t.denom T * s T.order := by
  induction T with
  | leaf l => simpa [num,denom,Tree.order] using h.leaf_eq l
  | join a b l r =>
    rw [num,denom,Tree.order]
    linear_combination t.left a.order b.order * t.denom b * l +
      t.right a.order b.order * t.denom a * r - t.denom a * t.denom b * h.join a.order b.order

theorem Hit.cleared (h : t.Hit w) (T : Tree) :
    w 1 * t.num T = (T.order:K) * (t.denom T * w T.order) := by
  induction T with
  | leaf l => simpa [num,denom,Tree.order] using h.leaf_eq l
  | join a b l r =>
    rw [num,denom,Tree.order,Nat.cast_add]
    linear_combination t.left a.order b.order * t.denom b * l +
      t.right a.order b.order * t.denom a * r +
      (a.order:K) * t.denom a * t.denom b * h.left a.order b.order +
      (b.order:K) * t.denom a * t.denom b * h.right a.order b.order

theorem Hit.live (h : t.Hit w) (T : Tree) : t.denom T ≠ 0 := by
  induction T with
  | leaf l => exact one_ne_zero
  | join a b l r => exact mul_ne_zero (mul_ne_zero (h.good _ _) l) r

theorem miss (h : t.Walk s) (T : Tree) (u : s 1 ≠ 0) (kill : s T.order = 0) :
    t.num T = 0 := by
  have e := h.cleared T
  rw [kill,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left u

theorem hit (h : t.Hit w) (T : Tree) (u : (T.order:K) ≠ 0) : t.num T ≠ 0 := by
  intro zero
  have e := h.cleared T
  rw [zero,mul_zero] at e
  exact mul_ne_zero u (mul_ne_zero (h.live T) (h.nz _)) e.symm

theorem radix_support (base : Factor) (d n : ℕ) (p : 0<base.m)
    (lo : 0<n) (hi : n<base.m^d) (char : (n:K) ≠ 0)
    (P : Prop) (present : P → ∃ w, t.Hit w)
    (absent : ¬P → ∃ s, t.Walk s ∧ s 1 ≠ 0 ∧ s n = 0) :
    t.num (radix base d n) ≠ 0 ↔ P := by
  have e := (radix_spec base p d n lo hi).1
  constructor
  · intro ne
    by_contra falseP
    obtain ⟨s,h,hs,kill⟩ := absent falseP
    exact ne (miss h _ hs (by rw [e,kill]))
  · intro yes
    obtain ⟨w,h⟩ := present yes
    exact hit h _ (by rw [e]; exact char)

end ECDLP.Marker
