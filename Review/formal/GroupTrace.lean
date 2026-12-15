import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The quadratic degree identity suffices to obtain a positive annihilator.
There is no assumption on the cardinality of a Frobenius kernel.
-/
namespace ECDLP.GroupReduction.Trace

structure Degree (M : Type*) [AddCommGroup M] where
  d : M → ℤ
  zero : d 0 = 0
  pos : ∀ {x}, x ≠ 0 → 0 < d x
  para : ∀ x y, d (x+y) + d (x-y) = 2 * (d x + d y)

namespace Degree
variable {M : Type*} [AddCommGroup M] (D : Degree M)

lemma vanishes {x : M} (h : D.d x = 0) : x = 0 :=
  by_contra fun n => (D.pos n).ne' h

def B (x y : M) := D.d (x+y) - D.d x - D.d y

lemma symm (x y : M) : D.B x y = D.B y x := by
  unfold B
  rw [add_comm x y]
  ring

lemma self (x : M) : D.B x x = 2 * D.d x := by
  have h := D.para x x
  rw [sub_self, D.zero] at h
  unfold B
  linarith

lemma neg_d (x : M) : D.d (-x) = D.d x := by
  have h := D.para 0 x
  rw [zero_add, zero_sub, D.zero] at h
  linarith

lemma neg (x y : M) : D.B (-x) y = -D.B x y := by
  unfold B
  rw [D.neg_d, add_comm (-x), ← sub_eq_add_neg, add_comm x y]
  linarith [D.para y x]

lemma pair (x y z : M) : D.B (x+y) z + D.B (x-y) z = 2 * D.B x z := by
  unfold B
  rw [show x+y+z = x+z+y by abel, show x-y+z = x+z-y by abel]
  linarith [D.para x y, D.para (x+z) y]

lemma add (x y z : M) : D.B (x+y) z = D.B x z + D.B y z := by
  have h := D.pair y x z
  rw [add_comm y x, ← neg_sub x y, D.neg] at h
  linarith [D.pair x y z, h]

lemma sub (x y z : M) : D.B (x-y) z = D.B x z - D.B y z := by
  rw [sub_eq_add_neg, D.add, D.neg, sub_eq_add_neg]

def leftHom (z : M) : M →+ ℤ where
  toFun x := D.B x z
  map_zero' := by simp [B, D.zero]
  map_add' x y := D.add x y z

lemma zsmul (x y : M) (n : ℤ) : D.B (n • x) y = n * D.B x y := by
  simpa [leftHom] using (D.leftHom y).map_zsmul n x

lemma right_add (x y z : M) : D.B x (y+z) = D.B x y + D.B x z := by
  rw [D.symm x, D.add, D.symm y x, D.symm z x]

lemma right_sub (x y z : M) : D.B x (y-z) = D.B x y - D.B x z := by
  rw [D.symm x, D.sub, D.symm y x, D.symm z x]

lemma right_zsmul (x y : M) (n : ℤ) : D.B x (n • y) = n * D.B x y := by
  rw [D.symm x, D.zsmul, D.symm y x]

lemma d_sub (x y : M) : D.d (x-y) = D.d x + D.d y - D.B x y := by
  unfold B
  linarith [D.para x y]

lemma d_add (x y : M) : D.d (x+y) = D.d x + D.d y + D.B x y := by
  unfold B
  ring

lemma d_zsmul (x : M) (n : ℤ) : D.d (n • x) = n^2 * D.d x := by
  have h := D.self (n • x)
  rw [D.zsmul, D.right_zsmul, D.self] at h
  linarith

/-- The algebraic input from the Frobenius map and its square. The two
mixed degrees follow from composition applied to F-I and F+I. -/
structure Orbit (D : Degree M) (q : ℕ) (I F X : M) : Prop where
  size : 1 < q
  identity : D.d I = 1
  first : D.d F = q
  second : D.d X = (q : ℤ)^2
  shift : D.d (X-F) = q * D.d (F-I)
  diff : D.d (X-I) = D.d (F+I) * D.d (F-I)

namespace Orbit
variable {D : Degree M} {q : ℕ} {I F X : M} (h : D.Orbit q I F X)
include h

lemma bounds : 0 < D.d (F-I) ∧ D.d (F-I) < 2 * (q+1 : ℤ) := by
  have large : 1 < (q : ℤ) := by exact_mod_cast h.size
  have nz : F ≠ I := fun eq => by
    have := h.first
    rw [eq, h.identity] at this
    omega
  have neg : F ≠ -I := fun eq => by
    have := h.first
    rw [eq, D.neg_d, h.identity] at this
    omega
  refine ⟨D.pos (sub_ne_zero.mpr nz), ?_⟩
  have hp := D.pos (show F+I ≠ 0 from fun h0 => neg (eq_neg_of_add_eq_zero_left h0))
  linarith [D.para F I, h.first, h.identity]

lemma trace : D.B F I = q + 1 - D.d (F-I) := by
  rw [D.d_sub, h.identity, h.first]
  ring

lemma first_pair : D.B X F = q * D.B F I := by
  have e := h.shift
  rw [D.d_sub, D.d_sub, h.second, h.first, h.identity] at e
  linarith

lemma second_pair : D.B X I = D.B F I ^ 2 - 2 * q := by
  have e := h.diff
  rw [D.d_sub, D.d_add, D.d_sub, h.second, h.first, h.identity] at e
  linarith

lemma characteristic : X - D.B F I • F + (q : ℤ) • I = 0 := by
  apply D.vanishes
  rw [D.d_add, D.d_sub, D.d_zsmul, D.d_zsmul, D.right_zsmul,
      D.right_zsmul, D.sub, D.zsmul, h.second, h.identity, h.first,
      h.first_pair, h.second_pair]
  ring

/-- A positive, small scalar in the Frobenius identity, in a formulation
that uses only nonnegative multiples for recovery modulo small primes. -/
lemma certificate :
    ∃ n : ℕ, 0 < n ∧ n < 2 * (q+1) ∧ X + q • I + n • F = (q+1) • F := by
  obtain ⟨hp, hq⟩ := h.bounds
  refine ⟨(D.d (F-I)).toNat, by omega, by omega, ?_⟩
  have a := h.characteristic
  rw [h.trace, sub_smul, add_smul, one_zsmul, natCast_zsmul, natCast_zsmul] at a
  rw [← natCast_zsmul F (D.d (F-I)).toNat, Int.toNat_of_nonneg hp.le, add_smul, one_smul]
  apply sub_eq_zero.mp
  convert a using 1
  abel

end Orbit
end Degree
end ECDLP.GroupReduction.Trace
