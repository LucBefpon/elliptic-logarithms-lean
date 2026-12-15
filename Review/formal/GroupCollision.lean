import Review.formal.GroupReduction
import Mathlib.Data.ZMod.Basic

/-!
A collision between two lists of scalar multiples gives the canonical
logarithm. A rejected collision test certifies two inequalities, which
are also the hypotheses needed to separate affine abscissas. We work
with an annihilator of both points, even when their orders differ.
-/
namespace ECDLP.GroupReduction

variable {G : Type*} [AddCommGroup G] {P Q : G} {n a b D i j m : ℕ}

def inverse (b n : ℕ) : ℕ := ((b : ZMod n)⁻¹).val

theorem inverse_smul (hq : n • Q = 0) (co : b.Coprime n) :
    inverse b n • (b • Q) = Q := by
  have unit : b * inverse b n ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv co
  have e := unit.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hq)
  rw [← mul_nsmul, nsmul_eq_nsmul_iff_modEq.mpr e, one_smul]

theorem unit_multiple_injective (hp : n • P = 0) (hq : n • Q = 0) (co : b.Coprime n)
    (eq : b • P = b • Q) : P = Q := by
  calc
    P = inverse b n • (b • P) := (inverse_smul hp co).symm
    _ = Q := by rw [eq, inverse_smul hq co]

theorem unit_order_preserved (hp : n • P = 0) (co : b.Coprime n) :
    addOrderOf (b • P) = addOrderOf P := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  · have h : addOrderOf P ∣ addOrderOf (b • P) * b := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul, addOrderOf_nsmul_eq_zero]
    exact (co.symm.of_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hp)).dvd_of_dvd_mul_right h

theorem unit_multiple_ne_zero (hp : n • P = 0) (nz : P ≠ 0) (co : b.Coprime n) :
    b • P ≠ 0 := by
  intro bad
  exact nz (unit_multiple_injective hp (smul_zero n) co (bad.trans (smul_zero b).symm))

/-- Store both possible signs by a nonnegative residue. -/
def signedResidue (n a : ℕ) (negative : Bool) : ℕ :=
  if negative then n - a % n else a % n

theorem signedResidue_smul (hn : 0 < n) (hp : n • P = 0) (a : ℕ) (negative : Bool) :
    signedResidue n a negative • P = if negative then -(a • P) else a • P := by
  have eq : (a % n) • P = a • P :=
    nsmul_eq_nsmul_iff_modEq.mpr
      ((Nat.mod_modEq _ _).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hp))
  cases negative with
  | false => exact eq
  | true =>
    change (n - a % n) • P = -(a • P)
    rw [← eq, eq_neg_iff_add_eq_zero, ← add_nsmul, Nat.sub_add_cancel (Nat.mod_lt _ hn).le, hp]

def collisionScalar (n order a b : ℕ) (negative : Bool) : ℕ :=
  (signedResidue n a negative * inverse b n) % order

theorem collision_correct (hn : 0 < n) (hp : n • P = 0) (hq : n • Q = 0)
    (co : b.Coprime n) (negative : Bool)
    (hit : a • P = if negative then -(b • Q) else b • Q) :
    LogSpec P Q (some (collisionScalar n (addOrderOf P) a b negative)) := by
  refine ⟨Nat.mod_lt _ (order_pos_of_killed hn hp), ?_⟩
  rw [collisionScalar, mod_addOrderOf_nsmul, mul_nsmul, signedResidue_smul hn hp, hit]
  cases negative <;> simp [inverse_smul hq co]

/-- For a good radix the entire list of powers is separated up to sign,
using only tests against the initial point. -/
def Avoids (D m : ℕ) (P : G) : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ m → (D ^ t) • P ≠ P ∧ (D ^ t) • P ≠ -P

theorem separated_powers (hp : n • P = 0) (co : D.Coprime n) (avoid : Avoids D m P)
    (lt : i < j) (bound : j ≤ m) :
    (D ^ j) • P ≠ (D ^ i) • P ∧ (D ^ j) • P ≠ -((D ^ i) • P) := by
  obtain ⟨plus, minus⟩ := avoid (j-i) (by omega) (by omega)
  have h : n • ((D ^ (j-i)) • P) = 0 := by rw [smul_comm, hp, smul_zero]
  have factor : (D ^ j) • P = (D ^ i) • ((D ^ (j-i)) • P) := by
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le lt.le]
  rw [factor, ← smul_neg]
  exact ⟨fun e => plus (unit_multiple_injective h hp (co.pow_left i) e),
    fun e => minus (unit_multiple_injective h (by rw [smul_neg, hp, neg_zero]) (co.pow_left i) e)⟩

variable [DecidableEq G]

/-- This function consumes the exponents of pairs to test. The two input
lists may have different lengths. -/
def findCollision (n order D : ℕ) (P Q : G) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (i, j) :: todo =>
    if (D^i) • P = (D^j) • Q then some (collisionScalar n order (D^i) (D^j) false)
    else if (D^i) • P = -((D^j) • Q) then some (collisionScalar n order (D^i) (D^j) true)
    else findCollision n order D P Q todo

theorem findCollision_correct (hn : 0 < n) (hp : n • P = 0) (hq : n • Q = 0)
    (co : D.Coprime n) (todo : List (ℕ × ℕ)) :
    match findCollision n (addOrderOf P) D P Q todo with
    | none => ∀ z ∈ todo, (D^z.1) • P ≠ (D^z.2) • Q ∧ (D^z.1) • P ≠ -((D^z.2) • Q)
    | some k => LogSpec P Q (some k) := by
  induction todo with
  | nil => simp [findCollision]
  | cons pair todo ih =>
    obtain ⟨i, j⟩ := pair
    rw [findCollision]
    by_cases plus : (D^i) • P = (D^j) • Q
    · rw [ite_eq_left plus]
      exact collision_correct hn hp hq (co.pow_left j) false plus
    rw [ite_eq_right plus]
    by_cases minus : (D^i) • P = -((D^j) • Q)
    · rw [ite_eq_left minus]
      exact collision_correct hn hp hq (co.pow_left j) true minus
    rw [ite_eq_right minus]
    cases e : findCollision n (addOrderOf P) D P Q todo with
    | some k => rw [e] at ih; exact ih
    | none =>
      rw [e] at ih
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ht
      · exact ⟨plus, minus⟩
      · exact ih z ht

end ECDLP.GroupReduction
