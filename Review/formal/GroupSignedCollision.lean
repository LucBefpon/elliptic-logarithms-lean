import Review.formal.GroupSignedBounds

/-!
A nonzero signed combination from one list cannot vanish. A vanishing
mixed signed combination gives the canonical logarithm by the inverse
of the second weight. The conclusions hold for halves of the original
points in a group killed by an odd annihilator.
-/
namespace ECDLP.GroupReduction.Signed
open Finset

variable {G : Type*} [AddCommGroup G] {P Q : G} {m n D b : ℕ} {z w : Pattern}

def combination (D : ℕ) (z : Pattern) (P : G) :=
  (∑ i ∈ z.1, (D^i) • P) - ∑ i ∈ z.2, (D^i) • P

private theorem unsigned_smul (D : ℕ) (a : Finset ℕ) (P : G) :
    (unsigned D a) • P = ∑ i ∈ a, (D^i) • P := by
  induction a using Finset.induction_on with
  | empty => simp [unsigned]
  | @insert i a hi ih =>
    unfold unsigned at ih ⊢
    rw [sum_insert hi, add_nsmul, ih, sum_insert hi]

theorem weight_smul (hn : 0 < n) (hp : n • P = 0) (D : ℕ) (z : Pattern) :
    weight n D z • P = combination D z P := by
  have neg : (n - unsigned D z.2 % n) • P = -(unsigned D z.2 • P) :=
    signedResidue_smul hn hp (unsigned D z.2) true
  rw [weight, add_nsmul, neg, unsigned_smul, unsigned_smul, combination, sub_eq_add_neg]

def SingleFree (m D : ℕ) (P : G) : Prop :=
  ∀ z, Valid m z → combination D z P ≠ 0

def MixedFree (m D : ℕ) (P Q : G) : Prop :=
  ∀ z w, Valid m z → Valid m w → combination D z P + combination D w Q ≠ 0

/-- This formulation includes cases with just one nonempty polynomial.
Overlaps in the two subsets for the same point cancel identically. -/
def Free (m D : ℕ) (P Q : G) : Prop :=
  ∀ z w : Pattern, z.1 ⊆ range m → z.2 ⊆ range m →
    w.1 ⊆ range m → w.2 ⊆ range m → (z.1 ≠ z.2 ∨ w.1 ≠ w.2) →
    combination D z P + combination D w Q ≠ 0

theorem Safe.single (safe : Safe m n D) (hn : 0 < n) (hp : n • P = 0)
    (pn : P ≠ 0) : SingleFree m D P := by
  intro z valid
  rw [← weight_smul hn hp]
  exact unit_multiple_ne_zero hp pn (safe z valid)

theorem free_of_mixed (u : SingleFree m D P) (v : SingleFree m D Q)
    (h : MixedFree m D P Q) : Free m D P Q := by
  intro z w zl zr wl wr active
  by_cases ze : z.1 = z.2
  · have wz := active.resolve_left (not_ne_iff.mpr ze)
    have eq : combination D z P = 0 := by rw [combination, ze, sub_self]
    rw [eq, zero_add]
    exact v _ ⟨wl,wr,wz⟩
  by_cases we : w.1 = w.2
  · have eq : combination D w Q = 0 := by rw [combination, we, sub_self]
    rw [eq, add_zero]
    exact u _ ⟨zl,zr,ze⟩
  exact h _ _ ⟨zl,zr,ze⟩ ⟨wl,wr,we⟩

theorem signed_collision (safe : Safe m n D) (hn : 0 < n)
    (hp : n • P = 0) (hq : n • Q = 0) (vw : Valid m w)
    (hit : combination D z P + combination D w Q = 0) :
    LogSpec P Q (some (collisionScalar n (addOrderOf P) (weight n D z) (weight n D w) true)) := by
  apply collision_correct hn hp hq (safe w vw) true
  rw [weight_smul hn hp, weight_smul hn hq]
  exact add_eq_zero_iff_eq_neg.mp hit

def half (n : ℕ) (P : G) := inverse 2 n • P

theorem half_killed (hp : n • P = 0) : n • half n P = 0 := by
  rw [half, smul_comm, hp, smul_zero]

theorem double_half (co : Nat.Coprime 2 n) (hp : n • P = 0) : 2 • half n P = P := by
  rw [half, smul_comm, inverse_smul hp co]

theorem double_combination (hn : 0 < n) (co : Nat.Coprime 2 n) (hp : n • P = 0) :
    2 • combination D z (half n P) = combination D z P := by
  rw [← weight_smul hn (half_killed hp), smul_comm, double_half co hp, weight_smul hn hp]

theorem SingleFree.half (u : SingleFree m D P) (hn : 0 < n)
    (co : Nat.Coprime 2 n) (hp : n • P = 0) : SingleFree m D (Signed.half n P) := by
  intro z valid zero
  apply u z valid
  rw [← double_combination hn co hp, zero, smul_zero]

theorem Free.halves (free : Free m D P Q) (hn : 0 < n) (co : Nat.Coprime 2 n)
    (hp : n • P = 0) (hq : n • Q = 0) : Free m D (half n P) (half n Q) := by
  intro z w zl zr wl wr active zero
  apply free _ _ zl zr wl wr active
  rw [← double_combination hn co hp, ← double_combination hn co hq, ← smul_add, zero, smul_zero]

theorem signed_half_collision (safe : Safe m n D) (hn : 0 < n) (co : Nat.Coprime 2 n)
    (hp : n • P = 0) (hq : n • Q = 0) (vw : Valid m w)
    (hit : combination D z (half n P) + combination D w (half n Q) = 0) :
    LogSpec P Q (some (collisionScalar n (addOrderOf P) (weight n D z) (weight n D w) true)) := by
  apply signed_collision safe hn hp hq vw
  rw [← double_combination hn co hp, ← double_combination hn co hq, ← smul_add, hit, smul_zero]

theorem two_unit (rough : Rough (cutoff b) n) : Nat.Coprime 2 n := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro dvd
  have h := rough 2 Nat.prime_two dvd
  unfold cutoff at h
  have sq : 0 < (b+2)^2 := pow_pos (by omega) _
  omega

variable [DecidableEq G]

/-- Traversing both signed families takes at most 2^(4m) pattern pairs.
The zero polynomial in either family is skipped. -/
def mixedSearch (m n order D : ℕ) (P Q : G) : Option ℕ :=
  firstPattern m fun z => firstPattern m fun w =>
    if combination D z P + combination D w Q = 0 then
      some (collisionScalar n order (weight n D z) (weight n D w) true)
    else none

theorem mixedSearch_none (order : ℕ) :
    mixedSearch m n order D P Q = none ↔ MixedFree m D P Q := by
  rw [mixedSearch, firstPattern_none]
  simp only [firstPattern_none]
  constructor
  · intro h z w vz vw hit
    have miss := h z vz w vw
    rw [ite_eq_left hit] at miss
    contradiction
  · intro free z vz w vw
    rw [ite_eq_right (free z w vz vw)]

theorem mixedSearch_found (safe : Safe m n D) (hn : 0 < n)
    (hp : n • P = 0) (hq : n • Q = 0) {k : ℕ}
    (e : mixedSearch m n (addOrderOf P) D P Q = some k) : LogSpec P Q (some k) := by
  obtain ⟨z, _, first⟩ := firstPattern_found e
  obtain ⟨w, vw, last⟩ := firstPattern_found first
  split at last
  · rename_i hit
    rw [← last]
    exact signed_collision safe hn hp hq vw hit
  · contradiction

theorem mixedSearch_certifies_halves (safe : Safe m n D) (hn : 0 < n)
    (co : Nat.Coprime 2 n) (hp : n • P = 0) (hq : n • Q = 0) (pn : P ≠ 0) (qn : Q ≠ 0)
    {order : ℕ} (e : mixedSearch m n order D P Q = none) :
    Free m D (half n P) (half n Q) := by
  have mixed := (mixedSearch_none _).mp e
  exact (free_of_mixed (safe.single hn hp pn) (safe.single hn hq qn) mixed).halves hn co hp hq

end ECDLP.GroupReduction.Signed
