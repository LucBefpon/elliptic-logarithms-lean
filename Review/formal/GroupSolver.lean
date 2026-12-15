import Review.formal.GroupSplit
import Review.formal.GroupPrefix
import Review.formal.Parameters

/-!
End-to-end group reduction conditional on two explicit interfaces.
The group order or another positive annihilator is input. The remaining
mathematical tasks are constructing the two elliptic prefix tests and,
in large characteristic, a p-torsion digit solver. This file does not
charge bit complexity to either interface or to the group operations.
-/
namespace ECDLP.GroupReduction

open ECDLP.Parameters

variable {G : Type*} [AddCommGroup G] {P Q : G} {b p n D m : ℕ}

/-- Only the powers through 2d-2 on the base and d-1 on the target are
needed. Testing through 2d on both makes the two lists symmetric. -/
def horizon (b : ℕ) := 2 * dim b

theorem horizon_le (hb : 0 < b) : horizon b ≤ 2*b := by
  have big : 1 < width b := by
    have low := Parameters.low b
    have pos := Nat.mul_pos hb (show 0 < bits b from Nat.succ_pos _)
    by_contra bad
    have le := Nat.le_of_not_gt bad
    have sq := Nat.mul_le_mul le le
    omega
  exact Nat.mul_le_mul_left 2 (show dim b ≤ b from Nat.div_lt_self hb big)

theorem rough_order (pos : 0 < n) (rough : Rough (cutoff b) n)
    (hp : n • P = 0) (nz : P ≠ 0) : cutoff b < addOrderOf P := by
  obtain ⟨l, prime, dvd⟩ := Nat.exists_prime_and_dvd
    (show addOrderOf P ≠ 1 from fun h => nz (AddMonoid.addOrderOf_eq_one_iff.mp h))
  exact (rough l prime (dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero hp))).trans_le
    (Nat.le_of_dvd (order_pos_of_killed pos hp) dvd)

/-- Information supplied to the marker proof about the residual group
and the radix returned by the finite search. -/
structure RadixData (b p n D : ℕ) : Prop where
  positive : 0 < n
  size : n ≤ 2^b
  away : ¬p ∣ n
  rough : Rough (cutoff b) n
  coprime : D.Coprime n
  odd : Odd D
  lower : 2^width b < D
  upper : D < 2^(2*width b+9)
  room : 2^b < D^dim b

structure PowerList (b n D : ℕ) (P : G) : Prop where
  killed : n • P = 0
  large : cutoff b < addOrderOf P
  nonzero : ∀ i : ℕ, (D^i) • P ≠ 0
  preserved : ∀ i : ℕ, addOrderOf ((D^i) • P) = addOrderOf P
  apart : ∀ i j : ℕ, i < j → j ≤ horizon b →
    (D^j) • P ≠ (D^i) • P ∧ (D^j) • P ≠ -((D^i) • P)

theorem powerList_of_avoids (data : RadixData b p n D) (hp : n • P = 0)
    (nz : P ≠ 0) (avoid : Avoids D (horizon b) P) : PowerList b n D P :=
  ⟨hp, rough_order data.positive data.rough hp nz,
    fun i => unit_multiple_ne_zero hp nz (data.coprime.pow_left i),
    fun i => unit_order_preserved hp (data.coprime.pow_left i),
    fun _ _ => separated_powers hp data.coprime avoid⟩

def CrossFree (m D : ℕ) (P Q : G) : Prop :=
  ∀ i ≤ m, ∀ j ≤ m, (D^i) • P ≠ (D^j) • Q ∧ (D^i) • P ≠ -((D^j) • Q)

def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m+1)).flatMap fun i => (List.range (m+1)).map fun j => (i,j)

theorem pairs_mem {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : (i,j) ∈ pairs m := by
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
    List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩

theorem pairs_length (m : ℕ) : (pairs m).length = (m+1)*(m+1) := by
  have h (l : List ℕ) :
      (l.flatMap fun i => (List.range (m+1)).map fun j => (i,j)).length = l.length * (m+1) := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [pairs, h, List.length_range]

/-- The first query uses the positive scalars 1,...,t. The second
uses the scalars 0,...,t-1. Both expose only a single bit. -/
structure Backend (G : Type*) where
  orderQuery : ℕ → ℕ → G → ℕ → Bool
  logQuery : ℕ → ℕ → G → G → ℕ → Bool

structure BackendSpec (b p : ℕ) (backend : Backend G) : Prop where
  order : ∀ n D, RadixData b p n D → ∀ U, PowerList b n D U →
    Reports n U (-U) (backend.orderQuery n D U)
  logarithm : ∀ n D, RadixData b p n D → ∀ U V,
    PowerList b n D U → PowerList b n D V → CrossFree (horizon b) D U V →
      Reports n U V (backend.logQuery n D U V)

variable [DecidableEq G]

def finish (b n D : ℕ) (backend : Backend G) (P Q : G) : Answer :=
  let order := readOrder b n (backend.orderQuery n D P)
  ⟨order, if Q = 0 then some 0 else
    match findCollision n order D P Q (pairs (horizon b)) with
    | some k => some k
    | none => cappedSearch b n (backend.logQuery n D P Q)⟩

theorem finish_correct {backend : Backend G} (ok : BackendSpec b p backend)
    (data : RadixData b p n D) (base : PowerList b n D P)
    (target : Q ≠ 0 → PowerList b n D Q) : Correct P Q (finish b n D backend P Q) := by
  have pos := order_pos_of_killed data.positive base.killed
  have fits := Nat.le_of_dvd data.positive (addOrderOf_dvd_of_nsmul_eq_zero base.killed)
  have ord := readOrder_correct (ok.order n D data _ base) data.size pos fits
  refine ⟨ord, ?_⟩
  simp only [finish, ord]
  by_cases z : Q = 0
  · rw [ite_eq_left z]
    exact ⟨pos, (zero_smul ℕ P).trans z.symm⟩
  rw [ite_eq_right z]
  have other := target z
  have cert := findCollision_correct data.positive base.killed other.killed
    data.coprime (pairs (horizon b))
  cases e : findCollision n (addOrderOf P) D P Q (pairs (horizon b)) with
  | some k => rw [e] at cert; exact cert
  | none =>
    rw [e] at cert
    have free : CrossFree (horizon b) D P Q := fun i hi j hj => cert (i,j) (pairs_mem hi hj)
    exact cappedSearch_correct (ok.logarithm n D data _ _ base other free) data.size pos fits

def roughSolve (b : ℕ) (backend : Backend G) (n : ℕ) (P Q : G) : Answer :=
  if P = 0 then ⟨1, if Q = 0 then some 0 else none⟩ else
  match chooseRadix b (horizon b) (2^width b+1) n P (if Q = 0 then P else Q) with
  | none => ⟨0, none⟩
  | some D => finish b n D backend P Q

theorem roughSolve_correct (hb : 0 < b) {backend : Backend G} (ok : BackendSpec b p backend)
    (pos : 0 < n) (size : n ≤ 2^b) (away : ¬p ∣ n) (rough : Rough (cutoff b) n)
    (hp : n • P = 0) (hq : n • Q = 0) : Correct P Q (roughSolve b backend n P Q) := by
  rw [roughSolve]
  by_cases z : P = 0
  · rw [ite_eq_left z, z]
    by_cases e : Q = 0
    · simp [Correct, LogSpec, e]
    · simp [Correct, LogSpec, e, Ne.symm e]
  rw [ite_eq_right z]
  let V := if Q = 0 then P else Q
  have vk : n • V = 0 := by unfold V; split <;> assumption
  have vn : V ≠ 0 := by unfold V; split <;> assumption
  have hm := horizon_le hb
  obtain ⟨j, hj, found, co, base, other⟩ :=
    chooseRadix_correct (2^width b+1) pos size rough hm hp vk z vn
  rw [found]
  let D := candidate (2^width b+1) j
  have seed := (Parameters.floor b).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Parameters.long hb))
  obtain ⟨odd, lower, upper⟩ := candidate_size (width_pos b) seed hm hj
  have data : RadixData b p n D :=
    ⟨pos, size, away, rough, co, odd, lower, upper,
      radix_room (show 0 < dim b from Nat.succ_pos _) (Parameters.cover b).le lower⟩
  refine finish_correct ok data (powerList_of_avoids data hp z base) ?_
  intro nz
  have ve : V = Q := ite_eq_right nz
  exact ve ▸ powerList_of_avoids data vk vn other

/-- Factor only the characteristic part and the small-prime parts. -/
def solve (b p n : ℕ) (pDigit : G → G → Option ℕ) (backend : Backend G) (P Q : G) : Answer :=
  splitSolve b p (cutoff b) n
    (if p ≤ cutoff b then fun U V => scan U V p else pDigit)
    (roughSolve b backend) P Q

theorem solve_correct (hb : 0 < b) (pp : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : G → G → Option ℕ}
    (digit : cutoff b < p → DigitSpec p pDigit)
    {backend : Backend G} (ok : BackendSpec b p backend) :
    Correct P Q (solve b p n pDigit backend P Q) := by
  apply splitSolve_correct pp pos size hp hq
  · split
    · exact scan_correct pp.pos
    · rename_i big
      exact digit (Nat.lt_of_not_ge big)
  · intro r pr bound away rough U V hu hv
    exact roughSolve_correct hb ok pr bound away rough hu hv

theorem solve_contract (hb : 0 < b) (pp : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : G → G → Option ℕ}
    (digit : cutoff b < p → DigitSpec p pDigit)
    {backend : Backend G} (ok : BackendSpec b p backend) :
    let answer := solve b p n pDigit backend P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) := by
  have spec := solve_correct hb pp pos size hp hq digit ok
  refine ⟨spec.1, spec.2.none_iff (order_pos_of_killed pos hp), ?_, ?_⟩
  · intro k
    rw [spec.1]
    exact spec.2.some_iff k
  · intro k e j h
    exact LogSpec.least ((spec.2.some_iff k).mp e) h

end ECDLP.GroupReduction
