import Review.formal.GroupSignedSolver

/-!
A guarded variant for a rank-two elliptic construction whose proof of
correctness uses the existence of a logarithm. The log backend may
return arbitrary bits on nonmembers. A final comparison in the original
point group rejects every false positive. It never needs the unknown
order on input.
-/
namespace ECDLP.GroupReduction.Signed.Guarded
open ECDLP.Parameters

variable {G : Type*} [AddCommGroup G] {P Q : G} {b p n D : ℕ}

/-- Total Boolean functions are supplied by Backend. Only the logarithm
query, and only on nonmembers, lacks a correctness obligation. -/
structure MarkerSpec (b p : ℕ) (backend : Backend G) : Prop where
  order : ∀ n D, RadixData b p n D → Safe (horizon b) n D → ∀ U,
    n • U = 0 → U ≠ 0 → SingleFree (horizon b) D (half n U) →
      Reports n U (-U) (backend.orderQuery n D U)
  logarithm : ∀ n D, RadixData b p n D → Safe (horizon b) n D → ∀ U V,
    n • U = 0 → n • V = 0 → U ≠ 0 → V ≠ 0 →
    Free (horizon b) D (half n U) (half n V) →
    (∃ k : ℕ, k • U = V) → Reports n U V (backend.logQuery n D U V)

variable [DecidableEq G]

def check (order : ℕ) (P Q : G) : Option ℕ → Option ℕ
  | none => none
  | some k => if k < order ∧ k • P = Q then some k else none

lemma check_correct {out : Option ℕ}
    (good : (∃ k : ℕ, k • P = Q) → LogSpec P Q out) :
    LogSpec P Q (check (addOrderOf P) P Q out) := by
  cases out with
  | none => exact fun k e => good ⟨k,e⟩ k e
  | some k =>
    rw [check]
    split
    · rename_i hit
      exact hit
    · rename_i bad
      exact fun i hi => bad (good ⟨i,hi⟩)

/-- Only the branch invoking the rank-two query needs the guard. -/
def finish (b n D : ℕ) (backend : Backend G) (P Q : G) : Answer :=
  let order := readOrder b n (backend.orderQuery n D P)
  ⟨order, if Q = 0 then some 0 else
    match mixedSearch (horizon b) n order D P Q with
    | some k => some k
    | none => check order P Q (cappedSearch b n (backend.logQuery n D P Q))⟩

theorem finish_correct {backend : Backend G} (ok : MarkerSpec b p backend)
    (data : RadixData b p n D) (safe : Safe (horizon b) n D)
    (hp : n • P = 0) (hq : n • Q = 0) (pn : P ≠ 0) :
    Correct P Q (finish b n D backend P Q) := by
  have pos := order_pos_of_killed data.positive hp
  have fits := Nat.le_of_dvd data.positive (addOrderOf_dvd_of_nsmul_eq_zero hp)
  have co := two_unit data.rough
  have single := (safe.single data.positive hp pn).half data.positive co hp
  have reports := ok.order n D data safe _ hp pn single
  have ord := readOrder_correct reports data.size pos fits
  refine ⟨ord, ?_⟩
  simp only [finish, ord]
  by_cases z : Q = 0
  · rw [ite_eq_left z]
    exact ⟨pos, (zero_smul ℕ P).trans z.symm⟩
  rw [ite_eq_right z]
  cases e : mixedSearch (horizon b) n (addOrderOf P) D P Q with
  | some k => exact mixedSearch_found safe data.positive hp hq e
  | none =>
    have free := mixedSearch_certifies_halves safe data.positive co hp hq pn z e
    apply check_correct
    intro member
    exact cappedSearch_correct (ok.logarithm n D data safe _ _ hp hq pn z free member)
      data.size pos fits

def residual (b : ℕ) (backend : Backend G) (n : ℕ) (P Q : G) : Answer :=
  if P = 0 then ⟨1, if Q = 0 then some 0 else none⟩ else
  match choose b (horizon b) (2^width b+1) n with
  | none => ⟨0, none⟩
  | some D => finish b n D backend P Q

theorem residual_correct (hb : 0 < b) {backend : Backend G} (ok : MarkerSpec b p backend)
    (pos : 0 < n) (size : n ≤ 2^b) (away : ¬p ∣ n) (rough : Rough (threshold b (horizon b)) n)
    (hp : n • P = 0) (hq : n • Q = 0) : Correct P Q (residual b backend n P Q) := by
  rw [residual]
  by_cases z : P = 0
  · rw [ite_eq_left z, z]
    by_cases e : Q = 0
    · simp [Correct, LogSpec, e]
    · simp [Correct, LogSpec, e, Ne.symm e]
  rw [ite_eq_right z]
  obtain ⟨D, found, data, safe⟩ := choose_data hb pos size away rough
  rw [found]
  exact finish_correct ok data safe hp hq z

def solve (b p n : ℕ) (pDigit : G → G → Option ℕ) (backend : Backend G) (P Q : G) : Answer :=
  streamSolve b p (threshold b (horizon b)) n pDigit (residual b backend) P Q

theorem solve_correct (hb : 0 < b) (pp : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : G → G → Option ℕ}
    (digit : threshold b (horizon b) < p → DigitSpec p pDigit)
    {backend : Backend G} (ok : MarkerSpec b p backend) :
    Correct P Q (solve b p n pDigit backend P Q) := by
  apply streamSolve_correct pp pos size hp hq digit
  intro r pr bound away rough U V hu hv
  exact residual_correct hb ok pr bound away rough hu hv

theorem solve_contract (hb : 0 < b) (pp : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : G → G → Option ℕ}
    (digit : threshold b (horizon b) < p → DigitSpec p pDigit)
    {backend : Backend G} (ok : MarkerSpec b p backend) :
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

end ECDLP.GroupReduction.Signed.Guarded
