import Review.formal.GroupTrace
import Review.formal.PrimeSupply

/-!
Schoof-style residue tests with no torsion-rank or point-count hypothesis.
Each test may select **any** nonzero geometric point killed by the
auxiliary prime. The choices need not agree between tests.
-/

namespace ECDLP.GroupReduction.Trace
open SignedCRT

variable {G : Type*} [AddCommGroup G] {F : G →+ G} {q n p b l : ℕ}

def Holds (q n : ℕ) (F : G →+ G) : Prop :=
  ∀ R, F (F R) + q • R + n • F R = (q+1) • F R

theorem of_orbit {M : Type*} [AddCommGroup M] {D : Degree M}
    {I J X : M} (orbit : D.Orbit q I J X) (ev : G → M →+ G)
    (id : ∀ R, ev R I = R) (first : ∀ R, ev R J = F R) (second : ∀ R, ev R X = F (F R)) :
    ∃ n, 0 < n ∧ n < 2 * (q+1) ∧ Holds q n F := by
  obtain ⟨n, pos, small, eq⟩ := orbit.certificate
  refine ⟨n, pos, small, fun R => ?_⟩
  simpa only [map_add, map_nsmul, id, first, second] using congrArg (ev R) eq

lemma Holds.kills (ok : Holds q n F) {P : G} (fixed : F P = P) : n • P = 0 := by
  have eq := ok P
  rw [fixed, fixed, add_smul, one_smul, add_comm P] at eq
  exact add_left_cancel (eq.trans (add_zero _).symm)

theorem test_iff (ok : Holds q n F) (inj : Function.Injective F)
    (prime : l.Prime) (j : ℕ) {R : G} (nz : R ≠ 0) (torsion : l • R = 0) :
    F (F R) + q • R + j • F R = (q+1) • F R ↔ j ≡ n [MOD l] := by
  let : Fact l.Prime := ⟨prime⟩
  have order : addOrderOf R = l := addOrderOf_eq_prime torsion nz
  rw [← ok R, add_right_inj, ← map_nsmul, ← map_nsmul, inj.eq_iff,
    nsmul_eq_nsmul_iff_modEq, order]

def TestSpec (q p b : ℕ) (F : G →+ G) (test : ℕ → ℕ → Bool) : Prop :=
  ∀ l, 2 < l → l < span 2 (b+b) → l.Prime → l ≠ p → ∀ j < l,
    ∃ R, R ≠ 0 ∧ l • R = 0 ∧
      (test l j = true ↔ F (F R) + q • R + j • F R = (q+1) • F R)

/-- Descending exhaustive search. A failed search returns zero. -/
def scan (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if test j then j else scan test j

theorem scan_eq {test : ℕ → Bool} {r m : ℕ} (lt : r < m)
    (spec : ∀ j < m, test j = true ↔ j = r) : scan test m = r := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [scan]
    by_cases e : m = r
    · rw [ite_eq_left ((spec m (by omega)).mpr e), e]
    · rw [ite_eq_right (mt (spec m (by omega)).mp e)]
      exact ih (by omega) (fun j hj => spec j (by omega))

lemma read_digit (ok : Holds q n F) (inj : Function.Injective F)
    {test : ℕ → ℕ → Bool} (spec : TestSpec q p b F test)
    (odd : 2 < l) (bound : l < span 2 (b+b)) (prime : l.Prime) (ne : l ≠ p) :
    scan (test l) l = n % l := by
  refine scan_eq (Nat.mod_lt _ prime.pos) fun j hj => ?_
  obtain ⟨R, nz, torsion, good⟩ := spec _ odd bound prime ne j hj
  rw [good, test_iff ok inj prime _ nz torsion]
  exact ⟨fun e => (Nat.mod_eq_of_lt hj).symm.trans e,
    fun e => (Nat.mod_eq_of_lt hj).trans e⟩

/-- Recover p times the unknown scalar to remove the characteristic
from the trial primes without modifying the prime iterator. -/
def scaled (b p : ℕ) (test : ℕ → ℕ → Bool) : ℤ :=
  fromPrimes (2^(b+b)+1) 2 (b+b) fun l =>
    if l = p then 0 else ↑p * ↑(scan (test l) l)

def recoverScalar (b p : ℕ) (test : ℕ → ℕ → Bool) : ℕ :=
  (scaled b p test).toNat / p

theorem recovery (ok : Holds q n F) (inj : Function.Injective F)
    (pos : 0 < p) (small : p ≤ 2^b) (size : n ≤ 2^b)
    {test : ℕ → ℕ → Bool} (spec : TestSpec q p b F test) :
    recoverScalar b p test = n := by
  have nonneg : 0 ≤ (p : ℤ) * n := by positivity
  have h : (p : ℤ) * n ≤ 2^(b+b) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul small size
  have same : scaled b p test = ↑p * ↑n := by
    unfold scaled
    rw [fromPrimes_eq _ _ (z := ↑p * ↑n) (by rwa [abs_of_nonneg nonneg])]
    · exact Int.emod_eq_of_lt nonneg (by omega)
    intro l odd bound prime
    split
    · rename_i e
      subst l
      simp [Int.ModEq]
    · rename_i ne
      rw [read_digit ok inj spec odd bound prime ne]
      exact (Int.natCast_modEq_iff.mpr (Nat.mod_modEq n l)).mul_left _
  rw [recoverScalar, same, ← Nat.cast_mul, Int.toNat_natCast, Nat.mul_div_cancel_left _ pos]

theorem annihilator (cert : ∃ n, 0 < n ∧ n < 2 * (q+1) ∧ Holds q n F)
    (inj : Function.Injective F) (pos : 0 < p) (small : p ≤ q) (room : 2 * (q+1) ≤ 2^b)
    {test : ℕ → ℕ → Bool} (spec : TestSpec q p b F test) :
    let n := recoverScalar b p test
    0 < n ∧ n ≤ 2^b ∧ ∀ P, F P = P → n • P = 0 := by
  obtain ⟨n, hn, bound, ok⟩ := cert
  dsimp only
  rw [recovery ok inj pos (by omega) (by omega) spec]
  exact ⟨hn, by omega, fun P hp => ok.kills hp⟩

end ECDLP.GroupReduction.Trace
