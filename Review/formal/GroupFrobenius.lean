import Review.formal.GroupParallelogram
import Review.formal.GroupTraceDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
Actual finite fields and general Weierstrass equations. Frobenius is the
coordinatewise power endomorphism on the base change to the algebraic
closure. Its polynomial identity is proved from the degree law above.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p l b : ℕ} {W : Affine K}

scoped instance ellipticBase [W.IsElliptic] : (W⁄L).IsElliptic := by
  exact inferInstanceAs (W.map (algebraMap K L)).IsElliptic

lemma auxiliary_nonzero [CharP K p] (prime : p.Prime) (aux : l.Prime) (ne : l ≠ p) :
    (l:K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact fun h => ne ((Nat.prime_dvd_prime_iff_eq prime aux).mp h).symm

lemma root_iff [DecidableEq L] {x y : L} (h : (W⁄L).Nonsingular x y)
    (pos : 0 < l) : (Ladder.denominator W l).eval₂ (algebraMap K L) x = 0 ↔
      l • Point.some x y h = 0 := by
  rw [Ladder.denominator_eval]
  exact Ladder.hit_iff h _ pos

lemma exists_aux [IsAlgClosed L] [DecidableEq L]
    (W : Affine K) [W.IsElliptic] (large : 1 < l) (nz : (l:K) ≠ 0) :
    ∃ R : (W⁄L).Point, R ≠ 0 ∧ l • R = 0 := by
  let A := Ladder.denominator W l
  have pos : 0 < (A.map (algebraMap K L)).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
    exact Ladder.denominator_positive W large nz
  have deg : (A.map (algebraMap K L)).degree ≠ 0 :=
    fun e => pos.ne' (natDegree_eq_of_degree_eq_some (n:=0) (by simpa using e))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ deg
  obtain ⟨y,hy⟩ := exists_ordinate (W⁄L) x
  refine ⟨Point.some x y hy, Point.some_ne_zero hy, (root_iff hy (by omega)).mp ?_⟩
  rwa [← eval_map]

variable [Fintype K]

lemma characteristic_size (K : Type*) [Field K] [Fintype K] (p : ℕ) [CharP K p] :
    p.Prime ∧ p ≤ Fintype.card K := by
  obtain ⟨a,prime,eq⟩ := FiniteField.card K p
  exact ⟨prime, eq.symm ▸ Nat.le_self_pow (by exact a.ne_zero) _⟩

variable [DecidableEq L]

def frob (W : Affine K) (L : Type*) [Field L] [Algebra K L] [DecidableEq L] : End (W⁄L) :=
  Point.map (FiniteField.frobeniusAlgHom K L)

lemma frob_power (W : Affine K) : Power (Fintype.card K) (frob W L) where
  inj := Point.map_injective _
  x P := by
    cases P with
    | zero => exact (one_pow _).symm
    | some => rfl
  y P := by
    cases P with
    | zero => exact (zero_pow (Fintype.card_pos (α:=K)).ne').symm
    | some => rfl

variable [IsAlgClosed L] [W.IsElliptic]

lemma frob_certificate (W : Affine K) [W.IsElliptic] :
    ∃ n, 0 < n ∧ n < 2*(Fintype.card K+1) ∧ Holds (Fintype.card K) n (frob W L) :=
  (frob_power W).certificate Fintype.one_lt_card

variable [DecidableEq K]

omit [IsAlgClosed L] [W.IsElliptic] in
lemma to_base {n : ℕ} (kills : ∀ P, frob W L P = P → n • P = 0) :
    ∀ P : W.Point, n • P = 0 := by
  intro P
  have q := kills (Point.baseChange (W':=W) K L P)
    (Point.map_baseChange (W':=W) (FiniteField.frobeniusAlgHom K L) P)
  let i : W.Point →+ (W⁄L).Point := Point.baseChange (W':=W) K L
  have hi : Function.Injective i := Point.map_injective (W':=W) (Algebra.ofId K L)
  apply hi
  rw [map_nsmul, map_zero]
  exact q

theorem preliminary [CharP K p] {test : ℕ → ℕ → Bool}
    (room : 2*(Fintype.card K+1) ≤ 2^b)
    (ok : TestSpec (Fintype.card K) p b (frob W L) test) :
    let n := recoverScalar b p test
    0 < n ∧ n ≤ 2^b ∧ ∀ P : W.Point, n • P = 0 := by
  obtain ⟨prime,small⟩ := characteristic_size K p
  obtain ⟨pos, size, kills⟩ := annihilator (frob_certificate W)
    (frob_power W).inj prime.pos small room ok
  exact ⟨pos, size, to_base kills⟩

end ECDLP.GroupReduction.Trace
