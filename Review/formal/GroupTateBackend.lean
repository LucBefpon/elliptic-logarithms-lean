import Review.formal.GroupTateSupport
import Review.formal.GroupBoxQueries
import Review.formal.GroupGuardedMiller

/-!
The remaining interface is the evaluation of sums over a single digit
box. It suffices to distinguish zero from nonzero. This allows an
arbitrary nonzero scale depending on the box, the input and the prefix.
No such test is required on nonmembers in the two-point case.
-/
namespace ECDLP.GroupReduction.RadixBox
open ECDLP.Parameters

variable {K : Type} [Field K] [DecidableEq K] {d b p n D : ℕ}

/-- Only a box sum appears inside the specification. The actual callback
does not receive an expanded list of digits. -/
def Agrees (n D : ℕ) (read : Reader d K) (f : (Fin d → ℤ) → K) : Prop :=
  ∀ t ≤ n, ∀ lo B, ValidBox D lo B →
    (read t lo B ≠ 0 ↔ (∑ x ∈ Poisson.box lo B, f x) ≠ 0)

lemma reports_of_agreement {G : Type*} [AddCommGroup G] {P Q : G}
    (pos : 0 < D) (room : n < D^d) {read : Reader d K} {f : (Fin d → ℤ) → K}
    (agree : Agrees n D read f)
    (support : ∀ x, Valid D x → (f x ≠ 0 ↔ (value D x).toNat • P = Q)) :
    Reports n P Q (query D read) := by
  let S := fun lo B => ∑ x ∈ Poisson.box lo B, f x
  let scale := fun t lo B => if S lo B = 0 then 1 else read t lo B / S lo B
  apply reports_of_boxes pos room (weight := fun t lo B x => scale t lo B * f x)
  constructor
  · intro t ht lo B valid
    have e : read t lo B ≠ 0 ↔ S lo B ≠ 0 := agree _ ht _ _ valid
    rw [← Finset.mul_sum]
    change read t lo B = scale t lo B * S lo B
    by_cases z : S lo B = 0
    · have h := not_not.mp (fun bad => e.mp bad z)
      rw [z, mul_zero, h]
    · simp [scale, z]
  · intro t ht lo B valid x hx _
    have e : read t lo B ≠ 0 ↔ S lo B ≠ 0 := agree _ ht _ _ valid
    have nz : scale t lo B ≠ 0 := by
      unfold scale
      split
      · exact one_ne_zero
      · rename_i h
        exact div_ne_zero (e.mpr h) h
    rw [mul_ne_zero_iff, and_iff_right nz, support x (inside valid hx)]

variable {W : WeierstrassCurve.Affine K}

structure BoxBackend (b : ℕ) (W : WeierstrassCurve.Affine K) where
  order : ℕ → ℕ → W.Point → Reader (dim b) K
  logarithm : ℕ → ℕ → W.Point → W.Point → Reader (dim b) K

def BoxBackend.queries (B : BoxBackend b W) : Backend W.Point where
  orderQuery n D P := query D (B.order n D P)
  logQuery n D P Q := query D (B.logarithm n D P Q)

structure ExactBoxes (p : ℕ) (B : BoxBackend b W) : Prop where
  order : ∀ n D, RadixData b p n D → Signed.Safe (horizon b) n D → ∀ P,
    n • P = 0 → P ≠ 0 → Signed.SingleFree (horizon b) D (Signed.half n P) →
    Agrees n D (B.order n D P) (orderTerm n D P)
  logarithm : ∀ n D, RadixData b p n D → Signed.Safe (horizon b) n D → ∀ P Q,
    n • P = 0 → n • Q = 0 → P ≠ 0 → Q ≠ 0 →
    Signed.Free (horizon b) D (Signed.half n P) (Signed.half n Q) →
    (∃ k : ℕ, k • P = Q) →
    Agrees n D (B.logarithm n D P Q) (logTerm n D P Q)

theorem ExactBoxes.valid [CharP K p] {B : BoxBackend b W} (ok : ExactBoxes p B) :
    Signed.Guarded.MarkerSpec b p B.queries := by
  constructor
  · intro n D data safe P hp pn free
    exact reports_of_agreement ((Nat.two_pow_pos _).trans data.lower)
      (data.size.trans_lt data.room) (ok.order n D data safe _ hp pn free)
      (fun _ => order_support data hp pn free)
  · intro n D data safe P Q hp hq pn qn free member
    exact reports_of_agreement ((Nat.two_pow_pos _).trans data.lower)
      (data.size.trans_lt data.room) (ok.logarithm n D data safe _ _ hp hq pn qn free member)
      (fun _ => log_support data hp hq pn qn free member)

/-- A single conditional theorem for general Weierstrass curves. The
characteristic digit is only needed above the signed-radix cutoff. -/
theorem box_contract [CharP K p] {P Q : W.Point}
    (hb : 0 < b) (prime : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : W.Point → W.Point → Option ℕ}
    (digit : Signed.threshold b (horizon b) < p → DigitSpec p pDigit)
    {B : BoxBackend b W} (ok : ExactBoxes p B) :
    let answer := Signed.Guarded.solve b p n pDigit B.queries P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  Signed.Guarded.solve_contract hb prime pos size hp hq digit ok.valid

/-- In characteristics two and three no short model is required. -/
theorem small_characteristic [CharP K p] {P Q : W.Point}
    (hb : 0 < b) (prime : p.Prime) (small : p ≤ 3) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0)
    {B : BoxBackend b W} (ok : ExactBoxes p B) :
    let answer := Signed.Guarded.solve b p n (fun _ _ => none) B.queries P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  box_contract hb prime pos size hp hq
    (fun gt => False.elim (small.not_gt (Miller.large_characteristic gt))) ok

section Short
open Polynomial Miller
variable [prime : Fact p.Prime]

theorem polynomial_basis {f : (ZMod p)[X]} [Fact (Irreducible f)]
    {a c : AdjoinRoot f} [(curve a c).IsElliptic] (monic : f.Monic)
    (hb : 0 < b) (pos : 0 < n) (size : n ≤ 2^b)
    {P Q : (curve a c).Point} (hp : n • P = 0) (hq : n • Q = 0)
    {B : BoxBackend b (curve a c)} (ok : ExactBoxes p B) :
    let answer := Signed.Guarded.solve b p n
      (digit slope (constantTerm monic) p) B.queries P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) := by
  let : CharP (AdjoinRoot f) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) p prime.out.ne_zero
  exact Miller.Guarded.polynomial_basis_contract monic hb pos size hp hq ok.valid

theorem prime_field {a c : ZMod p} [(curve a c).IsElliptic]
    (hb : 0 < b) (pos : 0 < n) (size : n ≤ 2^b)
    {P Q : (curve a c).Point} (hp : n • P = 0) (hq : n • Q = 0)
    {B : BoxBackend b (curve a c)} (ok : ExactBoxes p B) :
    let answer := Signed.Guarded.solve b p n (digit slope ZMod.val p) B.queries P Q
    answer.order = addOrderOf P ∧
    (answer.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
    (∀ k, answer.log? = some k ↔ k < answer.order ∧ k • P = Q) ∧
    (∀ k, answer.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) :=
  Miller.Guarded.prime_field_contract hb pos size hp hq ok.valid

end Short
end ECDLP.GroupReduction.RadixBox
