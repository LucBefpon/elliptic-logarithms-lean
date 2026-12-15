import Review.formal.GroupPrefixBoxes
import Review.formal.GroupGuarded

/-!
The query reduction only needs support of the marker on each active box.
In particular the common nonzero scale may change with the prefix and
with the box. Nothing is required when an interval contains two hits.
-/
namespace ECDLP.GroupReduction.RadixBox

open Finset
variable {d D n t : ℕ} {A : Type*} [AddCommMonoid A] [DecidableEq A]
  {G : Type*} [AddCommGroup G] {P Q : G}

abbrev Reader (d : ℕ) (A : Type*) := ℕ → (Fin d → ℤ) → (Fin d → ℤ) → A

def query (D : ℕ) (read : Reader d A) (t : ℕ) : Bool :=
  decide (visit d D t (read t) ≠ 0)

/-- The mathematical summands may depend on both corners. -/
structure BoxSupport (D n : ℕ) (P Q : G) (read : Reader d A)
    (weight : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → A) : Prop where
  exact_sum : ∀ t ≤ n, ∀ lo B, ValidBox D lo B →
    read t lo B = ∑ z ∈ Poisson.box lo B, weight t lo B z
  support : ∀ t ≤ n, ∀ lo B, ValidBox D lo B → ∀ z ∈ Poisson.box lo B,
    (value D z).toNat < t → (weight t lo B z ≠ 0 ↔ (value D z).toNat • P = Q)

lemma earlier (pos : 0 < D) (room : t < D^d) {i : Fin d}
    (hi : i ∈ active (digits d D t)) {x : Fin d → ℤ}
    (hx : x ∈ Poisson.box (lower (digits d D t) i) (lengths D (digits d D t) i)) :
    (value D x).toNat < t := by
  obtain ⟨v, e⟩ := (box_iff (valid_digits pos d t) i).mp ⟨hi, hx⟩
  have l := e.lt v (valid_digits pos d t)
  rw [value_digits pos room] at l
  have := value_nonneg v
  omega

theorem reports_of_boxes (pos : 0 < D) (room : n < D^d) {read : Reader d A}
    {weight : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → A}
    (ok : BoxSupport D n P Q read weight) :
    Reports n P Q (query D read) := by
  constructor
  · intro t ht empty
    rw [query, decide_eq_false_iff_not, not_not]
    apply sum_eq_zero
    intro i hi
    have good := valid_box (valid_digits pos d t) hi
    rw [ok.exact_sum _ ht _ _ good]
    apply sum_eq_zero
    intro x hx
    have early := earlier pos (ht.trans_lt room) hi hx
    exact not_not.mp (fun nz => empty _ early ((ok.support _ ht _ _ good _ hx early).mp nz))
  · intro t ht r hr hit unique
    let y := digits d D t
    let z := digits d D r
    have rt := ht.trans_lt room
    have vy : Valid D y := valid_digits pos _ _
    have vz : Valid D z := valid_digits pos _ _
    have ez : value D z = r := value_digits pos (hr.trans rt)
    have ey : value D y = t := value_digits pos rt
    have lt : value D z < value D y := by rw [ez, ey]; omega
    obtain ⟨k, diff⟩ := diff_of_lt vz vy lt
    obtain ⟨hk, hz⟩ := (box_iff vy k).mpr ⟨vz,diff⟩
    have only (i : Fin d) (hi : i ∈ active y) (x : Fin d → ℤ)
        (hx : x ∈ Poisson.box (lower y i) (lengths D y i))
        (nz : weight t (lower y i) (lengths D y i) x ≠ 0) : i = k ∧ x = z := by
      obtain ⟨vx, dx⟩ := (box_iff vy i).mp ⟨hi,hx⟩
      have e := earlier pos rt hi hx
      have sol := (ok.support _ ht _ _ (valid_box vy hi) _ hx e).mp nz
      have eq := unique _ e sol
      have nn := value_nonneg vx
      have eqz := value_inj vx vz (by omega)
      rw [eqz] at dx
      exact ⟨dx.unique diff, eqz⟩
    rw [query, decide_eq_true_eq]
    change (∑ i ∈ active y, read t (lower y i) (lengths D y i)) ≠ 0
    rw [sum_eq_single_of_mem k hk]
    · rw [ok.exact_sum _ ht _ _ (valid_box vy hk), sum_eq_single_of_mem z hz]
      · apply (ok.support _ ht _ _ (valid_box vy hk) _ hz (earlier pos rt hk hz)).mpr
        simpa [ez] using hit
      · exact fun x hx ne => not_not.mp (fun nz => ne (only k hk x hx nz).2)
    · intro i hi ne
      rw [ok.exact_sum _ ht _ _ (valid_box vy hi)]
      exact sum_eq_zero fun x hx => not_not.mp (fun nz => ne (only i hi x hx nz).1)

/-- Callback accounting for a single traversal. No bound on time follows
without the per-box hypotheses. -/
theorem visit_budget (pos : 0 < D)
    (cost space : (Fin d → ℤ) → (Fin d → ℤ) → ℕ) (T S : ℕ)
    (bounds : ∀ lo B, ValidBox D lo B → cost lo B ≤ T ∧ space lo B ≤ S) :
    visit d D t cost ≤ d*T ∧
    (active (digits d D t)).sup (fun i =>
      space (lower (digits d D t) i) (lengths D (digits d D t) i)) ≤ S := by
  have each (i : Fin d) (hi : i ∈ active (digits d D t)) :=
    bounds _ _ (valid_box (valid_digits pos _ _) hi)
  constructor
  · refine (sum_le_card_nsmul _ _ T (fun i hi => (each i hi).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right T (active_count _)
  · exact Finset.sup_le (fun i hi => (each i hi).2)

end ECDLP.GroupReduction.RadixBox
