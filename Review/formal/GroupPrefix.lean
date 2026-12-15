import Review.formal.GroupReduction
import Review.formal.Prefix

/-!
Capped prefix search in a group. The doubling argument and the order
query have multiplicative precedents in Sulmone and Jarvis, Hexagon
2612.00587v1, §2. Here marker values may vary with both the scalar and
the prefix. The query interface imposes no rule on multiple hits.
-/

namespace ECDLP.GroupReduction
open ECDLP.Prefix

variable {G : Type*} [AddCommGroup G] {P Q : G}
variable {cap bits k : ℕ} {query : ℕ → Bool}

/-- The backend may answer arbitrarily on an interval with multiple hits. -/
def Reports (cap : ℕ) (P Q : G) (query : ℕ → Bool) : Prop :=
  (∀ t ≤ cap, (∀ r < t, r • P ≠ Q) → query t = false) ∧
  (∀ t ≤ cap, ∀ k < t, k • P = Q → (∀ r < t, r • P = Q → r = k) → query t = true)

theorem reports_of_support {F : Type} [AddMonoid F] [DecidableEq F]
    {f : ℕ → ℕ → F} (support : ∀ t ≤ cap, ∀ r < t, f t r ≠ 0 ↔ r • P = Q)
    (agrees : ∀ t ≤ cap, query t = Prefix.measure f t) :
    Reports cap P Q query := by
  constructor
  · intro t ht miss
    have off (r : ℕ) (hr : r < t) (_ : r ≠ t) : f t r = 0 := by
      by_contra nz
      exact miss r hr ((support _ ht _ hr).mp nz)
    rw [agrees _ ht, Prefix.measure, only_one _ t t off, ite_eq_right (Nat.lt_irrefl _)]
    simp
  · intro t ht x hx hit uniq
    have off (r : ℕ) (hr : r < t) (ne : r ≠ x) : f t r = 0 := by
      by_contra nz
      exact ne (uniq r hr ((support _ ht _ hr).mp nz))
    rw [agrees _ ht, Prefix.measure, only_one _ x t off, ite_eq_left hx, decide_eq_true_eq]
    exact (support _ ht _ hx).mpr hit

/-- The order query is supported on positive multiples of the base order.
Thus index zero in this *search* represents scalar one in the rank-one net. -/
theorem reports_order_of_support {F : Type} [AddMonoid F] [DecidableEq F]
    {f : ℕ → ℕ → F} (support : ∀ t ≤ cap, ∀ r < t, f t r ≠ 0 ↔ (r+1) • P = 0)
    (agrees : ∀ t ≤ cap, query t = Prefix.measure f t) :
    Reports cap P (-P) query := by
  refine reports_of_support ?_ agrees
  intro t ht r hr
  rw [support _ ht _ hr, succ_nsmul, add_eq_zero_iff_eq_neg]

theorem solution_progression (hk : k < addOrderOf P) (hit : k • P = Q) (r : ℕ) :
    r • P = Q ↔ ∃ j, r = k + j * addOrderOf P := by
  rw [← hit, nsmul_eq_nsmul_iff_modEq]
  constructor
  · intro h
    refine ⟨r / addOrderOf P, ?_⟩
    change r % addOrderOf P = k % addOrderOf P at h
    rw [Nat.mod_eq_of_lt hk] at h
    rw [Nat.mul_comm, ← h, Nat.mod_add_div]
  · rintro ⟨j, h⟩
    rw [h]
    exact Nat.add_mul_mod_self_right _ _ _

/-- Clamp the queries to the known annihilator. In particular, a backend
need not be correct even one step beyond its stated interval. -/
def cappedSearch (bits cap : ℕ) (query : ℕ → Bool) : Option ℕ :=
  (search bits).run (fun t => query (min t cap))

theorem cappedSearch_found (reports : Reports cap P Q query) (room : cap ≤ 2 ^ bits)
    (fits : addOrderOf P ≤ cap) (hk : k < addOrderOf P) (hit : k • P = Q) :
    cappedSearch bits cap query = some k := by
  apply found _ (hk.trans_le (fits.trans room))
  intro t ht
  have early (r : ℕ) (hr : r < min t cap) : r • P = Q ↔ r = k :=
    (solution_progression hk hit r).trans (progression hk (by omega))
  have capBound := min_le_right t cap
  by_cases inside : k < t
  · refine iff_of_true ?_ inside
    exact reports.2 _ capBound k (lt_min inside (hk.trans_le fits)) hit
      (fun r hr => (early r hr).mp)
  · refine iff_of_false ?_ inside
    have miss := reports.1 _ capBound (fun r hr he => by
      have eq := (early r hr).mp he
      omega)
    simp [miss]

theorem cappedSearch_correct (reports : Reports cap P Q query) (room : cap ≤ 2 ^ bits)
    (pos : 0 < addOrderOf P) (fits : addOrderOf P ≤ cap) :
    LogSpec P Q (cappedSearch bits cap query) := by
  by_cases existsHit : ∃ k : ℕ, k • P = Q
  · obtain ⟨x, hx⟩ := existsHit
    have lt := Nat.mod_lt x pos
    have hit := (mod_addOrderOf_nsmul P x).trans hx
    rw [cappedSearch_found reports room fits lt hit]
    exact ⟨lt, hit⟩
  · have miss (r : ℕ) (h : r • P = Q) := existsHit ⟨r, h⟩
    have e : cappedSearch bits cap query = none := by
      exact absent (fun t _ => reports.1 _ (min_le_right t cap) (fun r _ => miss r))
    rw [e]
    exact miss

def readOrder (bits cap : ℕ) (query : ℕ → Bool) : ℕ :=
  (cappedSearch bits cap query).getD 0 + 1

theorem readOrder_correct (reports : Reports cap P (-P) query) (room : cap ≤ 2 ^ bits)
    (pos : 0 < addOrderOf P) (fits : addOrderOf P ≤ cap) :
    readOrder bits cap query = addOrderOf P := by
  have hit : (addOrderOf P - 1) • P = -P := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel pos, addOrderOf_nsmul_eq_zero]
  rw [readOrder, cappedSearch_found reports room fits (by omega) hit]
  exact Nat.sub_add_cancel pos

def markedAnswer (bits cap : ℕ) (orderQuery logQuery : ℕ → Bool) : Answer :=
  ⟨readOrder bits cap orderQuery, cappedSearch bits cap logQuery⟩

/-- Two independent prefix searches suffice. Each program has query
budget 2 * bits + 1 by ECDLP.Prefix.query_bound. -/
theorem markedAnswer_correct (pos : 0 < cap) (hp : cap • P = 0) (room : cap ≤ 2 ^ bits)
    {orderQuery logQuery : ℕ → Bool} (ho : Reports cap P (-P) orderQuery)
    (hl : Reports cap P Q logQuery) :
    Correct P Q (markedAnswer bits cap orderQuery logQuery) := by
  have finiteOrder := order_pos_of_killed pos hp
  have fits := Nat.le_of_dvd pos (addOrderOf_dvd_of_nsmul_eq_zero hp)
  exact ⟨readOrder_correct ho room finiteOrder fits,
    cappedSearch_correct hl room finiteOrder fits⟩

end ECDLP.GroupReduction
