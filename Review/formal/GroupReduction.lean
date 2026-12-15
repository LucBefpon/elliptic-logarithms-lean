import Mathlib.GroupTheory.OrderOfElement

/-!
Coprime projections for a point logarithm. The ambient abelian group may
be infinite. A positive common annihilator for the two input points is
enough. The output includes the base order even when membership fails.

Only the specifications refer to the abstract order. The algorithm uses
group operations and the ordinary two-modulus CRT on the orders returned
by its component solvers.
-/

namespace ECDLP.GroupReduction

variable {G : Type*} [AddCommGroup G] {P Q : G} {m n : ℕ}

structure Answer where
  order : ℕ
  log? : Option ℕ
  deriving Repr, DecidableEq

/-- A negative answer excludes every nonnegative scalar. A positive answer
is in the canonical interval for the base point. -/
def LogSpec (P Q : G) : Option ℕ → Prop
  | none => ∀ k : ℕ, k • P ≠ Q
  | some k => k < addOrderOf P ∧ k • P = Q

def Correct (P Q : G) (out : Answer) : Prop :=
  out.order = addOrderOf P ∧ LogSpec P Q out.log?

theorem order_pos_of_killed (hn : 0 < n) (hp : n • P = 0) :
    0 < addOrderOf P :=
  Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero hp) hn

theorem digit_unique {x y : ℕ} (hx : x < addOrderOf P) (hy : y < addOrderOf P)
    (h : x • P = y • P) : x = y :=
  (nsmul_eq_nsmul_iff_modEq.mp h).eq_of_lt_of_lt hx hy

theorem LogSpec.least {x : ℕ} (ok : LogSpec P Q (some x)) {k : ℕ}
    (hk : k • P = Q) : x ≤ k := by
  obtain ⟨hx, h⟩ := ok
  by_contra bad
  have lt := Nat.lt_of_not_ge bad
  exact (Nat.ne_of_lt lt) (digit_unique (lt.trans hx) hx (hk.trans h.symm))

theorem LogSpec.none_iff {out : Option ℕ} (ok : LogSpec P Q out)
    (hp : 0 < addOrderOf P) :
    out = none ↔ Q ∉ AddSubgroup.zmultiples P := by
  rw [← (addOrderOf_pos_iff.mp hp).mem_multiples_iff_mem_zmultiples,
    AddSubmonoid.mem_multiples_iff]
  cases out with
  | none =>
    constructor
    · rintro _ ⟨k, hk⟩
      exact ok k hk
    · intro
      rfl
  | some k =>
    obtain ⟨_, hk⟩ := ok
    exact iff_of_false (by simp) (fun h => h ⟨k, hk⟩)

theorem LogSpec.some_iff {out : Option ℕ} (ok : LogSpec P Q out) (k : ℕ) :
    out = some k ↔ k < addOrderOf P ∧ k • P = Q := by
  constructor
  · rintro rfl
    exact ok
  · rintro ⟨hk, eq⟩
    cases out with
    | none => exact False.elim (ok k eq)
    | some x =>
      obtain ⟨hx, he⟩ := ok
      exact congrArg some (digit_unique hx hk (he.trans eq.symm))

/-- Simultaneous projection is injective even without a cyclicity hypothesis. -/
theorem eq_of_coprime_projections (co : m.Coprime n)
    (left : n • P = n • Q) (right : m • P = m • Q) : P = Q := by
  have h : addOrderOf (P - Q) ∣ m.gcd n := by
    apply Nat.dvd_gcd
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_sub, right, sub_self]
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_sub, left, sub_self]
  rw [co.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h
  exact sub_eq_zero.mp h

theorem project_left (hp : (m * n) • P = 0) : m • (n • P) = 0 := by
  rwa [← mul_smul]

theorem project_right (hp : (m * n) • P = 0) : n • (m • P) = 0 := by
  rwa [← mul_nsmul]

theorem projected_log_iff (co : m.Coprime n) (k : ℕ) :
    k • P = Q ↔ k • (n • P) = n • Q ∧ k • (m • P) = m • Q := by
  rw [smul_comm k n, smul_comm k m]
  exact ⟨fun e => by rw [e]; simp, fun h => eq_of_coprime_projections co h.1 h.2⟩

theorem projected_orders_coprime (co : m.Coprime n) (hp : (m * n) • P = 0) :
    (addOrderOf (n • P)).Coprime (addOrderOf (m • P)) :=
  (co.of_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero (project_left hp))).of_dvd_right
    (addOrderOf_dvd_of_nsmul_eq_zero (project_right hp))

theorem order_eq_projected_product (co : m.Coprime n) (hp : (m * n) • P = 0) :
    addOrderOf P = addOrderOf (n • P) * addOrderOf (m • P) := by
  have iff (k : ℕ) :
      addOrderOf P ∣ k ↔ addOrderOf (n • P) ∣ k ∧ addOrderOf (m • P) ∣ k := by
    simp only [addOrderOf_dvd_iff_nsmul_eq_zero, projected_log_iff (P := P) (Q := 0) co k,
      smul_zero]
  apply Nat.dvd_antisymm
  · exact (iff _).mpr ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
  · have parts := (iff _).mp (dvd_refl _)
    exact (projected_orders_coprime co hp).mul_dvd_of_dvd_of_dvd parts.1 parts.2

/-- Fail if a component fails. The last branch is unreachable when the
input orders divide the corresponding coprime factors. -/
def merge (a b : Answer) : Answer :=
  ⟨a.order * b.order, match a.log?, b.log? with
    | some x, some y =>
      if co : a.order.Coprime b.order then some (Nat.chineseRemainder co x y).val else none
    | _, _ => none⟩

theorem merge_correct (co : m.Coprime n) (hm : 0 < m) (hn : 0 < n)
    (hp : (m * n) • P = 0) {a b : Answer}
    (ha : Correct (n • P) (n • Q) a) (hb : Correct (m • P) (m • Q) b) :
    Correct P Q (merge a b) := by
  rcases a with ⟨ma, xa⟩
  rcases b with ⟨mb, xb⟩
  change ma = addOrderOf (n • P) ∧ LogSpec (n • P) (n • Q) xa at ha
  change mb = addOrderOf (m • P) ∧ LogSpec (m • P) (m • Q) xb at hb
  obtain ⟨rfl, ha⟩ := ha
  obtain ⟨rfl, hb⟩ := hb
  refine ⟨(order_eq_projected_product co hp).symm, ?_⟩
  cases xa with
  | none =>
    change ∀ k : ℕ, k • P ≠ Q
    exact fun k e => ha k (((projected_log_iff co k).mp e).1)
  | some x =>
    cases xb with
    | none =>
      change ∀ k : ℕ, k • P ≠ Q
      exact fun k e => hb k (((projected_log_iff co k).mp e).2)
    | some y =>
      have cop := projected_orders_coprime co hp
      simp only [merge, dite_eq_left cop, LogSpec]
      constructor
      · rw [order_eq_projected_product co hp]
        exact Nat.chineseRemainder_lt_mul cop x y
          (order_pos_of_killed hm (project_left hp)).ne'
          (order_pos_of_killed hn (project_right hp)).ne'
      · have e := (Nat.chineseRemainder cop x y).property
        exact (projected_log_iff co _).mpr
          ⟨(nsmul_eq_nsmul_iff_modEq.mpr e.1).trans ha.2,
           (nsmul_eq_nsmul_iff_modEq.mpr e.2).trans hb.2⟩

/-- Project to the first factor and to the remaining product. The tail
need not have been factored into primes. -/
def combine (solve : ℕ → G → G → Answer) : List ℕ → G → G → Answer
  | [], _, _ => ⟨1, some 0⟩
  | m :: cs, P, Q =>
    merge (solve m (cs.prod • P) (cs.prod • Q))
      (combine solve cs (m • P) (m • Q))

private theorem coprime_prod {cs : List ℕ} (h : ∀ c ∈ cs, m.Coprime c) :
    m.Coprime cs.prod := by
  induction cs with
  | nil => exact Nat.coprime_one_right _
  | cons c cs ih =>
    rw [List.prod_cons]
    exact (h c List.mem_cons_self).mul_right (ih fun t ht => h t (List.mem_cons_of_mem c ht))

/-- Correctness for a list of pairwise coprime factors of any known common
annihilator. The local solvers require only the projected annihilator. -/
theorem combine_correct (solve : ℕ → G → G → Answer) (cs : List ℕ)
    (co : cs.Pairwise Nat.Coprime) (pos : 0 < cs.prod)
    (hp : cs.prod • P = 0) (hq : cs.prod • Q = 0)
    (localOk : ∀ c ∈ cs, ∀ U V, c • U = 0 → c • V = 0 → Correct U V (solve c U V)) :
    Correct P Q (combine solve cs P Q) := by
  induction cs generalizing P Q with
  | nil =>
    simp only [List.prod_nil, one_smul] at hp hq
    simp [combine, Correct, LogSpec, hp, hq]
  | cons m cs ih =>
    rw [List.prod_cons] at pos hp hq
    have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m cs.prod) pos
    have hn := Nat.pos_of_dvd_of_pos (dvd_mul_left cs.prod m) pos
    obtain ⟨left, tail⟩ := List.pairwise_cons.mp co
    rw [combine]
    refine merge_correct (coprime_prod left) hm hn hp
      (localOk m List.mem_cons_self _ _ (project_left hp) (project_left hq)) ?_
    exact ih tail hn (project_right hp) (project_right hq)
      (fun c hc => localOk c (List.mem_cons_of_mem m hc))

end ECDLP.GroupReduction
