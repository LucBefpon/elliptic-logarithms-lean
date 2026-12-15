import Review.formal.GroupReduction

/-!
Prime-power projections. The digit solver need only handle a base of
exact order ℓ and a target killed by ℓ, including targets outside the
cyclic subgroup. A bounded exhaustive implementation suffices for small ℓ.
-/
namespace ECDLP.GroupReduction

variable {G : Type*} [AddCommGroup G] {P Q : G} {l j : ℕ}

/-- A digit routine may be specialized to the ℓ-torsion of the curve. -/
def DigitSpec (l : ℕ) (digit : G → G → Option ℕ) : Prop :=
  ∀ U V, addOrderOf U = l → l • V = 0 → LogSpec U V (digit U V)

theorem top_order (hl : 0 < l) (hp : addOrderOf P = l ^ (j+1)) :
    addOrderOf ((l ^ j) • P) = l := by
  have h : l ^ j ∣ addOrderOf P := by rw [hp, pow_succ]; exact dvd_mul_right _ _
  rw [addOrderOf_nsmul_of_dvd (pow_ne_zero j hl.ne') h, hp, pow_succ,
    Nat.mul_div_cancel_left _ (pow_pos hl j)]

theorem step_order (hl : 0 < l) (hp : addOrderOf P = l ^ (j+1)) :
    addOrderOf (l • P) = l ^ j := by
  have h : l ∣ addOrderOf P := by rw [hp, pow_succ]; exact dvd_mul_left _ _
  rw [addOrderOf_nsmul_of_dvd hl.ne' h, hp, pow_succ, Nat.mul_div_cancel _ hl]

/-- Once a low digit has been found, every solution induces a solution
of the next problem with base ℓP. -/
theorem quotient_solution (hl : 0 < l) (hp : addOrderOf P = l ^ (j+1))
    {d k : ℕ} (hd : d < l) (hit : d • ((l ^ j) • P) = (l ^ j) • Q)
    (hk : k • P = Q) :
    (k / l) • (l • P) = Q - d • P := by
  have eq : d • ((l ^ j) • P) = k • ((l ^ j) • P) := by
    rw [hit, smul_comm k, hk]
  have hm : d ≡ k [MOD l] := by
    simpa only [top_order hl hp] using nsmul_eq_nsmul_iff_modEq.mp eq
  have dig : d = k % l := (hm.trans (Nat.mod_modEq k l).symm).eq_of_lt_of_lt hd (Nat.mod_lt k hl)
  rw [eq_sub_iff_add_eq, add_comm, ← mul_nsmul, ← add_nsmul, dig, Nat.mod_add_div, hk]

theorem digit_pack_bound {d k : ℕ} (hd : d < l) (hk : k < l ^ j) :
    d + l * k < l ^ (j+1) := by
  calc
    d + l * k < l + l * k := Nat.add_lt_add_right hd _
    _ = l * (k+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ l * l ^ j := Nat.mul_le_mul_left l hk
    _ = l ^ (j+1) := (pow_succ' l j).symm

/-- Repeatedly peel off the low digit. Rejection at any stage is final. -/
def liftDigits (l : ℕ) (digit : G → G → Option ℕ) : ℕ → G → G → Option ℕ
  | 0, _, _ => some 0
  | j+1, P, Q =>
    match digit ((l^j) • P) ((l^j) • Q) with
    | none => none
    | some d => (liftDigits l digit j (l • P) (Q - d • P)).map (fun k => d + l*k)

theorem liftDigits_correct (hl : 0 < l) {digit : G → G → Option ℕ} (ok : DigitSpec l digit)
    (j : ℕ) (hp : addOrderOf P = l ^ j) (hq : (l ^ j) • Q = 0) :
    LogSpec P Q (liftDigits l digit j P Q) := by
  induction j generalizing P Q with
  | zero =>
    simp only [pow_zero, one_smul] at hp hq
    simp [liftDigits, LogSpec, hp, hq]
  | succ j ih =>
    have kill : l • ((l ^ j) • Q) = 0 := by rwa [← mul_nsmul, ← pow_succ]
    have top := top_order hl hp
    have spec := ok ((l ^ j) • P) ((l ^ j) • Q) top kill
    rw [liftDigits]
    cases e : digit ((l ^ j) • P) ((l ^ j) • Q) with
    | none =>
      rw [e] at spec
      change ∀ k : ℕ, k • P ≠ Q
      intro k hk
      exact spec k (by rw [smul_comm k, hk])
    | some d =>
      rw [e] at spec
      obtain ⟨hd, hit⟩ := spec
      rw [top] at hd
      have tailKill : (l ^ j) • (Q - d • P) = 0 := by
        rw [nsmul_sub, smul_comm (l ^ j) d, hit, sub_self]
      have tailOrder := step_order hl hp
      have tail := ih tailOrder tailKill
      change LogSpec P Q ((liftDigits l digit j (l • P) (Q - d • P)).map (fun k => d + l*k))
      cases t : liftDigits l digit j (l • P) (Q - d • P) with
      | none =>
        rw [t] at tail
        change ∀ k : ℕ, k • P ≠ Q
        intro k hk
        exact tail (k / l) (quotient_solution hl hp hd hit hk)
      | some k =>
        rw [t] at tail
        obtain ⟨hk, sol⟩ := tail
        rw [tailOrder] at hk
        change d + l*k < addOrderOf P ∧ (d + l*k) • P = Q
        rw [hp, add_nsmul, mul_nsmul, sol, add_comm (d • P), sub_add_cancel]
        exact ⟨digit_pack_bound hd hk, rfl⟩

variable [DecidableEq G]

/-- The cap e comes from an annihilator, not from the unknown exact order. -/
def orderExponent (l : ℕ) : ℕ → G → ℕ
  | 0, _ => 0
  | e+1, P => if P = 0 then 0 else orderExponent l e (l • P) + 1

theorem orderExponent_le (l e : ℕ) (P : G) : orderExponent l e P ≤ e := by
  induction e generalizing P with
  | zero => exact Nat.le_refl _
  | succ e ih =>
    rw [orderExponent]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

private theorem orderExponent_of_order (hl : 0 < l) {e : ℕ} (hj : j ≤ e)
    (hp : addOrderOf P = l ^ j) : addOrderOf P = l ^ orderExponent l e P := by
  induction e generalizing j P with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj] at hp
    exact hp
  | succ e ih =>
    rw [orderExponent]
    split
    · rename_i h
      simp [h]
    · rename_i h
      cases j with
      | zero =>
        rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hp
        exact False.elim (h hp)
      | succ j =>
        have step := step_order hl hp
        have low := ih (Nat.le_of_succ_le_succ hj) step
        rw [hp, pow_succ, pow_succ, ← low, step]

theorem orderExponent_correct (prime : l.Prime) (e : ℕ) (kill : (l ^ e) • P = 0) :
    addOrderOf P = l ^ orderExponent l e P := by
  obtain ⟨j, hj, hp⟩ := (Nat.dvd_prime_pow prime).mp (addOrderOf_dvd_of_nsmul_eq_zero kill)
  exact orderExponent_of_order prime.pos hj hp

def primePower (l e : ℕ) (digit : G → G → Option ℕ) (P Q : G) : Answer :=
  let j := orderExponent l e P
  ⟨l ^ j, if (l ^ j) • Q = 0 then liftDigits l digit j P Q else none⟩

/-- No membership promise, and no order of the projected base is supplied. -/
theorem primePower_correct (prime : l.Prime) (e : ℕ) (kill : (l ^ e) • P = 0)
    {digit : G → G → Option ℕ} (ok : DigitSpec l digit) (Q : G) :
    Correct P Q (primePower l e digit P Q) := by
  have ord := orderExponent_correct prime e kill
  refine ⟨ord.symm, ?_⟩
  simp only [primePower]
  split
  · rename_i hq
    exact liftDigits_correct prime.pos ok _ ord hq
  · rename_i hq
    change ∀ k : ℕ, k • P ≠ Q
    intro k hk
    apply hq
    rw [← ord, ← hk, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]

/-- Scan a bounded interval in descending order. -/
def scan (P Q : G) : ℕ → Option ℕ
  | 0 => none
  | n+1 => if n • P = Q then some n else scan P Q n

private theorem scan_spec (n : ℕ) (P Q : G) :
    match scan P Q n with
    | none => ∀ k < n, k • P ≠ Q
    | some k => k < n ∧ k • P = Q := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    by_cases eq : n • P = Q
    · rw [ite_eq_left eq]
      exact ⟨Nat.lt_succ_self _, eq⟩
    · rw [ite_eq_right eq]
      cases h : scan P Q n with
      | none =>
        rw [h] at ih
        intro k hk
        by_cases same : k = n
        · exact same ▸ eq
        · exact ih k (by omega)
      | some k =>
        rw [h] at ih
        exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

theorem scan_correct (hl : 0 < l) : DigitSpec l (fun U V : G => scan U V l) := by
  intro U V hu _
  change LogSpec U V (scan U V l)
  have spec := scan_spec l U V
  cases h : scan U V l with
  | none =>
    rw [h] at spec
    rw [LogSpec]
    intro k eq
    exact spec (k % l) (Nat.mod_lt k hl) (by rw [← hu, mod_addOrderOf_nsmul, eq])
  | some k =>
    rw [h] at spec
    rw [LogSpec, hu]
    exact spec

theorem smallPrimePower_correct (prime : l.Prime) (e : ℕ) (kill : (l ^ e) • P = 0)
    (Q : G) :
    Correct P Q (primePower l e (fun U V => scan U V l) P Q) :=
  primePower_correct prime e kill (scan_correct prime.pos) Q

end ECDLP.GroupReduction
