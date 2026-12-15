import Review.formal.GroupSplit

/-!
A variant for a large trial-division cutoff. Scan counters in descending
order without constructing a list of candidates. There are at most b
recursive group projections after removing the characteristic component.
-/
namespace ECDLP.GroupReduction

variable {n p b T : ℕ}

/-- This tail scan uses one trial counter. -/
def smallDivisor (n : ℕ) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if (t+1).Prime ∧ t+1 ∣ n then some (t+1) else smallDivisor n t

theorem smallDivisor_spec (n T : ℕ) :
    match smallDivisor n T with
    | none => Rough T n
    | some l => l.Prime ∧ l ∣ n ∧ l ≤ T := by
  induction T with
  | zero => exact fun _ hl _ => hl.pos
  | succ t ih =>
    rw [smallDivisor]
    by_cases yes : (t+1).Prime ∧ t+1 ∣ n
    · rw [ite_eq_left yes]
      exact ⟨yes.1,yes.2,Nat.le_refl _⟩
    rw [ite_eq_right yes]
    cases e : smallDivisor n t with
    | some l =>
      rw [e] at ih
      exact ⟨ih.1, ih.2.1, Nat.le_succ_of_le ih.2.2⟩
    | none =>
      rw [e] at ih
      intro l hl dl
      have gt := ih l hl dl
      have ne : l ≠ t+1 := fun h => yes (h ▸ And.intro hl dl)
      omega

theorem strip_decreases {l : ℕ} (prime : l.Prime) (dv : l ∣ n)
    (pos : 0 < n) (size : n ≤ 2^(b+1)) :
    (strip l (b+1) n).2 ≤ 2^b := by
  obtain ⟨_, prod, _, miss⟩ := strip_spec prime pos size
  have ne : (strip l (b+1) n).1 ≠ 0 := by
    intro zero
    rw [zero, pow_zero, one_mul] at prod
    exact miss (prod ▸ dv)
  have two : 2 ≤ l^(strip l (b+1) n).1 := by
    have h := Nat.pow_le_pow_right prime.pos (Nat.pos_of_ne_zero ne)
    rw [pow_one] at h
    exact prime.two_le.trans h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [pow_succ'] at size
  exact (Nat.mul_le_mul_right _ two).trans (prod.symm.le.trans size)

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {P Q : G}

/-- A nontrivial division consumes at least one bit of the remaining
annihilator. A failed scan finishes immediately. -/
def peelSmall (T : ℕ) (residual : ℕ → G → G → Answer) : ℕ → ℕ → G → G → Answer
  | 0, n, P, Q => residual n P Q
  | b+1, n, P, Q =>
    match smallDivisor n T with
    | none => residual n P Q
    | some l =>
      let pair := strip l (b+1) n
      let r := pair.2
      let c := l ^ pair.1
      merge (primePower l pair.1 (fun U V => scan U V l) (r • P) (r • Q))
        (peelSmall T residual b r (c • P) (c • Q))

theorem peelSmall_correct (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0)
    {residual : ℕ → G → G → Answer}
    (ok : ∀ r : ℕ, r ∣ n → 0 < r → Rough T r →
      ∀ U V, r • U = 0 → r • V = 0 → Correct U V (residual r U V)) :
    Correct P Q (peelSmall T residual b n P Q) := by
  induction b generalizing n P Q with
  | zero =>
    rw [pow_zero] at size
    have eq : n = 1 := by omega
    refine ok n (dvd_refl _) pos ?_ _ _ hp hq
    intro l pl dvd
    rw [eq, Nat.dvd_one] at dvd
    exact False.elim (pl.ne_one dvd)
  | succ b ih =>
    have cert := smallDivisor_spec n T
    rw [peelSmall]
    cases e : smallDivisor n T with
    | none =>
      rw [e] at cert
      exact ok n (dvd_refl _) pos cert _ _ hp hq
    | some l =>
      rw [e] at cert
      obtain ⟨pl, dv, _⟩ := cert
      obtain ⟨_, mul, posR, miss⟩ := strip_spec pl pos size
      let r := (strip l (b+1) n).2
      let k := (strip l (b+1) n).1
      have dr : r ∣ n := ⟨l^k, mul.trans (Nat.mul_comm _ _)⟩
      have left : (l^k*r) • P = 0 := by rw [← mul, hp]
      have right : (l^k*r) • Q = 0 := by rw [← mul, hq]
      have co : (l^k).Coprime r := (pl.coprime_iff_not_dvd.mpr miss).pow_left k
      exact merge_correct co (pow_pos pl.pos k) posR left
        (smallPrimePower_correct pl k (project_left left) _)
        (ih posR (strip_decreases pl dv pos size) (project_right left)
          (project_right right) (fun s ds => ok s (ds.trans dr)))

def streamSolve (b p T n : ℕ) (pDigit : G → G → Option ℕ)
    (residual : ℕ → G → G → Answer) (P Q : G) : Answer :=
  let pair := strip p b n
  let r := pair.2
  let c := p ^ pair.1
  let first := if p ≤ T then (fun U V => scan U V p) else pDigit
  merge (primePower p pair.1 first (r • P) (r • Q))
    (peelSmall T residual b r (c • P) (c • Q))

theorem streamSolve_correct (pp : p.Prime) (pos : 0 < n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) {pDigit : G → G → Option ℕ}
    (digit : T < p → DigitSpec p pDigit) {residual : ℕ → G → G → Answer}
    (ok : ∀ r : ℕ, 0 < r → r ≤ 2^b → ¬p ∣ r → Rough T r →
      ∀ U V, r • U = 0 → r • V = 0 → Correct U V (residual r U V)) :
    Correct P Q (streamSolve b p T n pDigit residual P Q) := by
  obtain ⟨_, mul, posR, miss⟩ := strip_spec pp pos size
  let r := (strip p b n).2
  let e := (strip p b n).1
  have dr : r ∣ n := ⟨p^e, mul.trans (Nat.mul_comm _ _)⟩
  have left : (p^e*r) • P = 0 := by rw [← mul, hp]
  have right : (p^e*r) • Q = 0 := by rw [← mul, hq]
  have co : (p^e).Coprime r := (pp.coprime_iff_not_dvd.mpr miss).pow_left e
  rw [streamSolve]
  refine merge_correct co (pow_pos pp.pos e) posR left
    (primePower_correct pp e (project_left left) ?_ _) ?_
  · split
    · exact scan_correct pp.pos
    · rename_i gt
      exact digit (Nat.lt_of_not_ge gt)
  · refine peelSmall_correct posR ((Nat.le_of_dvd pos dr).trans size)
      (project_right left) (project_right right) ?_
    intro s ds ps
    exact ok s ps ((Nat.le_of_dvd pos (ds.trans dr)).trans size) (fun h => miss (h.trans ds))

end ECDLP.GroupReduction
