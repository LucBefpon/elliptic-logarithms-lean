import Review.formal.GroupDigits
import Review.formal.GroupRadix

/-!
Bounded trial division of a common annihilator. One pass through the
characteristic and the small primes is enough. We do not run a general
factorization algorithm, even in the definition of the residual solver.
-/
namespace ECDLP.GroupReduction

variable {p l n b T : ℕ}

/-- Return the exponent of l and the remaining quotient. The fuel is
the bit-length bound, so a repeated division cannot loop on invalid input. -/
def strip (l : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | b+1, n =>
    if l ∣ n then
      let tail := strip l b (n/l)
      (tail.1+1, tail.2)
    else (0, n)

theorem strip_spec (prime : l.Prime) (pos : 0 < n) (bits : n ≤ 2^b) :
    (strip l b n).1 ≤ b ∧ n = l ^ (strip l b n).1 * (strip l b n).2 ∧
    0 < (strip l b n).2 ∧ ¬l ∣ (strip l b n).2 := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at bits
    have e : n = 1 := by omega
    simp [strip, e, prime.ne_one]
  | succ b ih =>
    rw [strip]
    by_cases dv : l ∣ n
    · rw [ite_eq_left dv]
      have exactDiv := Nat.mul_div_cancel' dv
      have tailPos : 0 < n/l := Nat.div_pos (Nat.le_of_dvd pos dv) prime.pos
      have tailBits : n/l ≤ 2^b := by
        apply Nat.le_of_mul_le_mul_left _ prime.pos
        rw [exactDiv]
        rw [pow_succ'] at bits
        exact bits.trans (Nat.mul_le_mul_right _ prime.two_le)
      obtain ⟨le, prod, positive, residual⟩ := ih tailPos tailBits
      refine ⟨Nat.succ_le_succ le, ?_, positive, residual⟩
      change n = l ^ ((strip l b (n/l)).1 + 1) * (strip l b (n/l)).2
      rw [pow_succ', Nat.mul_assoc, ← prod, exactDiv]
    · simp [dv, pos]

/-- Primes up to T suffice for smooth components. Include p separately
in case it is large. Repeating p is harmless since the second exponent
is zero. -/
def trialPrimes (p T : ℕ) : List ℕ :=
  p :: (List.range (T+1)).filter (fun l => decide l.Prime)

theorem mem_trialPrimes (pp : p.Prime) :
    l ∈ trialPrimes p T ↔ l.Prime ∧ (l = p ∨ l ≤ T) := by
  simp only [trialPrimes, List.mem_cons, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro (rfl | ⟨le, hl⟩)
    · exact ⟨pp, Or.inl rfl⟩
    · exact ⟨hl, Or.inr le⟩
  · rintro ⟨hl, rfl | le⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨le, hl⟩

theorem trialPrimes_length (p T : ℕ) : (trialPrimes p T).length ≤ T+2 := by
  rw [trialPrimes, List.length_cons]
  exact Nat.succ_le_succ ((List.length_filter_le _ _).trans_eq List.length_range)

theorem residual_spec (pp : p.Prime)
    (miss : ∀ l ∈ trialPrimes p T, ¬l ∣ n) : ¬p ∣ n ∧ Rough T n := by
  refine ⟨miss p (List.mem_cons_self), ?_⟩
  intro l hl dvd
  by_contra le
  exact miss l ((mem_trialPrimes pp).mpr ⟨hl, Or.inr (Nat.le_of_not_gt le)⟩) dvd

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {P Q : G}

/-- Each recursive call splits off one complete prime power. The terminal
call uses only the residual annihilator and the two projected points. -/
def peel (b : ℕ) (digit : ℕ → G → G → Option ℕ) (residual : ℕ → G → G → Answer) :
    List ℕ → ℕ → G → G → Answer
  | [], n, P, Q => residual n P Q
  | l :: ls, n, P, Q =>
    let pair := strip l b n
    let r := pair.2
    let c := l ^ pair.1
    merge (primePower l pair.1 (digit l) (r • P) (r • Q))
      (peel b digit residual ls r (c • P) (c • Q))

theorem peel_correct (ls : List ℕ) (prime : ∀ l ∈ ls, l.Prime)
    (pos : 0 < n) (bits : n ≤ 2^b) (hp : n • P = 0) (hq : n • Q = 0)
    (digit : ℕ → G → G → Option ℕ) (digitOk : ∀ l ∈ ls, DigitSpec l (digit l))
    (residual : ℕ → G → G → Answer)
    (residualOk : ∀ r : ℕ, r ∣ n → 0 < r → (∀ l ∈ ls, ¬l ∣ r) →
      ∀ U V, r • U = 0 → r • V = 0 → Correct U V (residual r U V)) :
    Correct P Q (peel b digit residual ls n P Q) := by
  induction ls generalizing n P Q with
  | nil => exact residualOk n (dvd_refl _) pos (by simp) _ _ hp hq
  | cons l ls ih =>
    have pl := prime l List.mem_cons_self
    obtain ⟨_, mul, posR, miss⟩ := strip_spec pl pos bits
    let r := (strip l b n).2
    let e := (strip l b n).1
    have dr : r ∣ n := ⟨l^e, mul.trans (Nat.mul_comm _ _)⟩
    have left : (l^e*r) • P = 0 := by rw [← mul, hp]
    have right : (l^e*r) • Q = 0 := by rw [← mul, hq]
    have co : (l^e).Coprime r := (pl.coprime_iff_not_dvd.mpr miss).pow_left e
    rw [peel]
    refine merge_correct co (pow_pos pl.pos e) posR left
      (primePower_correct pl e (project_left left) (digitOk l List.mem_cons_self) _) ?_
    refine ih (fun q h => prime q (List.mem_cons_of_mem l h)) posR
      ((Nat.le_of_dvd pos dr).trans bits) (project_right left) (project_right right)
      (fun q h => digitOk q (List.mem_cons_of_mem l h)) ?_
    intro s ds ps tail
    apply residualOk s (ds.trans dr) ps
    intro q h
    rcases List.mem_cons.mp h with rfl | ht
    · exact fun hs => miss (hs.trans ds)
    · exact tail _ ht

def selectDigit (p : ℕ) (pDigit : G → G → Option ℕ) (l : ℕ) (U V : G) : Option ℕ :=
  if l = p then pDigit U V else scan U V l

def splitSolve (b p T n : ℕ) (pDigit : G → G → Option ℕ) (residual : ℕ → G → G → Answer)
    (P Q : G) : Answer :=
  peel b (selectDigit p pDigit) residual (trialPrimes p T) n P Q

/-- Only the p-torsion digit routine and a solver on rough components
remain as hypotheses. The size of the original annihilator is bounded
by 2^b. No order or membership promise on either input is used. -/
theorem splitSolve_correct (pp : p.Prime)
    (pos : 0 < n) (bits : n ≤ 2^b) (hp : n • P = 0) (hq : n • Q = 0)
    {pDigit : G → G → Option ℕ} (digitOk : DigitSpec p pDigit)
    {residual : ℕ → G → G → Answer}
    (residualOk : ∀ r : ℕ, 0 < r → r ≤ 2^b → ¬p ∣ r → Rough T r →
      ∀ U V, r • U = 0 → r • V = 0 → Correct U V (residual r U V)) :
    Correct P Q (splitSolve b p T n pDigit residual P Q) := by
  apply peel_correct _ (fun _ h => ((mem_trialPrimes pp).mp h).1) pos bits hp hq
  · intro l h
    by_cases e : l = p
    · subst l
      intro U V
      rw [selectDigit, ite_eq_left rfl]
      exact digitOk U V
    · have small := ((mem_trialPrimes pp).mp h).1.pos
      simpa only [DigitSpec, selectDigit, ite_eq_right e] using (scan_correct (G := G) small)
  · intro r dr pr miss
    obtain ⟨away, rough⟩ := residual_spec pp miss
    exact residualOk r pr ((Nat.le_of_dvd pos dr).trans bits) away rough

end ECDLP.GroupReduction
