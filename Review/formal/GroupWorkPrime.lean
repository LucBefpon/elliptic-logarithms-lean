import Review.formal.GroupWorkDigits

/-! Costs for recovering a prime-power component, allowing a different
algorithm at the characteristic. Estimates hold regardless of membership. -/
namespace ECDLP.GroupReduction.Work

variable {G : Type*} [AddCommGroup G] {p b l T j e : ℕ}

def digitTime (b T : ℕ) := T*(8*b+14)+40*b+183
def stride (b T : ℕ) := digitTime b T + 64*b+64
def slot (b : ℕ) := 16*b+80

structure DigitFits (l b T : ℕ) (paid : G → G → Run (Option ℕ))
    (digit : G → G → Option ℕ) : Prop where
  fits : ∀ P Q, Fits (paid P Q) (digit P Q) (digitTime b T) (8*b+50)
  small : ∀ P Q k, digit P Q = some k → k < l

lemma scanFits [DecidableEq G] (size : l ≤ 2^b) (low : l ≤ T) :
    DigitFits l b T (fun P Q : G => scan P Q l) (fun P Q => GroupReduction.scan P Q l) := by
  constructor
  · intro P Q
    exact (scan_bound P Q size).weaken
      (by unfold digitTime; have := Nat.mul_le_mul_right (8*b+14) low; omega) (by omega)
  · intro P Q k
    clear low size
    induction l with
    | zero => simp [GroupReduction.scan]
    | succ l ih =>
      rw [GroupReduction.scan]
      split
      · simp only [Option.some.injEq]; omega
      · exact fun h => Nat.lt_succ_of_lt (ih h)

lemma longFits {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (decode : K → ℕ) (size : p ≤ 2^b) :
    DigitFits p b T (longDigit W decode p) (Miller.longDigit W decode p) := by
  constructor
  · intro P Q
    exact (longDigit_bound W decode P Q size).weaken (by unfold digitTime; omega) le_rfl
  · intro P Q k
    simp only [Miller.longDigit, Miller.digit]
    split
    · rename_i h
      intro eq
      exact Option.some.inj eq ▸ h.1
    · simp

def power (l : ℕ) : ℕ → Run ℕ
  | 0 => .atom 1 1 1
  | j+1 => ((power l j).map (· * l)).frame 3 2

lemma power_bound (l j : ℕ) :
    Fits (power l j) (l^j) (3*j+1) (2*j+1) := by
  induction j with
  | zero => exact Fits.atom ..
  | succ j ih =>
    rw [power, pow_succ]
    exact ((ih.map _).frame 3 2).weaken (by omega) (by omega)

variable {paid : G → G → Run (Option ℕ)} {digit : G → G → Option ℕ}

lemma lift_small (budget : DigitFits l b T paid digit) (j : ℕ) (P Q : G) (k : ℕ)
    (hit : liftDigits l digit j P Q = some k) : k < l^j := by
  induction j generalizing P Q k with
  | zero => simp [liftDigits] at hit; simp [← hit]
  | succ j ih =>
    rw [liftDigits] at hit
    cases h : digit ((l^j) • P) ((l^j) • Q) with
    | none => simp [h] at hit
    | some d =>
      simp only [h, Option.map_eq_some_iff] at hit
      obtain ⟨a,e,rfl⟩ := hit
      exact digit_pack_bound (budget.small _ _ _ h) (ih _ _ _ e)

/-- The returned low digit is stored on the stack until the upper digits
are packed. All four point multiplications are binary. -/
def lift (l : ℕ) (paid : G → G → Run (Option ℕ)) : ℕ → G → G → Run (Option ℕ)
  | 0, _, _ => .atom (some 0) 1 1
  | j+1, P, Q =>
    ((power l j).next fun a =>
      (scale a P).next fun U =>
      (scale a Q).next fun V =>
      (paid U V).next fun answer =>
      match answer with
      | none => .atom none 1 1
      | some d =>
        (scale l P).next fun U' =>
        (scale d P).next fun D =>
        (lift l paid j U' (Q - D)).map (Option.map (fun k => d + l*k))).frame 12 16

lemma lift_bound (budget : DigitFits l b T paid digit) (prime : l.Prime)
    (size : l ≤ 2^b) (small : l^j ≤ 2^b) (cap : j ≤ b) (P Q : G) :
    Fits (lift l paid j P Q) (liftDigits l digit j P Q)
      (j * stride b T + 1) (j * slot b + 1) := by
  induction j generalizing P Q with
  | zero =>
    simp only [lift, liftDigits, zero_mul]
    exact Fits.atom ..
  | succ j ih =>
    have sub := (Nat.pow_le_pow_right prime.pos (Nat.le_succ j)).trans small
    rw [lift, liftDigits, Nat.succ_mul, Nat.succ_mul]
    refine Fits.weaken (Fits.frame (Fits.next (power_bound l j)
      (Fits.next (scale_bound P sub) (Fits.next (scale_bound Q sub)
      (Fits.next (budget.fits _ _) (u:=2*(8*b+9)+(j*stride b T+1))
        (v:=max (4*b+5) (j*slot b+1)) ?_)))) 12 16)
      (by unfold stride; omega) (by unfold slot; omega)
    cases h : digit ((l^j) • P) ((l^j) • Q) with
    | none => exact (Fits.atom ..).weaken (by omega) (by omega)
    | some d =>
      have ds := (budget.small _ _ _ h).le.trans size
      refine Fits.weaken (Fits.next (scale_bound P size) (Fits.next (scale_bound P ds)
        ((ih sub (by omega) _ _).map _))) (by omega) (by omega)

variable [DecidableEq G]

def exponent (l : ℕ) : ℕ → G → Run ℕ
  | 0, _ => .atom 0 1 1
  | e+1, P =>
    if P=0 then .atom 0 2 2
    else ((scale l P).next fun U => (exponent l e U).map (· + 1)).frame 4 5

lemma exponent_bound (size : l ≤ 2^b) (e : ℕ) (P : G) :
    Fits (exponent l e P) (orderExponent l e P)
      (e*(8*b+13)+1) (e*slot b+1) := by
  induction e generalizing P with
  | zero =>
    simp only [exponent, orderExponent, zero_mul]
    exact Fits.atom ..
  | succ e ih =>
    rw [exponent, orderExponent, Nat.succ_mul e (8*b+13), Nat.succ_mul e (slot b)]
    split
    · exact (Fits.atom ..).weaken (by omega) (by unfold slot; omega)
    · exact ((Fits.next (scale_bound P size) ((ih _).map _)).frame 4 5).weaken
        (by omega) (by unfold slot; omega)

def component (l e : ℕ) (paid : G → G → Run (Option ℕ)) (P Q : G) : Run Answer :=
  ((exponent l e P).next fun j =>
    (power l j).next fun a =>
    (scale a Q).next fun A =>
    if A=0 then (lift l paid j P Q).map (fun x => ⟨a,x⟩)
    else .atom ⟨a,none⟩ 1 2).frame 6 8

lemma component_bound (budget : DigitFits l b T paid digit) (prime : l.Prime)
    (size : l ≤ 2^b) (small : l^e ≤ 2^b) (cap : e ≤ b) (P Q : G) :
    Fits (component l e paid P Q) (primePower l e digit P Q)
      ((2*b+2)*stride b T) ((b+2)*slot b) := by
  have hj := orderExponent_le l e P
  have hb := hj.trans cap
  have sub := (Nat.pow_le_pow_right prime.pos hj).trans small
  simp only [component, primePower]
  refine Fits.weaken (Fits.frame (Fits.next (exponent_bound size e P)
    (Fits.next (power_bound l _) (Fits.next (scale_bound Q sub)
      (u:=b*stride b T+1) (v:=b*slot b+2) ?_))) 6 8) ?_ ?_
  · split
    · refine Fits.weaken ((lift_bound budget prime size sub hb P Q).map _) 
        (by have := Nat.mul_le_mul_right (stride b T) hb; omega)
        (by have := Nat.mul_le_mul_right (slot b) hb; omega)
    · exact (Fits.atom ..).weaken (by omega) (by omega)
  · have le : 8*b+13 ≤ stride b T := by unfold stride; omega
    have lt : e*(8*b+13) ≤ b*stride b T := Nat.mul_le_mul cap le
    nlinarith
  · have := Nat.mul_le_mul_right (slot b) cap
    have : 16*b+80 ≤ slot b := by rfl
    rw [Nat.add_mul]
    omega

end ECDLP.GroupReduction.Work
