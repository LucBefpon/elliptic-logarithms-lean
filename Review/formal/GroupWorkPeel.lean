import Review.formal.GroupWorkPrime

/-!
A uniform cost bound for the characteristic projection and all the small
prime factors. The divisor loop and exhaustive digit scans are tail calls.
Only the recursion on a strictly smaller annihilator retains a CRT frame.
-/
namespace ECDLP.GroupReduction.Work

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {l c b T t s n p : ℕ}
  {P Q : G} {digit : G → G → Option ℕ} {paid : G → G → Run (Option ℕ)}
  {residual : ℕ → G → G → Answer} {rest : ℕ → G → G → Run Answer}

def projectTime (b T : ℕ) := (2*b+4)*stride b T
def projectLive (b : ℕ) := (b+4)*slot b

/-- The word primitives for merging include GCD and the two-input CRT. -/
def project (l c n : ℕ) (paid : G → G → Run (Option ℕ))
    (rest : ℕ → G → G → Run Answer) (P Q : G) : Run Answer :=
  ((stripPaid l c n).next fun pair =>
    (power l pair.1).next fun a =>
    (scale pair.2 P).next fun P₁ =>
    (scale pair.2 Q).next fun Q₁ =>
    (component l pair.1 paid P₁ Q₁).next fun x =>
    (scale a P).next fun P₂ =>
    (scale a Q).next fun Q₂ =>
    (rest pair.2 P₂ Q₂).map (merge x)).frame 20 24

lemma project_bound (prime : l.Prime) (size : l ≤ 2^b) (budget : DigitFits l b T paid digit)
    (pos : 0<n) (small : n ≤ 2^c) (cap : c ≤ b)
    (tail : let r := (strip l c n).2
            let a := l^(strip l c n).1
            Fits (rest r (a • P) (a • Q)) (residual r (a • P) (a • Q)) t s) :
    let pair := strip l c n
    let r := pair.2
    let a := l^pair.1
    Fits (project l c n paid rest P Q)
      (merge (primePower l pair.1 digit (r • P) (r • Q)) (residual r (a • P) (a • Q)))
      (projectTime b T+t) (projectLive b+s) := by
  obtain ⟨k,mul,pr,_⟩ := strip_spec prime pos small
  have fit := small.trans (Nat.pow_le_pow_right (by decide) cap)
  have left := (Nat.le_of_dvd pos (show l^(strip l c n).1 ∣ n from ⟨_,mul⟩)).trans fit
  have right := (Nat.le_of_dvd pos (show (strip l c n).2 ∣ n from
    ⟨_,mul.trans (Nat.mul_comm _ _)⟩)).trans fit
  dsimp only [project] at *
  refine Fits.weaken (Fits.frame (Fits.next (strip_bound l c n)
    (Fits.next (power_bound l _)
    (Fits.next (scale_bound P right)
    (Fits.next (scale_bound Q right)
    (Fits.next (component_bound budget prime size left (k.trans cap) _ _)
    (Fits.next (scale_bound P left)
    (Fits.next (scale_bound Q left) (tail.map _)))))))) 20 24) ?_ ?_
  · unfold projectTime
    have : 64*b+64 ≤ stride b T := by unfold stride; omega
    nlinarith
  · unfold projectLive
    rw [Nat.add_mul, Nat.add_mul]
    have : 16*b+80 ≤ slot b := by rfl
    omega

def peelTime (b T : ℕ) := T*(5*T+8) + 8 + projectTime b T
def peelLive (b : ℕ) := 8 + projectLive b

def peel (T : ℕ) (rest : ℕ → G → G → Run Answer) : ℕ → ℕ → G → G → Run Answer
  | 0, n, P, Q => rest n P Q
  | c+1, n, P, Q =>
    ((divisor n T).next fun result =>
      match result with
      | none => rest n P Q
      | some l => project l (c+1) n (fun U V => scan U V l) (peel T rest c) P Q).frame 5 8

lemma peel_bound (cap : c ≤ b) (pos : 0<n) (small : n ≤ 2^c)
    (hp : n • P = 0) (hq : n • Q = 0)
    (tail : ∀ r, r ∣ n → 0<r → Rough T r → ∀ U V, r • U = 0 → r • V = 0 →
      Fits (rest r U V) (residual r U V) t s) :
    Fits (peel T rest c n P Q) (peelSmall T residual c n P Q)
      (c*peelTime b T+t) (c*peelLive b+s) := by
  induction c generalizing n P Q with
  | zero =>
    rw [peel, peelSmall, zero_mul, zero_mul, zero_add, zero_add]
    apply tail n (dvd_refl _) pos _ P Q hp hq
    rw [pow_zero] at small
    intro l pl dl
    have := Nat.le_of_dvd pos dl
    have := pl.two_le
    omega
  | succ c ih =>
    rw [peel, peelSmall, Nat.succ_mul c (peelTime b T), Nat.succ_mul c (peelLive b)]
    refine Fits.weaken (Fits.frame (Fits.next (divisor_bound n T)
      (u:=projectTime b T+(c*peelTime b T+t)) (v:=projectLive b+(c*peelLive b+s)) ?_) 5 8)
      (by unfold peelTime; omega) ?_
    · have spec := smallDivisor_spec n T
      cases h : smallDivisor n T with
      | none =>
        rw [h] at spec
        exact (tail n (dvd_refl _) pos spec _ _ hp hq).weaken (by omega) (by omega)
      | some l =>
        rw [h] at spec
        obtain ⟨prime,dvd,low⟩ := spec
        have size := ((Nat.le_of_dvd pos dvd).trans small).trans
          (Nat.pow_le_pow_right (by decide) cap)
        obtain ⟨_,mul,pr,_⟩ := strip_spec prime pos small
        have d : (strip l (c+1) n).2 ∣ n := ⟨_, mul.trans (Nat.mul_comm _ _)⟩
        refine project_bound prime size (scanFits size low) pos small cap
          (ih (by omega) pr (strip_decreases prime dvd pos small) ?_ ?_ ?_)
        · exact project_right (by rwa [← mul])
        · exact project_right (by rwa [← mul])
        · intro r dr
          exact tail r (dr.trans d)
    · unfold peelLive
      have : 6 ≤ projectLive b := by
        unfold projectLive slot
        nlinarith
      omega

def stream (b p T n : ℕ) (paid : G → G → Run (Option ℕ))
    (rest : ℕ → G → G → Run Answer) (P Q : G) : Run Answer :=
  let first := if p ≤ T then (fun U V => scan U V p) else paid
  (project p b n first (peel T rest b) P Q).frame 3 4

/-- The final callback is charged once and only required on the residual
subproblem. This includes nonmembers. -/
lemma stream_bound (prime : p.Prime) (size : p ≤ 2^b) (pos : 0<n) (small : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0)
    (digitBudget : T<p → DigitFits p b T paid digit)
    (tail : ∀ r, 0<r → r ≤ 2^b → ¬p ∣ r → Rough T r →
      ∀ U V, r • U = 0 → r • V = 0 → Fits (rest r U V) (residual r U V) t s) :
    Fits (stream b p T n paid rest P Q) (streamSolve b p T n digit residual P Q)
      ((b+1)*peelTime b T+t) ((b+1)*peelLive b+s) := by
  have first : DigitFits p b T (if p ≤ T then fun U V => scan U V p else paid)
      (if p ≤ T then fun U V => GroupReduction.scan U V p else digit) := by
    split
    · exact scanFits size ‹_›
    · exact digitBudget (by omega)
  obtain ⟨_,mul,pr,miss⟩ := strip_spec prime pos small
  have d : (strip p b n).2 ∣ n := ⟨_, mul.trans (Nat.mul_comm _ _)⟩
  simp only [stream, streamSolve]
  refine Fits.weaken (Fits.frame (project_bound prime size first pos small le_rfl
    (peel_bound (c:=b) (b:=b) le_rfl pr ((Nat.le_of_dvd pos d).trans small)
      ?_ ?_ (t:=t) (s:=s) ?_)) 3 4) ?_ ?_
  · exact project_right (by rwa [← mul])
  · exact project_right (by rwa [← mul])
  · intro r dr posR
    exact tail r posR ((Nat.le_of_dvd pos (dr.trans d)).trans small)
      (fun dv => miss (dv.trans dr))
  · rw [Nat.succ_mul b]
    unfold peelTime
    omega
  · rw [Nat.succ_mul b]
    unfold peelLive
    omega

end ECDLP.GroupReduction.Work
