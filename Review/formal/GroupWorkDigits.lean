import Review.formal.GroupWork
import Review.formal.GroupLongDigit
import Review.formal.GroupStreaming

/-!
Costs for the trial scans and the characteristic digit. Integer, field,
slope and point operations are separate primitives of this model. The
decoder is a single input operation, realized by a coefficient read for
the polynomial-basis field.
-/
namespace ECDLP.GroupReduction.Work
open ECDLP.Parameters
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {m n p b l T : ℕ}

def scan (P Q : G) : ℕ → Run (Option ℕ)
  | 0 => .atom none 1 1
  | n+1 => ((scale n P).next fun A =>
    if A=Q then .atom (some n) 1 1 else scan P Q n).tail 4 6

lemma scan_bound (P Q : G) (size : n ≤ 2^b) :
    Fits (scan P Q n) (GroupReduction.scan P Q n) (n*(8*b+14)+1) (4*b+6) := by
  induction n with
  | zero =>
    rw [scan, GroupReduction.scan, zero_mul]
    exact (Fits.atom ..).weaken le_rfl (by omega)
  | succ n ih =>
    rw [scan, GroupReduction.scan, Nat.succ_mul]
    have h := scale_bound P (show n ≤ 2^b by omega)
    refine Fits.weaken (Fits.tail (Fits.next h (u:=n*(8*b+14)+1) (v:=4*b+6) ?_) 4 6)
      (by omega) (by omega)
    split
    · exact (Fits.atom ..).weaken (by omega) (by omega)
    · exact ih (by omega)

def divisor (n : ℕ) : ℕ → Run (Option ℕ)
  | 0 => .atom none 1 1
  | k+1 => ((primeTest (k+1)).next fun prime =>
    if prime ∧ k+1 ∣ n then .atom (some (k+1)) 1 1 else divisor n k).tail 4 6

lemma divisor_bound (n T : ℕ) : Fits (divisor n T) (smallDivisor n T)
    (T*(5*T+8)+1) 6 := by
  induction T with
  | zero => exact (Fits.atom ..).weaken (by decide) (by decide)
  | succ k ih =>
    rw [divisor, smallDivisor]
    refine Fits.weaken (Fits.tail (Fits.next (prime_bound _) (u:=k*(5*k+8)+1)
      (v:=6) ?_) 4 6) (by nlinarith) (by decide)
    simp only [decide_eq_true_eq]
    split
    · exact (Fits.atom ..).weaken (by omega) (by decide)
    · exact ih

def stripPaid (l : ℕ) : ℕ → ℕ → Run (ℕ × ℕ)
  | 0, n => .atom (0,n) 1 2
  | b+1, n =>
    if l ∣ n then ((stripPaid l b (n/l)).map fun r => (r.1+1,r.2)).frame 5 3
    else .atom (0,n) 3 3

lemma strip_bound (l b n : ℕ) : Fits (stripPaid l b n) (strip l b n) (5*b+1) (3*b+2) := by
  induction b generalizing n with
  | zero => exact Fits.atom ..
  | succ b ih =>
    rw [stripPaid, strip]
    split
    · exact (((ih _).map _).frame 5 3).weaken (by omega) (by omega)
    · exact (Fits.atom ..).weaken (by omega) (by omega)

variable {K : Type*} [Field K]

def chain (s : G → G → K) (P : G) (n : ℕ) : Run (G × K) :=
  if h : n=0 then .atom (0,0) 1 2
  else
    ((chain s P (n/2)).map fun B =>
      let D := Miller.join s B B
      if n%2=1 then Miller.join s D (P,0) else D).frame 16 8
termination_by n
decreasing_by omega

omit [DecidableEq G] in
lemma chain_bound (s : G → G → K) (P : G) (small : n < 2^b) :
    Fits (chain s P n) (Miller.chain s P n) (16*b+1) (8*b+2) := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at small
    rw [show n=0 by omega, chain, Miller.chain, dite_eq_left rfl, dite_eq_left rfl]
    exact Fits.atom ..
  | succ b ih =>
    rw [pow_succ] at small
    rw [chain, Miller.chain]
    by_cases e : n=0
    · rw [dite_eq_left e, dite_eq_left e]
      exact (Fits.atom ..).weaken (by omega) (by omega)
    rw [dite_eq_right e, dite_eq_right e]
    exact (((ih (n:=n/2) (by omega)).map _).frame 16 8).weaken (by omega) (by omega)

def verify (p k : ℕ) (U V : G) : Run (Option ℕ) :=
  if k < p then ((scale k U).map fun X => if X = V then some k else none).tail 4 4
  else .atom none 2 2

lemma verify_bound (k : ℕ) (U V : G) (small : p ≤ 2^b) :
    Fits (verify p k U V) (if k < p ∧ k • U = V then some k else none) (8*b+13) (4*b+5) := by
  unfold verify
  split
  · rename_i lt
    simp only [lt, true_and]
    exact (((scale_bound U (show k ≤ 2^b by omega)).map _).tail 4 4).weaken (by omega) (by omega)
  · rename_i ge
    rw [ite_eq_right (fun h => ge h.1)]
    exact (Fits.atom ..).weaken (by omega) (by omega)

def miller (s : G → G → K) (decode : K → ℕ) (p : ℕ) (U V : G) : Run (Option ℕ) :=
  ((chain s V p).next fun v =>
    ((chain s U p).next fun u =>
      verify p (decode (v.2 / u.2)) U V).frame 4 4).frame 4 4

lemma miller_bound (s : G → G → K) (decode : K → ℕ) (U V : G) (small : p ≤ 2^b) :
    Fits (miller s decode p U V) (Miller.digit s decode p U V) (40*b+55) (8*b+18) := by
  have lt : p < 2^(b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  unfold miller Miller.digit
  refine Fits.weaken (Fits.frame (Fits.next (chain_bound s V lt)
    (Fits.frame (Fits.next (chain_bound s U lt) (verify_bound _ U V small)) 4 4)) 4 4)
    (by omega) (by omega)

variable [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

/-- Two point images and the change of coefficients are fixed-size work. -/
def longDigit (decode : K → ℕ) (p : ℕ) (P Q : W.Point) : Run (Option ℕ) :=
  let c := Miller.simplifyModel W
  (miller (Miller.affineSlope (c.target W)) decode p (c.hom P) (c.hom Q)).frame 128 32

lemma longDigit_bound (decode : K → ℕ) (P Q : W.Point) (small : p ≤ 2^b) :
    Fits (longDigit W decode p P Q) (Miller.longDigit W decode p P Q) (40*b+183) (8*b+50) :=
  ((miller_bound _ _ _ _ small).frame 128 32).weaken (by omega) (by omega)

end ECDLP.GroupReduction.Work
