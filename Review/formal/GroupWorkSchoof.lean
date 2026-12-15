import Review.formal.GroupWorkDenseTrial
import Review.formal.GroupWorkCRT

/-!
All loops for deterministic recovery of the annihilator, including
testing candidates for primality, scanning residues and the two CRT
passes. Each occurrence of a trial uses its own full cost.
-/
namespace ECDLP.GroupReduction.Work
open Trace Trace.Auxiliary WeierstrassCurve

namespace CRT
variable {b i p t l : ℕ}

def modulus (i : ℕ) : Bill ℤ :=
  ((primeTest i).bill.map fun ok => if 2 < i ∧ ok then (i:ℤ) else 1).pay 4

def modTime (l : ℕ) := 5*l+12

lemma modulus_bound (hi : i < l) : Within (modulus i) (SignedCRT.aux 2 i) (modTime l) := by
  have e := (prime_bound i).bill
  rw [SignedCRT.aux_eq]
  refine Within.weaken (Within.pay ((e.map _).result ?_) 4) (by unfold modTime; omega)
  simp only [decide_eq_true_eq]
  split <;> simp

def scan (test : ℕ → Bill Bool) : ℕ → Bill ℕ
  | 0 => .atom 0 1
  | j+1 => ((test j).next fun ok => if ok then .atom j 1 else scan test j).pay 6

lemma scan_bound {test : ℕ → Bill Bool} {plain : ℕ → Bool}
    (steps : ∀ j < i, Within (test j) (plain j) t) :
    Within (scan test i) (Trace.scan plain i) (i*(t+6)+1) := by
  induction i with
  | zero =>
    rw [scan,Trace.scan,zero_mul,zero_add]
    exact Within.atom ..
  | succ i ih =>
    rw [scan,Trace.scan,Nat.succ_mul i]
    refine Within.weaken (Within.pay (Within.next (steps i (by omega)) (s:=i*(t+6)+1) ?_) 6)
      (by omega)
    split
    · exact (Within.atom ..).weaken (by omega)
    · exact ih (fun j hj => steps j (by omega))

def residue (p : ℕ) (test : ℕ → ℕ → Bill Bool) (i : ℕ) : Bill ℤ :=
  ((modulus i).next fun d =>
    if d=1 then .atom 0 1
    else if i=p then .atom 0 1
    else (scan (test i) i).map fun x => (p:ℤ) * x).pay 8

def resTime (l t : ℕ) := 8+(modTime l+(l*(t+6)+1))

lemma residue_bound (p : ℕ) {test : ℕ → ℕ → Bill Bool} {plain : ℕ → ℕ → Bool}
    (steps : ∀ i, 2 < i → i < l → ∀ j < i, Within (test i j) (plain i j) t)
    (hi : i < l) :
    Within (residue p test i)
      (if SignedCRT.aux 2 i=1 then 0 else if i=p then 0 else (p:ℤ)*Trace.scan (plain i) i)
      (resTime l t) := by
  unfold residue resTime
  refine Within.pay (Within.next (modulus_bound hi) ?_) 8
  split
  · exact (Within.atom ..).weaken (by omega)
  · rename_i active
    split
    · exact (Within.atom ..).weaken (by omega)
    · have large : 2 < i := by
        rw [SignedCRT.aux_eq] at active
        split at active
        · exact (by assumption : 2 < i ∧ i.Prime).1
        · contradiction
      exact ((scan_bound (steps i large hi)).map _).weaken
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi.le) _)

def recover (b p : ℕ) (test : ℕ → ℕ → Bill Bool) : Bill ℕ :=
  ((combine (2^(b+b)+1) modulus (residue p test) (limit b)).map
    fun z => z.toNat/p).pay (16*(b+1)+16)

def recoverTime (b t : ℕ) :=
  16*(b+1)+16 + combineTime (limit b) (modTime (limit b)) (resTime (limit b) t)

lemma recover_bound (p : ℕ) {test : ℕ → ℕ → Bill Bool} {plain : ℕ → ℕ → Bool}
    (steps : ∀ i, 2 < i → i < limit b → ∀ j < i, Within (test i j) (plain i j) t) :
    Within (recover b p test) (recoverScalar b p plain) (recoverTime b t) :=
  ((combine_bound _ (fun _ hi => modulus_bound hi)
    (fun _ hi => residue_bound p steps hi)).map _).pay _

lemma recoverTime_bound (b t : ℕ) :
    recoverTime b t ≤ 2^10*(limit b+1)^2*(t+(limit b+1)) := by
  have small : b ≤ limit b := by rw [limit_eq]; nlinarith [Nat.zero_le b]
  unfold recoverTime combineTime readTime resTime modTime loopTime
  generalize limit b = l at *
  nlinarith only [small,Nat.zero_le l,Nat.zero_le (l^2),Nat.zero_le (l^3),
    Nat.zero_le t,Nat.zero_le (t*l),Nat.zero_le (t*l^2)]

end CRT

variable {K : Type*} [Field K] [DecidableEq K] {b q : ℕ}

def schoof (W : Affine K) (p q b : ℕ) : Bill ℕ :=
  CRT.recover b p (Auxiliary.trial W q)

def schoofTime (b : ℕ) := CRT.recoverTime b (Auxiliary.trialTime (rankBound b) (queries b))

lemma schoof_bound (W : Affine K) (p : ℕ) (room : 2*(q+1) ≤ 2^b) :
    Within (schoof W p q b) (Dense.schoof W p q b) (schoofTime b) :=
  CRT.recover_bound p (fun _ large hi _ hj =>
    Auxiliary.trial_bound W room (by omega) hi hj)

end ECDLP.GroupReduction.Work
