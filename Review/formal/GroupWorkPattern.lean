import Review.formal.GroupWorkPrime
import Review.formal.GroupSignedCollision

/-! Recursion through signed patterns. The charge includes building lazy
continuations, inserting a single index and comparing two finite sets. -/
namespace ECDLP.GroupReduction.Work
open Signed Finset

variable {α : Type*} {m s t : ℕ}

def prefer (a : Run (Option α)) (later : Unit → Run (Option α)) : Run (Option α) :=
  a.next fun x =>
    match x with
    | none => later ()
    | some y => .atom (some y) 1 1

lemma prefer_bound {a b : Run (Option α)} {x y : Option α}
    (h : Fits a x t s) (k : Fits b y t s) :
    Fits (prefer a (fun _ => b)) (Signed.prefer x (fun _ => y)) (2*t+1) (s+1) := by
  unfold prefer
  refine Fits.weaken (Fits.next h (u:=t+1) (v:=s+1) ?_) (by omega) (by omega)
  cases x with
  | none => exact k.weaken (by omega) (by omega)
  | some x => exact (Fits.atom ..).weaken (by omega) (by omega)

def overhead (m : ℕ) := 64*(m+1)^2
def branchTime (m t : ℕ) := 2^m*(t+overhead m)

def subsets : ℕ → (Finset ℕ → Run (Option α)) → Run (Option α)
  | 0, test => (test ∅).frame 2 2
  | m+1, test =>
    (subsets m fun a =>
      (prefer (test a) (fun _ => test (insert m a))).frame (16*(m+1)) (8*(m+1))).frame 4 4

lemma subsets_bound {test : Finset ℕ → Option α} {paid : Finset ℕ → Run (Option α)}
    (budget : ∀ a ⊆ range m, Fits (paid a) (test a) t s) :
    Fits (subsets m paid) (firstSubset m test) (branchTime m t) (s+overhead m) := by
  induction m generalizing t s test paid with
  | zero =>
    rw [firstSubset, subsets]
    exact ((budget _ (empty_subset _)).frame 2 2).weaken
      (by simp [branchTime,overhead]; omega) (by simp [overhead]; omega)
  | succ m ih =>
    rw [subsets, firstSubset]
    rw [range_add_one] at budget
    refine Fits.weaken (Fits.frame (ih (t:=16*(m+1)+(2*t+1)) (s:=8*(m+1)+(s+1))
      (fun a ha => (prefer_bound (budget a (ha.trans (subset_insert _ _)))
        (budget _ (insert_subset_insert m ha))).frame _ _)) 4 4) ?_ ?_
    · unfold branchTime overhead
      rw [pow_succ 2 m]
      have pos := Nat.two_pow_pos m
      nlinarith [Nat.zero_le (2^m*m^2)]
    · unfold overhead
      nlinarith

def patterns (m : ℕ) (test : Pattern → Run (Option α)) : Run (Option α) :=
  subsets m fun a => subsets m fun c =>
    (if a=c then Run.atom none 0 0 else test (a,c)).frame (overhead m) (overhead m)

def patternTime (m t : ℕ) := 2^(2*m)*(t+3*overhead m)

lemma patterns_bound {test : Pattern → Option α} {paid : Pattern → Run (Option α)}
    (budget : ∀ z, Valid m z → Fits (paid z) (test z) t s) :
    Fits (patterns m paid) (firstPattern m test) (patternTime m t) (s+3*overhead m) := by
  unfold patterns firstPattern
  refine Fits.weaken (subsets_bound (t:=branchTime m (overhead m+t))
    (s:=overhead m+s+overhead m) ?_) ?_ (by omega)
  · intro a ha
    apply subsets_bound
    intro c hc
    apply Fits.frame
    split
    · exact (Fits.atom ..).weaken (Nat.zero_le _) (Nat.zero_le _)
    · exact budget _ ⟨ha,hc,‹_›⟩
  · unfold branchTime patternTime
    rw [two_mul, pow_add]
    have := Nat.succ_le_of_lt (Nat.two_pow_pos m)
    have h := Nat.mul_le_mul_right (overhead m) this
    apply le_trans _ (le_of_eq (show 2^m * (2^m*(t+3*overhead m)) = _ by ring))
    apply Nat.mul_le_mul_left
    nlinarith

lemma patterns_twice {test : Pattern → Pattern → Option α}
    {paid : Pattern → Pattern → Run (Option α)}
    (budget : ∀ z w, Valid m z → Valid m w → Fits (paid z w) (test z w) t s) :
    Fits (patterns m (fun z => patterns m (paid z)))
      (firstPattern m (fun z => firstPattern m (test z)))
      (2^(4*m)*(t+6*overhead m)) (s+6*overhead m) := by
  refine Fits.weaken (patterns_bound (fun z hz =>
    patterns_bound (fun w hw => budget z w hz hw))) ?_ (by omega)
  unfold patternTime
  rw [show 4*m=2*m+2*m by omega, pow_add, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.succ_le_of_lt (Nat.two_pow_pos (2*m))
  have h := Nat.mul_le_mul_right (overhead m) this
  nlinarith

end ECDLP.GroupReduction.Work
