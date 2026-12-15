import Review.formal.Parameters
import Review.formal.PrimeSupply

/-!
An operation-count model for the group controller. A record contains a
result, an arithmetic charge and a high-water mark of live slots. A slot
holds an integer, one group or field element, or a fixed-size control
value. Integer widths and the cost of realizing primitives are separate.
The charges are upper envelopes, so a branch may be padded.
-/
namespace ECDLP.GroupReduction.Work
open ECDLP.Parameters

structure Run (α : Type*) where
  value : α
  time : ℕ
  live : ℕ

variable {α β : Type*} {x : α} {y : β} {t s u v m n : ℕ} {p : Run α}

def Run.atom (value : α) (time live : ℕ) : Run α := ⟨value,time,live⟩

/-- Sequential use with no retained temporary from the previous operation. -/
def Run.next (p : Run α) (f : α → Run β) : Run β :=
  let q := f p.value
  ⟨q.value, p.time+q.time, max p.live q.live⟩

/-- Account for a surrounding frame. -/
def Run.frame (p : Run α) (time live : ℕ) : Run α :=
  ⟨p.value, time+p.time, live+p.live⟩

/-- A tail call releases all its temporaries before continuing. -/
def Run.tail (p : Run α) (time live : ℕ) : Run α :=
  ⟨p.value, time+p.time, max live p.live⟩

def Run.map (p : Run α) (f : α → β) : Run β := ⟨f p.value,p.time,p.live⟩

structure Fits (p : Run α) (x : α) (time live : ℕ) : Prop where
  value : p.value = x
  time : p.time ≤ time
  live : p.live ≤ live

namespace Fits
lemma atom (x : α) (t s : ℕ) : Fits (Run.atom x t s) x t s := ⟨rfl,le_rfl,le_rfl⟩

lemma weaken (h : Fits p x t s) (time : t ≤ u) (space : s ≤ v) : Fits p x u v :=
  ⟨h.value,h.time.trans time,h.live.trans space⟩

lemma result (h : Fits p x t s) {a : α} (e : x=a) : Fits p a t s := e ▸ h

lemma frame (h : Fits p x t s) (u v : ℕ) : Fits (p.frame u v) x (u+t) (v+s) :=
  ⟨h.value,Nat.add_le_add_left h.time _,Nat.add_le_add_left h.live _⟩

lemma tail (h : Fits p x t s) (u v : ℕ) : Fits (p.tail u v) x (u+t) (max v s) :=
  ⟨h.value,Nat.add_le_add_left h.time _,max_le_max le_rfl h.live⟩

lemma map (h : Fits p x t s) (f : α → β) : Fits (p.map f) (f x) t s :=
  ⟨congrArg f h.value,h.time,h.live⟩

lemma next (h : Fits p x t s) {f : α → Run β} (k : Fits (f x) y u v) :
    Fits (p.next f) y (t+u) (max s v) := by
  have l : Fits (f p.value) y u v := h.value.symm ▸ k
  exact ⟨l.value,Nat.add_le_add h.time l.time,max_le_max h.live l.live⟩

end Fits

lemma bits_le {m n : ℕ} (bound : n ≤ 2^m) : bits n ≤ m+1 := by
  by_cases e : n=0
  · rw [e]
    exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  have h : n < 2^(m+1) := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr h)

/-- One digit by halving, doubling, and optionally adding the base. The
charge covers the two group operations and the digit and control arithmetic. -/
def scaleAux {G : Type*} [AddCommMonoid G] (P : G) : ℕ → ℕ → Run G
  | 0, _ => .atom 0 1 1
  | d+1, k =>
    ((scaleAux P d (k/2)).map fun Q => if k%2=0 then Q+Q else Q+Q+P).frame 8 4

def scale {G : Type*} [AddCommMonoid G] (k : ℕ) (P : G) : Run G := scaleAux P (bits k) k

lemma scaleAux_bound {G : Type*} [AddCommMonoid G] (P : G) (small : n < 2^m) :
    Fits (scaleAux P m n) (n • P) (8*m+1) (4*m+1) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at small
    rw [show n=0 by omega, zero_smul]
    exact Fits.atom _ _ _
  | succ m ih =>
    rw [pow_succ] at small
    have h := ih (n:=n/2) (by omega)
    rw [scaleAux]
    apply Fits.weaken _ (show 8+(8*m+1) ≤ _ by omega) (show 4+(4*m+1) ≤ _ by omega)
    apply Fits.frame
    refine (h.map _).result ?_
    split
    · rw [← add_smul, show n/2+n/2=n by omega]
    · rw [← add_smul, ← succ_nsmul, show n/2+n/2+1=n by omega]

lemma scale_bound {G : Type*} [AddCommMonoid G] (P : G) (small : n ≤ 2^m) :
    Fits (scale n P) (n • P) (8*m+9) (4*m+5) := by
  have h := bits_le small
  exact (scaleAux_bound P (floor n)).weaken (by omega) (by omega)

/-- Explicit descending trial division for primality. -/
def trial (i : ℕ) : ℕ → Run Bool
  | 0 => .atom true 1 1
  | k+1 => if i%(k+2)=0 then .atom false 5 5 else (trial i k).tail 5 5

theorem trial_bound (i k : ℕ) : Fits (trial i k) (SignedCRT.trial i k) (5*k+1) 5 := by
  induction k with
  | zero => exact (Fits.atom true 1 1).weaken le_rfl (by decide)
  | succ k ih =>
    rw [trial, SignedCRT.trial]
    split
    · exact (Fits.atom false 5 5).weaken (by omega) le_rfl
    · exact (ih.tail 5 5).weaken (by omega) (max_le le_rfl le_rfl)

def primeTest (i : ℕ) : Run Bool :=
  if i<2 then .atom false 2 2 else (trial i (i-2)).tail 2 3

theorem prime_bound (i : ℕ) : Fits (primeTest i) (decide i.Prime) (5*i+3) 5 := by
  have e : SignedCRT.primeTest i = decide i.Prime := by
    rw [Bool.eq_iff_iff, SignedCRT.primeTest_iff, decide_eq_true_eq]
  rw [← e, primeTest, SignedCRT.primeTest]
  split
  · exact (Fits.atom false 2 2).weaken (by omega) (by decide)
  · exact ((trial_bound i _).tail 2 3).weaken (by omega) (by decide)

end ECDLP.GroupReduction.Work
