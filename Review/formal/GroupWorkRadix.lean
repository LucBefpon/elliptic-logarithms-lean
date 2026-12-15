import Review.formal.GroupWorkPattern

/-!
Signed radix search. At each leaf the two subset sums are evaluated by a
bounded loop, and coprimality by an integer primitive. In the outer loop
the next candidate is constructed only after a failure.
-/
namespace ECDLP.GroupReduction.Work
open Signed Finset

variable {D m k n b w : ℕ} {a : Finset ℕ} {z : Pattern}

def partialSum (m D : ℕ) (a : Finset ℕ) : ℕ → Run ℕ
  | 0 => .atom 0 1 1
  | k+1 =>
    ((partialSum m D a k).next fun acc =>
      (power D k).map fun x => acc + if k ∈ a then x else 0).frame (8*(m+1)) 8

lemma partialSum_bound (D : ℕ) (a : Finset ℕ) (small : k ≤ m) :
    Fits (partialSum m D a k) (∑ i ∈ range k, if i ∈ a then D^i else 0)
      (k*(16*m+16)+1) (12*k+1) := by
  induction k with
  | zero =>
    simp only [partialSum,range_zero,sum_empty,zero_mul,mul_zero,zero_add]
    exact Fits.atom ..
  | succ k ih =>
    rw [partialSum, sum_range_succ, Nat.succ_mul k]
    exact ((Fits.next (ih (by omega)) ((power_bound D k).map _)).frame _ _).weaken
      (by omega) (by omega)

lemma unsigned_bound (D : ℕ) (subset : a ⊆ range m) :
    Fits (partialSum m D a m) (unsigned D a) (overhead m) (overhead m) := by
  have h := partialSum_bound D a (le_refl m)
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr subset] at h
  exact h.weaken (by unfold overhead; nlinarith) (by unfold overhead; nlinarith)

def evalWeight (m n D : ℕ) (z : Pattern) : Run ℕ :=
  ((partialSum m D z.1 m).next fun left =>
    (partialSum m D z.2 m).map fun right => left + (n - right%n)).frame 6 6

lemma weight_bound (n D : ℕ) (valid : Valid m z) :
    Fits (evalWeight m n D z) (weight n D z) (3*overhead m) (3*overhead m) := by
  unfold evalWeight weight
  have : 6 ≤ overhead m := by unfold overhead; nlinarith [Nat.zero_le m]
  exact ((Fits.next (unsigned_bound D valid.1)
    ((unsigned_bound D valid.2.1).map _)).frame 6 6).weaken (by omega) (by omega)

/-- Uniform bit lengths for the unsigned sums and all their partial sums. -/
lemma unsigned_size (size : D ≤ 2^w) (subset : a ⊆ range m) :
    unsigned D a ≤ 2^(m+w*m) := by
  have term : ∀ i ∈ a, D^i ≤ 2^(w*m) := by
    intro i hi
    rw [pow_mul]
    exact (Nat.pow_le_pow_left size i).trans
      (Nat.pow_le_pow_right (by positivity) (mem_range.mp (subset hi)).le)
  have card := card_le_card subset
  rw [card_range] at card
  rw [pow_add]
  have sum := sum_le_card_nsmul a (fun i => D^i) _ term
  rw [smul_eq_mul] at sum
  exact sum.trans (Nat.mul_le_mul_right _ (card.trans Nat.lt_two_pow_self.le))

def wordWidth (b m w : ℕ) := b + (m+w*m) + 1

lemma weight_size (small : n ≤ 2^b) (size : D ≤ 2^w) (valid : Valid m z) :
    weight n D z ≤ 2^wordWidth b m w := by
  have first := (unsigned_size size valid.1).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (m+w*m) b))
  have second := small.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b (m+w*m)))
  rw [weight,wordWidth,pow_succ]
  omega

def testTime (m : ℕ) := 2^(2*m)*(8*overhead m)
def testLive (m : ℕ) := 8*overhead m

def test (m n D : ℕ) : Run Bool :=
  ((patterns m fun z =>
    ((evalWeight m n D z).map fun a => if a.Coprime n then none else some ()).frame 4 4).map
      Option.isNone).frame 4 4

lemma test_bound (m n D : ℕ) : Fits (test m n D) (testRadix m n D) (testTime m) (testLive m) := by
  unfold test testRadix
  have low : 8 ≤ overhead m := by unfold overhead; nlinarith [Nat.zero_le m]
  refine Fits.weaken (Fits.frame (Fits.map (patterns_bound (t:=4*overhead m) (s:=4*overhead m)
    (fun z hz => (((weight_bound n D hz).map _).frame 4 4).weaken
      (by omega) (by omega))) _) 4 4) ?_ (by unfold testLive; omega)
  unfold patternTime testTime
  nlinarith [Nat.two_pow_pos (2*m)]

def pick (m n seed : ℕ) : ℕ → Run (Option ℕ)
  | 0 => .atom none 1 1
  | j+1 =>
    ((test m n (candidate seed j)).next fun pass =>
      if pass then .atom (some j) 1 1 else pick m n seed j).tail 6 8

lemma pick_bound (m n seed len : ℕ) :
    Fits (pick m n seed len) (pickIndex m n seed len)
      (len*(testTime m+6)+1) (testLive m+8) := by
  induction len with
  | zero =>
    rw [pick,pickIndex,zero_mul]
    exact (Fits.atom ..).weaken le_rfl (by omega)
  | succ j ih =>
    rw [pick,pickIndex,Nat.succ_mul j]
    refine Fits.weaken (Fits.tail (Fits.next (test_bound ..) (u:=j*(testTime m+6)+1)
      (v:=testLive m+8) ?_) 6 8) (by omega) (by omega)
    split
    · exact (Fits.atom ..).weaken (by omega) (by omega)
    · exact ih

def select (b m seed n : ℕ) : Run (Option ℕ) :=
  ((pick m n seed (trials b m)).map (Option.map (candidate seed))).frame 6 6

lemma select_bound (b m seed n : ℕ) :
    Fits (select b m seed n) (choose b m seed n)
      (trials b m*(testTime m+6)+7) (testLive m+14) :=
  (((pick_bound m n seed _).map _).frame 6 6).weaken (by omega) (by omega)

end ECDLP.GroupReduction.Work
