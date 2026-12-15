import Review.formal.GroupWorkPattern
import Review.formal.GroupBoxQueries
import Review.formal.GroupQueryBudget

/-!
One adaptive search costs at most (2b+1)d box calls even on an arbitrary
bit stream. The controller stores the current digit vectors and counters.
The only sums evaluated here are over at most d pivot indices.
-/
namespace ECDLP.GroupReduction.Work
open RadixBox Finset ECDLP.Prefix

variable {ι A : Type*} [AddCommMonoid A] {t s b d D n : ℕ}

def sumPaid (paid : ι → Run A) : List ι → Run A
  | [] => .atom 0 1 1
  | i::is => ((paid i).next fun x => (sumPaid paid is).map (x+·)).frame 6 6

lemma sum_bound {paid : ι → Run A} {plain : ι → A} (l : List ι)
    (budget : ∀ i, Fits (paid i) (plain i) t s) :
    Fits (sumPaid paid l) (l.map plain).sum (l.length*(t+6)+1) (6*l.length+s+1) := by
  induction l with
  | nil =>
    simp only [sumPaid,List.map_nil,List.sum_nil,List.length_nil,zero_mul,mul_zero,zero_add]
    exact (Fits.atom ..).weaken le_rfl (by omega)
  | cons i l ih =>
    rw [sumPaid,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length]
    exact ((Fits.next (budget i) (ih.map _)).frame 6 6).weaken (by omega) (by omega)

variable [DecidableEq A]

/-- Charge for preparing digit vectors is per pivot. A literal evaluation
of all powers D^i for i < d by i successive multiplications suffices. -/
def boxes (D : ℕ) (paid : Reader d (Run A)) (u : ℕ) : Run Bool :=
  let y := digits d D u
  let one := fun i =>
    (if 0 < y i then paid u (lower y i) (lengths D y i) else Run.atom 0 0 0).frame
      (overhead d) (overhead d)
  ((sumPaid one (List.finRange d)).map fun x => decide (x ≠ 0)).frame (overhead d) (overhead d)

def boxTime (d t : ℕ) := overhead d + (d*(overhead d+t+6)+1)
def boxLive (d s : ℕ) := overhead d + (6*d+(overhead d+s)+1)

lemma boxes_bound {paid : Reader d (Run A)} {plain : Reader d A}
    (pos : 0<D) (u : ℕ)
    (budget : ∀ lo B, ValidBox D lo B → Fits (paid u lo B) (plain u lo B) t s) :
    Fits (boxes D paid u) (query D plain u) (boxTime d t) (boxLive d s) := by
  simp only [boxes,query,visit,active,sum_filter,Fin.sum_univ_def,boxTime,boxLive]
  apply Fits.frame
  apply Fits.map
  refine Fits.weaken (sum_bound _ (t:=overhead d+t) (s:=overhead d+s) ?_) ?_ ?_
  · intro i
    apply Fits.frame
    split
    · rename_i hi
      exact budget _ _ (valid_box (valid_digits pos _ _) (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · exact (Fits.atom ..).weaken (Nat.zero_le _) (Nat.zero_le _)
  · simp
  · simp

/-- Charge for a lazy continuation includes computing the next tested
power of two from scratch in at most b multiplications. -/
def follow (b cap : ℕ) (paid : ℕ → Run Bool) : Program → Run (Option ℕ)
  | .done out => .atom out 1 1
  | .ask u next =>
    ((paid (min u cap)).next fun bit => follow b cap paid (next bit)).frame (8*b+16) 16

lemma follow_bound {paid : ℕ → Run Bool} {plain : ℕ → Bool} {f limit : ℕ} {prog : Program}
    (b : ℕ) (ok : prog.Budget limit f)
    (budget : ∀ u ≤ n, Fits (paid u) (plain u) t s) :
    Fits (follow b n paid prog) (prog.run fun u => plain (min u n))
      (f*(t+(8*b+16))+1) (16*f+s+1) := by
  induction prog generalizing f with
  | done out =>
    rw [follow,Program.run]
    exact (Fits.atom ..).weaken (by omega) (by omega)
  | ask u next ih =>
    cases f with
    | zero => exact False.elim ok
    | succ f =>
      rw [follow,Program.run,Nat.succ_mul f]
      exact ((Fits.next (budget _ (min_le_right _ _)) (ih _ (ok.2 _))).frame _ _).weaken
        (by omega) (by omega)

def seek (b n : ℕ) (paid : ℕ → Run Bool) := follow b n paid (search b)
def seekTime (b t : ℕ) := (2*b+1)*(t+(8*b+16))+1
def seekLive (b s : ℕ) := 16*(2*b+1)+s+1

lemma seek_bound {paid : ℕ → Run Bool} {plain : ℕ → Bool}
    (b : ℕ) (budget : ∀ u ≤ n, Fits (paid u) (plain u) t s) :
    Fits (seek b n paid) (cappedSearch b n plain) (seekTime b t) (seekLive b s) :=
  follow_bound b (query_bound b) budget

lemma order_bound (b n : ℕ) (q : ℕ → Bool) : readOrder b n q ≤ 2^b := by
  have low := (Signed.Guarded.every_path (query_bound b) n q).2.2
  rw [readOrder]
  cases h : cappedSearch b n q with
  | none => exact Nat.two_pow_pos _
  | some k => exact low k h

end ECDLP.GroupReduction.Work
