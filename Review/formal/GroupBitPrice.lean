import Review.formal.GroupBitRoot

/-!
Accounting for actual local head transitions. Use the same width through
all rounds. The dynamic estimate compares directly with Scan.columns.
The static estimates are chosen using only the announced input bound.
-/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient.Recursion

variable {w k x y d t m : ℕ} {p : Body}

structure Runs (p : Body) (s : File w) (input : Tape Digit k) (steps bits : ℕ)
    (post : File w → Prop) : Prop where
  output : ∃ a, Machine.run p steps (Machine.start s.store input) = Machine.done a ∧ post a.view
  space : ∀ i, (Wire.machine.bits (Machine.run p i (Machine.start s.store input))).length ≤ bits

def columns (k w : ℕ) := 16*(k+1)*w

theorem head_time (k : ℕ) (low : 4 ≤ w) : Machine.steps k w ≤ 2*columns k w := by
  have a : 1+10*(2*w+3) ≤ 32*w := by omega
  exact (Nat.mul_le_mul (Nat.le_succ k) a).trans (le_of_eq (by unfold columns; rw [Nat.succ_eq_add_one]; ring))

theorem head_space (k : ℕ) (low : 4 ≤ w) : Machine.space k w ≤ 4*columns k w := by
  have h := Nat.mul_le_mul_left k low
  unfold Machine.space columns
  nlinarith

lemma run_of_drive {s : File w} {input : Tape Digit k} {post : File w → Prop}
    (short : Short p) (low : 4 ≤ w) (a : post (drive p s input)) :
    Runs p s input (2*columns k w) (4*columns k w) post := by
  constructor
  · refine ⟨process p s.store input,Machine.padded _ _ _ ?_,?_⟩
    · have h := Machine.time_le short w input.toList.reverse
      rw [List.length_reverse,Tape.length] at h
      exact h.trans (head_time _ low)
    · rwa [process_refine,File.store_view]
  · intro i
    exact (Machine.live_bound short _ _ _).trans (head_space _ low)

lemma Runs.weaken {s : File w} {input : Tape Digit k} {post : File w → Prop}
    (h : Runs p s input t m post) {u v : ℕ} (ht : t ≤ u) (hm : m ≤ v) :
    Runs p s input u v post := by
  obtain ⟨z,e,a⟩ := h.output
  refine ⟨⟨z,?_,a⟩,fun i => (h.space i).trans hm⟩
  rw [← Nat.add_sub_of_le ht,Machine.run_add,e,Machine.stable]

def width {A : Type} (z : Binary.Scan A) := max z.rounds.log2 z.peak.log2 + 4

lemma width_low {A : Type} (z : Binary.Scan A) : 4 ≤ width z := by unfold width; omega

lemma width_room {A : Type} (z : Binary.Scan A) : z.peak < 2^width z := by
  have h : z.peak < 2^(z.peak.log2+1) := Nat.lt_log2_self
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

lemma price_eq {A : Type} {z : Binary.Scan A} (rounds : z.rounds=k) :
    z.columns = columns k (width z) := by
  rw [← rounds]
  rfl

def product (x : ℕ) (s : File w) := (s.reg .a).read = x
def quotient (a b : ℕ) (s : File w) := ((s.reg .a).read,(s.reg .b).read)=(a,b)
def radical (a b : ℕ) (s : File w) := ((s.reg .b).read,(s.reg .c).read)=(a,b)

theorem times_run (h : y < 2^k) (low : 4 ≤ w) (room : (Binary.times k x y).peak < 2^w) :
    Runs times (load w 0 x 0) (binary k y) (2*columns k w) (4*columns k w) (product (x*y)) := by
  refine run_of_drive times_short low ?_
  exact (times_scan w k x y room).1.trans (Binary.times_spec _ _ _ h).1

theorem divide_run (h : x < 2^k) (pos : 0<d)
    (low : 4 ≤ w) (room : (Binary.divide k x d).peak < 2^w) :
    Runs divide (load w 0 0 d) (binary k x) (2*columns k w) (4*columns k w)
      (quotient (x/d) (x%d)) := by
  refine run_of_drive divide_short low ?_
  exact (divide_scan w k x d room).1.trans (Binary.divide_spec _ _ _ h pos).1

theorem root_run (h : x < 4^k) (low : 4 ≤ w) (room : (Binary.root k x).peak < 2^w) :
    Runs root (load w 0 0 0) (quaternary k x) (2*columns k w) (4*columns k w)
      (radical (Nat.sqrt x) (Nat.sqrt x*Nat.sqrt x)) := by
  refine run_of_drive root_short low ?_
  exact (root_scan w k x h room).2.trans (Binary.root_spec _ _ h).1

theorem times_columns (x : ℕ) (h : y < 2^k) :
    let z := Binary.times k x y
    Runs times (load (width z) 0 x 0) (binary k y) (2*z.columns) (4*z.columns) (product (x*y)) := by
  dsimp only
  rw [price_eq (Binary.times_spec k x y h).2.1]
  exact times_run h (width_low _) (width_room _)

theorem divide_columns (h : x < 2^k) (pos : 0<d) :
    let z := Binary.divide k x d
    Runs divide (load (width z) 0 0 d) (binary k x) (2*z.columns) (4*z.columns)
      (quotient (x/d) (x%d)) := by
  dsimp only
  rw [price_eq (Binary.divide_spec _ _ _ h pos).2.1]
  exact divide_run h pos (width_low _) (width_room _)

theorem root_columns (h : x < 4^k) :
    let z := Binary.root k x
    Runs root (load (width z) 0 0 0) (quaternary k x) (2*z.columns) (4*z.columns)
      (radical (Nat.sqrt x) (Nat.sqrt x*Nat.sqrt x)) := by
  dsimp only
  rw [price_eq (Binary.root_spec _ _ h).2.1]
  exact root_run h (width_low _) (width_room _)

end ECDLP.GroupReduction.BitMachine

