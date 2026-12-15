import Review.formal.GroupBitHead

/-! Time and simultaneous storage bounds for every machine prefix. -/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false

def Short (p : Body) : Prop := ∀ d, (p d).length ≤ 10

namespace Machine
variable {p : Body} {k w t : ℕ}

/-- The head splits the five-track bank into two stacks. Their joint
length is invariant, including in the middle of a write or return. -/
structure Shape (k w : ℕ) (s : Machine) : Prop where
  pending : s.input.length ≤ k
  program : s.todo.length ≤ 10
  rows : s.left.length+s.right.length = w

theorem start_shape (s : Packed w) (x : Tape Digit k) : Shape k w (start s x) := by
  constructor <;> simp [start,atStart]

theorem Shape.step {s : Machine} (h : Shape k w s) (short : Short p) :
    Shape k w (Machine.step p s) := by
  rcases s with ⟨mode,ds,cs,l,r,f⟩
  rcases h with ⟨pending,program,rows⟩
  dsimp only at pending program rows
  cases mode with
  | dispatch =>
    cases ds <;> cases cs <;> simp only [Machine.step] <;> constructor <;>
      simp only [List.length_cons,List.length_nil] at * <;> first | exact short _ | omega
  | forward i =>
    cases r <;> simp only [Machine.step] <;> constructor <;>
      simp only [List.length_cons,List.length_nil] at * <;> omega
  | back =>
    cases l <;> simp only [Machine.step] <;> constructor <;>
      simp only [List.length_cons,List.length_nil] at * <;> omega

theorem Shape.run {s : Machine} (h : Shape k w s) (short : Short p) (t : ℕ) :
    Shape k w (Machine.run p t s) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [run_succ]; exact ih.step short

def steps (k w : ℕ) := k*(1+10*(2*w+3))

theorem time_le (short : Short p) (w : ℕ) (ds : List Digit) :
    time p w ds ≤ steps ds.length w := by
  induction ds with
  | nil => simp [time,steps]
  | cons d ds ih =>
    rw [time,List.length_cons,steps,Nat.succ_mul]
    have h := Nat.mul_le_mul_right (sweepTime w) (short d)
    unfold sweepTime steps at *
    omega

theorem execute_bound (short : Short p) (s : Packed w) (x : Tape Digit k) :
    run p (steps k w) (start s x) = done (BitMachine.process p s x) ∧
    ∀ t, Shape k w (run p t (start s x)) := by
  refine ⟨padded _ _ _ ?_,fun t => (start_shape s x).run short t⟩
  simpa only [List.length_reverse,Tape.length] using time_le short w x.toList.reverse

end Machine
end ECDLP.GroupReduction.BitMachine

