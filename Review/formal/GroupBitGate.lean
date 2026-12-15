import Review.formal.GroupBitTape

/-!
Carry, borrow, comparison, shift and register movement proved directly
by induction on bit columns. A sweep has one Boolean carry bit.
-/
namespace ECDLP.GroupReduction.BitMachine.Gate
open Word
set_option autoImplicit false

variable {w : ℕ}

private theorem overflow (w : ℕ) (c : Bool) :
    2^(w+1)*c.toNat = 2*(2^w*c.toNat) := by
  rw [Nat.pow_succ',Nat.mul_assoc]

theorem add_total (c : Bool) (x y : Word w) :
    read (add.run c x y).word + 2^w*(add.run c x y).flag.toNat =
      read x + read y + c.toNat := by
  induction x generalizing c with
  | nil => cases y; simp [run,Word.read]
  | cons a x ih =>
    cases y with
    | cons b y =>
      have h := ih (add.cell c a b).2 y
      have t := add_cell c a b
      simp only [run,Word.read,overflow]
      omega

theorem sub_total (c : Bool) (x y : Word w) :
    read x + 2^w*(sub.run c x y).flag.toNat =
      read (sub.run c x y).word + read y + c.toNat := by
  induction x generalizing c with
  | nil => cases y; simp [run,Word.read]
  | cons a x ih =>
    cases y with
    | cons b y =>
      have h := ih (sub.cell c a b).2 y
      have t := sub_cell c a b
      simp only [run,Word.read,overflow]
      omega

theorem shift_total (c : Bool) (x y : Word w) :
    read (shift.run c x y).word + 2^w*(shift.run c x y).flag.toNat =
      2*read x + c.toNat := by
  induction x generalizing c with
  | nil => cases y; simp [run,Word.read]
  | cons a x ih =>
    cases y with
    | cons b y =>
      have h := ih a y
      simp only [run,Word.read,cell,overflow]
      omega

theorem add_exact (c : Bool) (x y : Word w) (small : read x+read y+c.toNat < 2^w) :
    read (add.run c x y).word = read x+read y+c.toNat ∧ (add.run c x y).flag=false := by
  have h := add_total c x y
  cases z : (add.run c x y).flag <;> simp [z] at h ⊢ <;> omega

theorem shift_exact (c : Bool) (x y : Word w) (small : 2*read x+c.toNat < 2^w) :
    read (shift.run c x y).word = 2*read x+c.toNat ∧ (shift.run c x y).flag=false := by
  have h := shift_total c x y
  cases z : (shift.run c x y).flag <;> simp [z] at h ⊢ <;> omega

theorem borrow (c : Bool) (x y : Word w) :
    (sub.run c x y).flag = decide (read x < read y+c.toNat) := by
  have h := sub_total c x y
  have a := read_lt (sub.run c x y).word
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  cases z : (sub.run c x y).flag <;> simp [z] at h ⊢ <;> omega

theorem sub_exact (c : Bool) (x y : Word w) (le : read y+c.toNat ≤ read x) :
    read (sub.run c x y).word = read x-(read y+c.toNat) ∧ (sub.run c x y).flag=false := by
  have h := sub_total c x y
  have z := (borrow c x y).trans (decide_eq_false (Nat.not_lt.mpr le))
  rw [z,Bool.toNat_false,Nat.mul_zero] at h
  exact ⟨by omega,z⟩

theorem copy_exact (c : Bool) (x y : Word w) : copy.run c x y = ⟨x,c⟩ := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih => cases y; simp [run,cell,ih]

theorem clear_exact (c : Bool) (x y : Word w) :
    clear.run c x y = ⟨Tape.fill false w,c⟩ := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih => cases y; simp [run,cell,ih,Tape.fill]

theorem select_exact (c : Bool) (x y : Word w) :
    select.run c x y = ⟨if c then x else y,c⟩ := by
  induction x with
  | nil => cases y; simp [run]
  | cons a x ih => cases y; simp only [run,cell,ih]; cases c <;> rfl

theorem any_exact (c : Bool) (x y : Word w) :
    any.run c x y = ⟨x,decide (read x ≠ 0) || c⟩ := by
  induction x generalizing c with
  | nil => cases y; simp [run,Word.read]
  | cons a x ih =>
    cases y
    simp only [run,cell,ih,Word.read]
    cases a <;> simp [Bool.or_comm,Nat.mul_eq_zero]

end ECDLP.GroupReduction.BitMachine.Gate

