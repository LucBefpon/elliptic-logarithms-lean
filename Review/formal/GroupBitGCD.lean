import Review.formal.GroupBitRemainder

/-!
A single fixed control table computes gcd on the five-track machine.
The clock tape consists of blocks of w identical sweep selectors followed
by one commit selector. It is independent of the arithmetic input.
-/
namespace ECDLP.GroupReduction.BitMachine.Euclidean
set_option autoImplicit false
open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion

variable {w k n x y : ℕ}

def pad (x : Tape Digit k) : (j : ℕ) → Tape Digit (k+j)
  | 0 => x
  | j+1 => .cons (false,false) (pad x j)

def series (w : ℕ) : (n : ℕ) → Tape Digit ((w+1)*n)
  | 0 => .nil
  | n+1 => .cons (true,false) (pad (series w n) w)

def cycle (s : File w) := code commit (advance s w)

def cycles (s : File w) : ℕ → File w
  | 0 => s
  | n+1 => cycles (cycle s) n

theorem commute (s : File w) (n : ℕ) : cycles s (n+1) = cycle (cycles s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (cycle s)

theorem drive_pad (s : File w) (x : Tape Digit k) (j : ℕ) :
    drive tape s (pad x j) = advance (drive tape s x) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,drive,ih]; rfl

theorem drive_series (s : File w) (n : ℕ) :
    drive tape s (series w n) = cycles s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,drive,drive_pad,ih,commute]; rfl

structure Ready (s : File w) (x y : ℕ) : Prop where
  a : (s.reg .a).read=x
  b : (s.reg .b).read=y
  c : (s.reg .c).read=0

theorem Ready.cycle {s : File w} (h : Ready s x y) (room : 2*x+1 < 2^w) :
    Ready (Euclidean.cycle s) (if y=0 then x else y) (if y=0 then 0 else x%y) := by
  obtain ⟨_,state⟩ := advance_spec s (by rwa [h.a]) h.c le_rfl
  obtain ⟨_,_,divisor,rem⟩ := finished state
  rw [h.a,h.b] at rem
  rw [h.b] at divisor
  obtain ⟨ra,rb,rc⟩ := commit_register (advance s w)
  unfold Euclidean.cycle
  constructor
  · rw [ra,divisor]
    by_cases e : y=0 <;> simp [e,rem,divisor]
  · rw [rb,divisor]
    by_cases e : y=0 <;> simp [e,rem,divisor]
  · rw [rc,Word.read_fill]

theorem final {s : File w} (h : Ready s x y)
    (small : 2*x+1 < 2^w) (other : 2*y+1 < 2^w) (fuel : Euclid.steps y x ≤ n) :
    Ready (cycles s n) (Nat.gcd x y) 0 := by
  induction n generalizing s x y with
  | zero =>
    have e : y=0 := by
      by_contra ne
      rw [Euclid.steps,dite_eq_right ne] at fuel
      omega
    rw [cycles,e,Nat.gcd_zero_right]
    exact e ▸ h
  | succ n ih =>
    rw [cycles]
    have z := h.cycle small
    by_cases e : y=0
    · rw [ite_eq_left e,ite_eq_left e] at z
      rw [e]
      exact ih z small (by omega) (by rw [Euclid.steps,dite_eq_left rfl]; omega)
    · rw [ite_eq_right e,ite_eq_right e] at z
      rw [Euclid.steps,dite_eq_right e] at fuel
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih z other (by have := Nat.mod_le x y; omega) (by omega)

def count (k : ℕ) := (k+3)*(2*k+2)

theorem gcd_bound (h : Fits x k) (g : Fits y k) :
    Runs tape (load (k+2) x y 0) (series (k+2) (2*k+2))
      (Machine.steps (count k) (k+2)) (Machine.space (count k) (k+2))
      (product (Nat.gcd x y)) := by
  let s := load (k+2) x y 0
  let ds := series (k+2) (2*k+2)
  have first := Binary.high h
  have second := Binary.high g
  have pos := Nat.two_pow_pos (k+1)
  have q : 2^(k+2)=2^(k+1)*2 := Nat.pow_succ ..
  have ready : Ready s x y :=
    ⟨Word.read_digits (by omega),Word.read_digits (by omega),Word.read_digits (by omega)⟩
  have last := final ready (by omega) (by omega) (Euclid.steps_le g x)
  refine ⟨⟨process tape s.store ds,(Machine.execute_bound short _ _).1,?_⟩,
    fun _ => Machine.live_bound short _ _ _⟩
  rw [process_refine,File.store_view,drive_series]
  exact last.a

end ECDLP.GroupReduction.BitMachine.Euclidean

