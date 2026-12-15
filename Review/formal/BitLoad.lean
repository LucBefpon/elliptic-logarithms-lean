import Review.formal.BitSweep
import Review.formal.BitClock

/-!
# Preparing a padded register bank from two unpadded words
A read beyond the end of a string yields a zero and leaves the string
empty. A width clock therefore controls all padding, including zero inputs.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

def Prog.nextBit (f : Bool → Prog) := Prog.peek fun c =>
  match c with
  | none => f false
  | some a => .pop ▷ₛ f (bit a)

theorem Fast.nextBit (v : ℕ) (f : Bool → Prog)
    (h : Fast (f (Word.low v)) (num (v/2)::s) t i) :
    Fast (.nextBit f) (num v::s) t (i+3) := by
  unfold Prog.nextBit
  by_cases z : v=0
  · subst v
    rw [num_zero]
    have q : Fast (f false) ([]::s) t i := by simpa only [Nat.zero_div,num_zero,show Word.low 0 = false by decide] using h
    exact (Fast.peek _ q).weaken (by omega)
  rw [num_cons z]
  apply Fast.weaken _ (show 1+i+1+1 ≤ i+3 by omega)
  apply Fast.peek
  exact pop _ _ _ ≫ₛ h

inductive Wiring where
  | plain | flipped | middle | last | empty

def Wiring.file (a : Wiring) (w x y : ℕ) : File w :=
  match a with
  | .plain => load w x y 0
  | .flipped => load w y x 0
  | .middle => load w 0 x 0
  | .last => load w 0 0 y
  | .empty => load w 0 0 0

def row3 (b c d : Bool) : Symbol
  | .a => b
  | .b => c
  | .c => d
  | _ => false

def Wiring.column (a : Wiring) (b c : Bool) : Symbol :=
  match a with
  | .plain => row3 b c false
  | .flipped => row3 c b false
  | .middle => row3 false b false
  | .last => row3 false false c
  | .empty => row3 false false false

theorem load_succ (w x y z : ℕ) :
    (load (w+1) x y z).store.tape =
      Tape.cons (row3 (Word.low x) (Word.low y) (Word.low z))
        (load w (x/2) (y/2) (z/2)).store.tape := by
  simp only [File.store,pack]
  congr 1
  · funext r
    cases r <;> rfl
  · apply congrArg pack
    funext r
    cases r <;> rfl

theorem Wiring.file_succ (a : Wiring) (w x y : ℕ) :
    (a.file (w+1) x y).store.tape.toList =
    a.column (Word.low x) (Word.low y) :: (a.file w (x/2) (y/2)).store.tape.toList := by
  cases a <;> simp only [file,load_succ,Tape.toList] <;> rfl

def Wiring.take (a : Wiring) := Prog.nextBit fun b =>
  .under (.nextBit fun c => .under (.put (a.column b c)))

theorem Wiring.take_eq (a : Wiring) (x y : ℕ) (u : Strip) (s : Pile) :
    Fast a.take (num x::num y::u::s)
      (num (x/2)::num (y/2)::(a.column (Word.low x) (Word.low y)::u)::s) 9 := by
  apply Fast.nextBit x
  apply Fast.under
  apply Fast.nextBit y
  exact (Fast.put _ u s).under _

theorem Wiring.scan (a : Wiring) (w x y : ℕ) (p : x < 2^w) (q : y < 2^w) (u : Strip) (s : Pile) :
    Fast (.scan fun _ => a.take) (unary w::num x::num y::u::s)
      ([]::[]::((a.file w x y).store.tape.toList.reverse++u)::s) (14*w+3) := by
  induction w generalizing x y u with
  | zero =>
    rw [pow_zero] at p q
    rw [show x=0 by omega,show y=0 by omega,num_zero]
    exact Fast.scan_nil _ _
  | succ w ih =>
    rw [pow_succ] at p q
    have h := Fast.scan_cons (w:=fun _ => a.take) (a:=sym false) (a.take_eq x y u s)
      (ih (x/2) (y/2) (by omega) (by omega) _) rfl
    rw [unary_succ,file_succ]
    exact (h.equal (by simp)).weaken (by omega)

def Wiring.prepare (a : Wiring) (m c : ℕ) := Prog.clock m c ▷ₛ
  .under (.under (.under (.repeatBits (sym false) 1 ▷ₛ .start))) ▷ₛ
  .scan (fun _ => a.take) ▷ₛ .finish ▷ₛ .finish ▷ₛ .rev

theorem Wiring.prepare_eq (a : Wiring) (m c : ℕ) (x y : ℕ) (s : Pile)
    (lo : 1 ≤ m) (hi : m ≤ 2) (v : c ≤ 6) :
    let k := BitStacks.width x y
    let w := m*k+c
    let z := (a.file w x y).store
    Fast (a.prepare m c) (num x::num y::s)
      (z.tape.toList::flag z.flag::s) (256*(k+1)) := by
  let k := BitStacks.width x y
  let w := m*k+c
  have r : k ≤ w := (Nat.le_mul_of_pos_left _ lo).trans (Nat.le_add_right _ _)
  have e := Nat.pow_le_pow_right (by decide : 0<2) r
  have y₀ := a.scan w x y ((below x y).1.trans_le e) ((below x y).2.trans_le e) [] (flag false::s)
  have v₀ := Fast.clock m c (num x) (num y) s hi v ≫ₛ
    ((((Fast.repeatBits (sym false) s 1 ≫ₛ Fast.start _).under _).under _).under _) ≫ₛ
    y₀ ≫ₛ Fast.finish _ ≫ₛ Fast.finish _ ≫ₛ Fast.rev _ _
  have g : (a.file w x y).store.flag = false := by cases a <;> rfl
  have b : w ≤ 2*k+6 := Nat.add_le_add (Nat.mul_le_mul_right k hi) v
  apply Fast.weaken (v₀.equal (by rw [List.append_nil,List.reverse_reverse,←g]))
  simp only [List.length_append,List.length_nil,List.length_reverse,Tape.length]
  change 80*(k+1)+_+1 ≤ 256*(k+1)
  omega

end ECDLP.BitStacks

