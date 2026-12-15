import Review.formal.BitLoad

/-!
# Binary, base-four and unit input tapes for arithmetic
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

def digits (ds : List Digit) := ds.map digit

inductive Format where
  | one | two

def Format.tape (f : Format) (k n : ℕ) : Tape Digit k :=
  match f with
  | .one => binary k n
  | .two => quaternary k n

def Format.consume : Format → Prog
  | .one => .nextBit (fun a => .under (.put (digit (a,false))))
  | .two => .nextBit (fun a => .nextBit (fun b => .under (.put (digit (a,b)))))

theorem Format.scan (f : Format) (k n : ℕ) (h : n < 2^k) (l : Strip) (s : Pile) :
    Fast (.scan (fun _ => f.consume)) (unary k::num n::l::s)
      ([]::(digits (f.tape k n).toList.reverse++l)::s) (13*k+3) := by
  induction k generalizing n l with
  | zero =>
    rw [pow_zero] at h
    rw [show n=0 by omega,num_zero]
    cases f <;> exact Fast.scan_nil _ _
  | succ k ih =>
    rw [pow_succ] at h
    rw [unary_succ]
    cases f with
    | one =>
      have q : Fast Format.one.consume (num n::l::s)
          (num (n/2)::(digit (Word.low n,false)::l)::s) 5 := by
        rw [consume]
        apply Fast.nextBit n (i:=2)
        exact (Fast.put _ _ _).under _
      have a := Fast.scan_cons (w:=fun _ => Format.one.consume) (a:=sym false)
        q (ih (n/2) (by omega) _) rfl
      exact (a.equal (by simp [digits,tape,binary,Word.digits,Tape.toList])).weaken (by omega)
    | two =>
      have q : Fast Format.two.consume (num n::l::s)
          (num (n/4)::(digit (Word.low n,Word.low (n/2))::l)::s) 8 := by
        rw [consume]
        apply Fast.nextBit n (i:=5)
        apply Fast.nextBit (n/2) (i:=2)
        rw [Nat.div_div_eq_div_mul]
        exact (Fast.put _ _ _).under _
      have a := Fast.scan_cons (w:=fun _ => Format.two.consume) (a:=sym false)
        q (ih (n/4) (by omega) _) rfl
      exact (a.equal (by simp [digits,tape,quaternary,Tape.toList])).weaken (by omega)

def Format.read (f : Format) := Prog.under (.under (.erase ▷ₛ .start)) ▷ₛ
  .scan (fun _ => f.consume) ▷ₛ .finish

theorem Format.read_eq (f : Format) (k n : ℕ) (h : n < 2^k) (y : Strip) (s : Pile) :
    Fast f.read (unary k::num n::y::s) (digits (f.tape k n).toList.reverse::s)
      (13*k+6*y.length+16) := by
  have q := ((Fast.erase y s ≫ₛ Fast.start _).under (num n)).under (unary k) ≫ₛ
    f.scan k n h [] s ≫ₛ Fast.finish _
  exact (q.equal (by rw [List.append_nil])).weaken (by omega)

def Format.first (a : Format) := Prog.clock 1 1 ▷ₛ a.read
def Format.second (a : Format) := Prog.clock 1 1 ▷ₛ .under .swap ▷ₛ a.read

theorem Format.first_eq (a : Format) (x y : ℕ) (s : Pile) :
    let k := BitStacks.width x y
    Fast a.first (num x::num y::s) (digits (a.tape (k+1) x).toList.reverse::s)
      (128*(k+1)) := by
  have c := Fast.clock 1 1 (num x) (num y) s (by decide) (by decide)
  rw [one_mul] at c
  have h := (below x y).1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact (c ≫ₛ a.read_eq _ x h _ _).weaken (by unfold BitStacks.width;omega)

theorem Format.second_eq (a : Format) (x y : ℕ) (s : Pile) :
    let k := BitStacks.width x y
    Fast a.second (num x::num y::s) (digits (a.tape (k+1) y).toList.reverse::s)
      (128*(k+1)) := by
  have c := Fast.clock 1 1 (num x) (num y) s (by decide) (by decide)
  rw [one_mul] at c
  have h := (below x y).2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact (c ≫ₛ (Fast.swap _ _ _).under _ ≫ₛ a.read_eq _ y h _ _).weaken
    (by unfold BitStacks.width;omega)

def simple := Prog.erase ▷ₛ .erase ▷ₛ .repeatBits (digit (false,false)) 1

theorem simple_eq (x y : ℕ) (s : Pile) :
    Fast simple (num x::num y::s) (digits (unit (false,false)).toList.reverse::s)
      (128*(BitStacks.width x y+1)) :=
  (Fast.erase _ _ ≫ₛ Fast.erase _ _ ≫ₛ Fast.repeatBits _ _ 1).weaken
    (by unfold BitStacks.width;omega)

end ECDLP.BitStacks

