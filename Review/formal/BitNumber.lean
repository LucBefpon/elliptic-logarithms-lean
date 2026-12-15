import Review.formal.BitScan

/-!
# Canonical binary numbers, least significant symbol first
Zero is the empty string. The decoder reads one bit from each symbol.
For arbitrary precision registers we remove high zeroes before returning.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

def num (v : ℕ) : Strip :=
  if v = 0 then [] else sym (Word.low v) :: num (v/2)
termination_by v
decreasing_by omega

@[simp] theorem num_zero : num 0 = [] := by rw [num,ite_eq_left rfl]

theorem num_cons {v : ℕ} (h : v ≠ 0) : num v = sym (Word.low v) :: num (v/2) := by
  rw [num,ite_eq_right h]

theorem num_flag (b : Bool) : num b.toNat = if b then [sym true] else [] := by
  cases b with
  | false => exact num_zero
  | true => rw [Bool.toNat_true,num_cons (by decide),show 1/2=0 by decide,num_zero]; rfl

@[simp] theorem bit_sym (b : Bool) : bit (sym b) = b := rfl

def value : Strip → ℕ
  | [] => 0
  | a::x => (bit a).toNat + 2*value x

@[simp] theorem value_num (n : ℕ) : value (num n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,num_zero,value]
    rw [num_cons z,value,bit_sym,Word.low_val,ih _ (show n/2<n by omega)]
    omega

theorem value_lt (x : Strip) : value x < 2^x.length := by
  induction x with
  | nil => exact Nat.one_pos
  | cons a x ih =>
    rw [value,List.length_cons,pow_succ]
    cases bit a <;> simp <;> omega

theorem num_high (n : ℕ) : n < 2^(num n).length := by simpa only [value_num] using value_lt (num n)

theorem num_short {n k : ℕ} (h : n < 2^k) : (num n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n=0 by omega,num_zero]
    exact le_rfl
  | succ k ih =>
    by_cases z : n=0
    · simp [z]
    rw [num_cons z,List.length_cons]
    rw [pow_succ] at h
    exact Nat.succ_le_succ (ih (by omega))

theorem num_len (n : ℕ) : (num n).length ≤ bits n := num_short (floor n)

theorem num_injective : Function.Injective num :=
  fun a b h => (value_num a).symm.trans ((congrArg value h).trans (value_num b))

def trim (x : Strip) := (x.reverse.dropWhile fun a => !(bit a)).reverse

theorem trim_cons (a : Bool) (x : Strip) :
    trim (sym a::x) = if trim x = [] ∧ a=false then [] else sym a::trim x := by
  unfold trim
  rw [List.reverse_cons,List.dropWhile_append]
  cases h : List.dropWhile (fun a => !bit a) x.reverse with
  | nil => cases a <;> simp
  | cons d l => simp

theorem trim_word {w : ℕ} (d : Word w) : trim (d.toList.map sym) = num d.read := by
  induction d with
  | nil => exact num_zero.symm
  | cons b t ih =>
    rw [Tape.toList,List.map_cons,trim_cons,ih,Word.read]
    have c : num (Word.read t)=[] ↔ (Word.read t)=0 := by
      rw [←num_zero,num_injective.eq_iff]
    simp only [c]
    split
    · rename_i h
      rw [h.1,h.2]
      exact num_zero.symm
    · rename_i h
      have ne : b.toNat+2*(Word.read t) ≠ 0 := by cases b <;> simp_all
      conv => rhs; rw [num_cons ne]
      have m : Word.low (b.toNat+2*(Word.read t)) = b := by cases b <;> simp [Word.low]
      rw [m,show (b.toNat+2*(Word.read t))/2=(Word.read t) by cases b <;> simp; omega]

def isZero : Option Symbol → Bool
  | some a => !bit a
  | none => false

def Prog.chop := Prog.loop isZero .pop
def Prog.trim := Prog.rev ▷ₛ .chop ▷ₛ .rev

theorem chop_spec (x : Strip) (s : Pile) :
    let t := x.dropWhile (fun a => !bit a)
    Fast .chop (x::s) (t::s) (2*x.length+1) ∧ t.length ≤ x.length := by
  induction x with
  | nil => exact ⟨Fast.stop (g:=isZero) (x:=[]) rfl s _,le_rfl⟩
  | cons a x ih =>
    dsimp only
    rw [List.dropWhile_cons,List.length_cons]
    by_cases z : (!bit a)=true
    · rw [ite_eq_left z]
      exact ⟨((Fast.pop a x s).more ih.1 z rfl).weaken (by omega),ih.2.trans (Nat.le_succ _)⟩
    · rw [ite_eq_right z]
      have e : isZero (a::x).head?=false := Bool.eq_false_iff.mpr z
      exact ⟨(Fast.stop (p:=.pop) (x:=a::x) e s).weaken (by omega),le_rfl⟩

theorem Fast.trim (x : Strip) (s : Pile) : Fast .trim (x::s) (BitStacks.trim x::s) (14*x.length+15) := by
  obtain ⟨q,h⟩ := chop_spec x.reverse s
  refine (rev x s ≫ₛ q ≫ₛ rev _ _).weaken ?_
  rw [List.length_reverse] at *
  omega

end ECDLP.BitStacks

