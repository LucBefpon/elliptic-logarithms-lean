import Mathlib.Data.Nat.Basic
import Std
set_option autoImplicit false

/-!
Fixed-width little-endian bit strings. The only operations on digits in
a cell are Boolean operations. The numerical interpretation and the
conversion from a natural number are used in proofs and input encoding.
-/
namespace ECDLP.GroupReduction.BitMachine

inductive Tape (α : Type) : ℕ → Type
  | nil : Tape α 0
  | cons {n : ℕ} (bit : α) (tail : Tape α n) : Tape α (n+1)
  deriving Repr, DecidableEq

namespace Tape
variable {A B C : Type} {w : ℕ}

def map (f : A → B) : {w : ℕ} → Tape A w → Tape B w
  | _, .nil => .nil
  | _, .cons a x => .cons (f a) (map f x)

def toList : {w : ℕ} → Tape A w → List A
  | _, .nil => []
  | _, .cons a x => a :: x.toList

@[simp] theorem length (x : Tape A w) : x.toList.length = w := by
  induction x <;> simp_all [toList]

@[simp] theorem list_map (x : Tape A w) (f : A → B) :
    (x.map f).toList = x.toList.map f := by
  induction x <;> simp_all [map,toList]

theorem ext {x y : Tape A w} (e : x.toList = y.toList) : x=y := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      simp only [toList,List.cons.injEq] at e
      exact congrArg₂ Tape.cons e.1 (ih e.2)

theorem map_map (x : Tape A w) (f : A → B) (g : B → C) :
    (x.map f).map g = x.map (fun a => g (f a)) := by
  apply ext
  simp [Function.comp_def]

def fill (a : A) : (w : ℕ) → Tape A w
  | 0 => .nil
  | w+1 => .cons a (fill a w)

end Tape

abbrev Word := Tape Bool

namespace Word

def read : {w : ℕ} → Word w → ℕ
  | _, .nil => 0
  | _, .cons a x => a.toNat + 2*read x

def low (x : ℕ) := decide (x%2=1)

theorem low_val (x : ℕ) : (low x).toNat = x%2 := by
  unfold low
  by_cases e : x%2=1
  · rw [decide_eq_true e,e]; rfl
  · rw [decide_eq_false e,show x%2=0 by omega]; rfl

def digits : (w : ℕ) → ℕ → Word w
  | 0, _ => .nil
  | w+1, x => .cons (low x) (digits w (x/2))

variable {w x : ℕ}

theorem read_lt (a : Word w) : read a < 2^w := by
  induction a with
  | nil => decide
  | cons a x ih => rw [read,Nat.pow_succ]; cases a <;> simp <;> omega

theorem read_digits (lt : x < 2^w) : read (digits w x) = x := by
  induction w generalizing x with
  | zero => rw [digits,read]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at lt
    rw [digits,read,low_val,ih (by omega)]
    omega

@[simp] theorem read_fill (w : ℕ) : read (Tape.fill false w) = 0 := by
  induction w <;> simp_all [Tape.fill,read]

theorem injective {a b : Word w} (e : read a = read b) : a=b := by
  induction a with
  | nil => cases b; rfl
  | cons x a ih =>
    cases b with
    | cons y b =>
      rw [read,read] at e
      have bit : x=y := by cases x <;> cases y <;> simp at e ⊢ <;> omega
      rw [bit] at e
      exact congrArg₂ Tape.cons bit (ih (by omega))

end Word

inductive Gate where
  | add | sub | shift | copy | select | clear | complement | any
  deriving Repr, DecidableEq

structure Result (w : ℕ) where
  word : Word w
  flag : Bool
  deriving Repr

namespace Gate

/-- The first Boolean output is written. The second enters the next cell. -/
def cell : Gate → Bool → Bool → Bool → Bool × Bool
  | .add,c,x,y => (xor (xor x y) c, (x && y) || (x && c) || (y && c))
  | .sub,c,x,y => (xor (xor x y) c, (!x && y) || (!x && c) || (y && c))
  | .shift,c,x,_ => (c,x)
  | .copy,c,x,_ => (x,c)
  | .select,c,x,y => (if c then x else y,c)
  | .clear,c,_,_ => (false,c)
  | .complement,c,x,_ => (xor x c,c)
  | .any,c,x,_ => (x,x || c)

def run (g : Gate) : {w : ℕ} → Bool → Word w → Word w → Result w
  | _, c, .nil, .nil => ⟨.nil,c⟩
  | _, c, .cons a x, .cons b y =>
    let p := g.cell c a b
    let z := g.run p.2 x y
    ⟨.cons p.1 z.word,z.flag⟩

theorem add_cell (c x y : Bool) :
    (add.cell c x y).1.toNat + 2*(add.cell c x y).2.toNat =
      x.toNat+y.toNat+c.toNat := by
  cases c <;> cases x <;> cases y <;> decide

theorem sub_cell (c x y : Bool) :
    x.toNat + 2*(sub.cell c x y).2.toNat =
      (sub.cell c x y).1.toNat + y.toNat + c.toNat := by
  cases c <;> cases x <;> cases y <;> decide

end Gate

end ECDLP.GroupReduction.BitMachine

