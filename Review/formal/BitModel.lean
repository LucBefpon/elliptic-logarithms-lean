import Review.formal.GroupBitRAM
import Review.formal.RAMNat
import Mathlib.Data.Fintype.Pi

/-!
# A machine with stacks over a fixed five-bit alphabet

Individual operations inspect at most one symbol, write one symbol, or
change the naming of the accessible stacks. A saved stack is inaccessible
while a block below it runs. The last two controls are a finite table
lookup and a test at the head of a loop. An iteration must return the
same number of stacks. Every symbol and stack bottom counts as one cell.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth

abbrev Symbol := Row
abbrev Strip := List Symbol
abbrev Pile := List Strip

def sym (b : Bool) : Symbol := fun _ => b
def bit (a : Symbol) := a .a

def mass : Pile → ℕ
  | [] => 0
  | a::t => a.length+1+mass t

@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (x : Strip) (s : Pile) : mass (x::s) = x.length+1+mass s := rfl

inductive Prog where
  | skip
  | start
  | finish
  | put (a : Symbol)
  | pop
  | swap
  | under (p : Prog)
  | seq (p q : Prog)
  | peek (f : Option Symbol → Prog)
  | loop (g : Option Symbol → Bool) (p : Prog)

infixr:68 " ▷ₛ " => Prog.seq

inductive Trace : Prog → Pile → Pile → ℕ → ℕ → Prop where
  | skip (s) : Trace .skip s s 1 (mass s)
  | start (s) : Trace .start s ([]::s) 1 (mass ([]::s))
  | finish (s) : Trace .finish ([]::s) s 1 (mass ([]::s))
  | put (a x s) : Trace (.put a) (x::s) ((a::x)::s) 1 (mass ((a::x)::s))
  | pop (a x s) : Trace .pop ((a::x)::s) (x::s) 1 (mass ((a::x)::s))
  | swap (x y s) : Trace .swap (x::y::s) (y::x::s) 1 (mass (x::y::s))
  | under {p s t i m} (x : Strip) (h : Trace p s t i m) :
      Trace (.under p) (x::s) (x::t) (i+1) (x.length+1+m)
  | seq {p q s t u i j m n} (h : Trace p s t i m) (v : Trace q t u j n) :
      Trace (p ▷ₛ q) s u (i+j+1) (max m n)
  | peek {f : Option Symbol → Prog} {x : Strip} {s t i m}
      (h : Trace (f x.head?) (x::s) t i m) : Trace (.peek f) (x::s) t (i+1) m
  | stop {g : Option Symbol → Bool} {p} {x : Strip} {s}
      (h : g x.head? = false) : Trace (.loop g p) (x::s) (x::s) 1 (mass (x::s))
  | more {g : Option Symbol → Bool} {p} {x : Strip} {s t u i j m n}
      (h : g x.head? = true) (v : Trace p (x::s) t i m) (same : t.length = s.length+1)
      (w : Trace (.loop g p) t u j n) : Trace (.loop g p) (x::s) u (i+j+1) (max m n)

variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}

theorem Trace.sizes (h : Trace p s t i m) :
    mass s ≤ m ∧ mass t ≤ m ∧ m ≤ mass s+i := by
  induction h <;> (try simp only [mass_cons,List.length_nil,List.length_cons] at *) <;> omega

theorem Trace.unique (h : Trace p s t i m) (w : Trace p s u j n) :
    t = u ∧ i = j ∧ m = n := by
  induction h generalizing u j n with
  | seq _ _ ih iv =>
    cases w with
    | seq a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih a
      obtain ⟨rfl,rfl,rfl⟩ := iv b
      exact ⟨rfl,rfl,rfl⟩
  | under _ _ ih =>
    cases w with
    | under _ a =>
      obtain ⟨rfl,rfl,rfl⟩ := ih a
      exact ⟨rfl,rfl,rfl⟩
  | peek _ ih =>
    cases w with
    | peek a =>
      obtain ⟨rfl,rfl,rfl⟩ := ih a
      exact ⟨rfl,rfl,rfl⟩
  | stop h =>
    cases w with
    | stop => exact ⟨rfl,rfl,rfl⟩
    | more e => simp [h] at e
  | more h _ _ _ ih iv =>
    cases w with
    | stop e => simp [h] at e
    | more _ a _ b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih a
      obtain ⟨rfl,rfl,rfl⟩ := iv b
      exact ⟨rfl,rfl,rfl⟩
  | _ => cases w; exact ⟨rfl,rfl,rfl⟩

def Runs (p : Prog) (s t : Pile) (i m : ℕ) : Prop :=
  ∃ a b, Trace p s t a b ∧ a ≤ i ∧ b ≤ m

def Fast (p : Prog) (s t : Pile) (i : ℕ) : Prop :=
  ∃ a b, Trace p s t a b ∧ a ≤ i

theorem Fast.space (h : Fast p s t i) : Runs p s t i (mass s+i) := by
  obtain ⟨a,b,v,q⟩ := h
  exact ⟨a,b,v,q,v.sizes.2.2.trans (Nat.add_le_add_left q _)⟩

theorem Runs.weaken (h : Runs p s t i m) (a : i ≤ j) (b : m ≤ n) : Runs p s t j n := by
  obtain ⟨u,v,x,y,z⟩ := h
  exact ⟨u,v,x,y.trans a,z.trans b⟩

theorem Fast.weaken (h : Fast p s t i) (a : i ≤ j) : Fast p s t j := by
  obtain ⟨u,v,x,y⟩ := h
  exact ⟨u,v,x,y.trans a⟩

end ECDLP.BitStacks

