import Review.formal.PostSimulation

/-!
# Binary interface of a single-tape machine

The start mark, the two input letters and the blank are distinct.
Equality of tapes modulo trailing blanks still implies equality of
binary strings, even if the last digit is zero.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {A : Machine} {q r : A.Q} {v : File A.k}


structure Binary where
  Γ : Type
  Λ : Type
  blank : Inhabited Γ
  start : Inhabited Λ
  letters : Finite Γ
  states : Finite Λ
  M : TM0.Machine Γ Λ
  boundary : Γ
  digit : Bool → Γ
  inj : Function.Injective digit
  nonblank : ∀ b, digit b ≠ blank.default
  distinct : ∀ b, digit b ≠ boundary
  boundary_nonblank : boundary ≠ blank.default

attribute [instance] Binary.blank Binary.start Binary.letters Binary.states

namespace Binary

variable (B : Binary)

def code (s : List Bool) := B.boundary :: s.map B.digit

theorem length (s : List Bool) : (B.code s).length=s.length+1 := by simp [code]

theorem nth (s : List Bool) (i : ℕ) :
    (ListBlank.mk (B.code s)).nth (i+1)=(s[i]?.map B.digit).getD B.blank.default := by
  rw [ListBlank.nth_mk,←List.getD_default_eq_getI,List.getD_eq_getElem?_getD,
    code,List.getElem?_cons_succ,List.getElem?_map]

theorem injective : Function.Injective (fun s => ListBlank.mk (B.code s)) := by
  intro x y h
  apply List.ext_getElem?
  intro i
  have u := congrArg (fun t => ListBlank.nth t (i+1)) h
  simp only [nth] at u
  cases p : x[i]? <;> cases q : y[i]? <;>
    simp only [p,q,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] at u
  · rfl
  · exact False.elim (B.nonblank _ u.symm)
  · exact False.elim (B.nonblank _ u)
  · exact congrArg some (B.inj u)

def Runs (s z : List Bool) (t S : ℕ) := Executes B.M (B.code s) (B.code z) t S

theorem Runs.evaluates {B : Binary} {s z : List Bool} {t S : ℕ}
    (h : B.Runs s z t S) : ListBlank.mk (B.code z) ∈ TM0.eval B.M (B.code s) :=
  Executes.result h

theorem Runs.unique {B : Binary} {s z z' : List Bool} {t S : ℕ}
    (h : B.Runs s z t S) (q : ListBlank.mk (B.code z') ∈ TM0.eval B.M (B.code s)) :
    z=z' :=
  B.injective (Part.mem_unique h.evaluates q)

end Binary

def binary (A : Machine) : Binary where
  Γ := Letter A.k
  Λ := State A
  blank := inferInstance
  start := inferInstance
  letters := alphabet _
  states := inferInstance
  M := table A
  boundary := mark
  digit b := one A.input (BitStacks.sym b)
  inj := by
    intro a b h
    have p := congrArg (fun l : Letter A.k => l.2 A.input) h
    simp only [one,Function.update_self,Option.some.injEq] at p
    exact congrArg BitStacks.bit p
  nonblank := by
    intro b h
    have p := congrArg (fun l : Letter A.k => l.2 A.input) h
    change Function.update vacant A.input (some (BitStacks.sym b)) A.input=none at p
    rw [Function.update_self] at p
    contradiction
  distinct := fun b h => Bool.noConfusion (congrArg Prod.fst h)
  boundary_nonblank := fun h => Bool.noConfusion (congrArg Prod.fst h)

theorem binary_code (A : Machine) (s : List Bool) :
    (binary A).code s = text A.input (s.map BitStacks.sym) := by
  rw [text,List.map_map]
  rfl


end ECDLP.Post

