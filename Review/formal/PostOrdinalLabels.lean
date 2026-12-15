import Review.formal.PostBinary
import Mathlib.Logic.Equiv.Fintype

/-!
# Numbering the alphabet and states

We reserve letters 0, 1, 2, 3 for blank, boundary, false, true. State
zero is initial. Both numberings are bijections. In particular no extra
symbols occur in the encoded inputs or outputs.
-/
namespace ECDLP.Post.Ordinal
set_option autoImplicit false
open Turing

abbrev Letter (m : ℕ) := Fin (m+4)
abbrev State (n : ℕ) := Fin (n+1)

def boundary (m : ℕ) : Letter m := ⟨1,by omega⟩
def digit (m : ℕ) : Bool → Letter m
  | false => ⟨2,by omega⟩
  | true => ⟨3,by omega⟩

def word (m : ℕ) (x : List Bool) : List (Letter m) := boundary m :: x.map (digit m)

private def named (B : Binary) : Option (Option Bool) → B.Γ
  | none => default
  | some none => B.boundary
  | some (some b) => B.digit b

private theorem named_inj (B : Binary) : Function.Injective (named B) := by
  rintro (_ | (_ | a)) (_ | (_ | b)) h
  · rfl
  · exact False.elim (B.boundary_nonblank h.symm)
  · exact False.elim (B.nonblank _ h.symm)
  · exact False.elim (B.boundary_nonblank h)
  · rfl
  · exact False.elim (B.distinct _ h.symm)
  · exact False.elim (B.nonblank _ h)
  · exact False.elim (B.distinct _ h)
  · exact congrArg (fun x => some (some x)) (B.inj h)

private def number (m : ℕ) : Option (Option Bool) → Letter m
  | none => 0
  | some none => boundary m
  | some (some b) => digit m b

private theorem number_inj (m : ℕ) : Function.Injective (number m) := by
  rintro (_ | (_ | (_ | _))) (_ | (_ | (_ | _))) h <;>
    first | rfl | exact absurd (congrArg Fin.val h) (by simp [number,digit,boundary])

theorem letters (B : Binary) : ∃ (m : ℕ) (e : B.Γ ≃ Letter m),
    e default = default ∧ e B.boundary = boundary m ∧ ∀ b, e (B.digit b) = digit m b := by
  let _ := Fintype.ofFinite B.Γ
  have four : 4 ≤ Fintype.card B.Γ := by
    simpa using Fintype.card_le_of_injective (named B) (named_inj B)
  let m := Fintype.card B.Γ - 4
  let e : B.Γ ≃ Letter m := Fintype.equivFinOfCardEq (Nat.sub_add_cancel four).symm
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair (e ∘ named B) (number m)
    (e.injective.comp (named_inj B)) (number_inj m)
  exact ⟨m,e.trans σ,h none,h (some none),fun b => h (some (some b))⟩

theorem states (B : Binary) : ∃ (n : ℕ) (e : B.Λ ≃ State n), e default = default := by
  let _ := Fintype.ofFinite B.Λ
  let n := Fintype.card B.Λ - 1
  let e : B.Λ ≃ State n :=
    Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm
  exact ⟨n,e.trans (Equiv.swap (e default) 0),Equiv.swap_apply_left _ _⟩

theorem word_length (m : ℕ) (x : List Bool) : (word m x).length = x.length+1 := by
  simp [word]

end ECDLP.Post.Ordinal
