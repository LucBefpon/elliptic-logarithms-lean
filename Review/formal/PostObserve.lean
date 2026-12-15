import Review.formal.PostPath

/-!
# The deterministic sequence of configurations

The unadorned run is just iteration of Mathlib's TM0.step with failure
propagated. The observed run also records the signed head displacement
from the starting cell. Forgetting this coordinate gives the same run.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable {M : TM0.Machine Γ Λ} {i j k m n l S : ℕ}
variable {x y z : TM0.Cfg Γ Λ}

def actual (M : TM0.Machine Γ Λ) (x : TM0.Cfg Γ Λ) (n : ℕ) :=
  (fun s : Option (TM0.Cfg Γ Λ) => s.bind (TM0.step M))^[n] (some x)

def shift (M : TM0.Machine Γ Λ) (x : TM0.Cfg Γ Λ) : ℤ :=
  match M x.q x.Tape.head with
  | some (_,.move .right) => 1
  | some (_,.move .left) => -1
  | _ => 0

abbrev View (Γ Λ : Type) [Inhabited Γ] := ℤ × TM0.Cfg Γ Λ

def inspectStep (M : TM0.Machine Γ Λ) (p : View Γ Λ) : Option (View Γ Λ) :=
  (TM0.step M p.2).map (fun y => (p.1+shift M p.2,y))

def observe (M : TM0.Machine Γ Λ) (p : View Γ Λ) (n : ℕ) :=
  (fun s : Option (View Γ Λ) => s.bind (inspectStep M))^[n] (some p)

theorem forget (M : TM0.Machine Γ Λ) (p : View Γ Λ) (n : ℕ) :
    (observe M p n).map Prod.snd = actual M p.2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold observe actual at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'
      (fun s : Option (TM0.Cfg Γ Λ) => s.bind (TM0.step M)),←ih]
    cases e : (fun s : Option (View Γ Λ) => s.bind (inspectStep M))^[n] (some p) with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,Option.map_some,inspectStep]
      cases TM0.step M v.2 <;> rfl

theorem actual_end (h : actual M x n = some y) (z : TM0.step M y = none) :
    actual M x (n+1) = none := by
  unfold actual at *
  rw [Function.iterate_succ_apply',h]
  exact z

theorem actual_after (h : actual M x n = none) (e : n ≤ m) : actual M x m = none := by
  induction e with
  | refl => exact h
  | step _ ih =>
    unfold actual at *
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem Edge.inspectStep_eq (h : Edge M i x j y) :
    inspectStep M (i,x) = some ((j:ℤ),y) := by
  rw [inspectStep]
  simp only [h.step,Option.map_some]
  cases h <;> simp_all only [shift,Int.natCast_succ,Option.some.injEq,Prod.mk.injEq,
    and_true] <;> omega

theorem Edge.next (h : Edge M i x j y) (n : ℕ) :
    observe M (i,x) (n+1) = observe M (j,y) n := by
  unfold observe
  rw [Function.iterate_succ_apply]
  simp only [Option.bind_some,h.inspectStep_eq]


end ECDLP.Post

