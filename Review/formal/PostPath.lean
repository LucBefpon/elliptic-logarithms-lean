import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Time and visited cells in Mathlib's single-tape Post machine

The initial head is at position zero. An edge records exactly one
Mathlib transition, keeping its absolute head position as a ghost
coordinate. A path stays in the closed interval from zero to S.
A path of length at most t may stop before exhausting that allowance.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable {M : TM0.Machine Γ Λ} {i j k m n l S : ℕ}
variable {x y z : TM0.Cfg Γ Λ}

inductive Edge (M : TM0.Machine Γ Λ) : ℕ → TM0.Cfg Γ Λ → ℕ → TM0.Cfg Γ Λ → Prop where
  | left {q r : Λ} {T : Tape Γ} {i : ℕ} (h : M q T.head = some (r,.move .left)) :
    Edge M (i+1) ⟨q,T⟩ i ⟨r,T.move .left⟩
  | right {q r : Λ} {T : Tape Γ} {i : ℕ} (h : M q T.head = some (r,.move .right)) :
    Edge M i ⟨q,T⟩ (i+1) ⟨r,T.move .right⟩
  | write {q r : Λ} {T : Tape Γ} {i : ℕ} {a : Γ} (h : M q T.head = some (r,.write a)) :
    Edge M i ⟨q,T⟩ i ⟨r,T.write a⟩

theorem Edge.step (h : Edge M i x j y) : TM0.step M x = some y := by
  cases h <;> simp_all only [TM0.step,Option.map_some]

theorem Edge.unique (a : Edge M i x j y) (b : Edge M i x k z) : j=k ∧ y=z := by
  have e := a.step.symm.trans b.step
  refine ⟨?_,Option.some.inj e⟩
  cases a <;> cases b <;> first | rfl | simp_all

inductive Path (M : TM0.Machine Γ Λ) (S : ℕ) :
    ℕ → TM0.Cfg Γ Λ → ℕ → TM0.Cfg Γ Λ → ℕ → Prop where
  | done {i n : ℕ} {x : TM0.Cfg Γ Λ} (p : i ≤ S) : Path M S i x i x n
  | step {i j k n : ℕ} {x y z : TM0.Cfg Γ Λ} (p : i ≤ S) (a : Edge M i x j y) (b : Path M S j y k z n) :
    Path M S i x k z (n+1)

namespace Path

theorem start (h : Path M S i x j y n) : i ≤ S := by cases h <;> assumption

theorem last (h : Path M S i x j y n) : j ≤ S := by induction h <;> assumption

theorem one (a : Edge M i x j y) (p : i ≤ S) (q : j ≤ S) : Path M S i x j y 1 :=
  .step p a (.done q)

theorem grow (a : Path M S i x j y m) (h : m ≤ n) : Path M S i x j y n := by
  induction a generalizing n with
  | done p => exact .done p
  | step p e _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .step p e (ih (by omega))

theorem add (a : Path M S i x j y m) (b : Path M S j y k z n) :
    Path M S i x k z (m+n) := by
  induction a with
  | done _ => exact b.grow (Nat.le_add_left _ _)
  | step p e _ ih =>
    rw [Nat.succ_add]
    exact .step p e (ih b)

theorem reaches (a : Path M S i x j y n) : StateTransition.Reaches (TM0.step M) x y := by
  induction a with
  | done => exact .refl
  | step _ e _ ih => exact Relation.ReflTransGen.head e.step ih

end Path

def Executes (M : TM0.Machine Γ Λ) (input output : List Γ) (t S : ℕ) : Prop :=
  input.length ≤ S+1 ∧ output.length ≤ S+1 ∧
  ∃ q : Λ, Path M S 0 (TM0.init input) 0 ⟨q,Tape.mk₁ output⟩ t ∧
     TM0.step M ⟨q,Tape.mk₁ output⟩ = none

theorem Executes.result {a b : List Γ} (h : Executes M a b n S) :
    ListBlank.mk b ∈ TM0.eval M a := by
  obtain ⟨_,_,q,p,e⟩ := h
  have v := StateTransition.mem_eval.mpr ⟨p.reaches,e⟩
  have u := Part.mem_map (fun x : TM0.Cfg Γ Λ => x.Tape.right₀) v
  simpa only [TM0.eval,Tape.mk₁,Tape.mk₂,Tape.mk'_right₀] using u

end ECDLP.Post

