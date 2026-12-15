import Review.formal.PostSupport

/-!
# Exact halting time and space along the actual computation
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable {M : TM0.Machine Γ Λ} {i j k m n l S : ℕ}
variable {x y z : TM0.Cfg Γ Λ}
variable {a b : List Γ}

def Exact (M : TM0.Machine Γ Λ) (a b : List Γ) (r S : ℕ) : Prop :=
  (∃ q, actual M (TM0.init a) r = some ⟨q,Tape.mk₁ b⟩ ∧
         TM0.step M ⟨q,Tape.mk₁ b⟩ = none ∧
         observe M (0,TM0.init a) r = some (0,⟨q,Tape.mk₁ b⟩)) ∧
  (∀ t, actual M (TM0.init a) t = none ↔ r < t) ∧
  (∀ t ≤ r, ∃ p, observe M (0,TM0.init a) t = some p ∧
    actual M (TM0.init a) t = some p.2 ∧ Inside S p)

theorem Exact.unique {S' : ℕ} {b' : List Γ} (a₁ : Exact M a b n S) (a₂ : Exact M a b' m S') :
    n=m := by
  have p := (a₁.2.1 (n+1)).mpr (Nat.lt_succ_self _)
  have q := (a₂.2.1 (m+1)).mpr (Nat.lt_succ_self _)
  have u := (a₂.2.1 _).mp p
  have v := (a₁.2.1 _).mp q
  omega

theorem Executes.clock (h : Executes M a b n S) : ∃ r ≤ n, Exact M a b r S := by
  obtain ⟨input,_,q,p,halt⟩ := h
  obtain ⟨r,e,z,w⟩ := p.timeline (inside_init input)
  simp only [Int.natCast_zero] at z w
  have v : actual M (TM0.init a) r = some ⟨q,Tape.mk₁ b⟩ := by
    rw [←forget M (0,TM0.init a) r,z]
    rfl
  have u (t : ℕ) (ht : t ≤ r) : ∃ y, observe M (0,TM0.init a) t = some y ∧
      actual M (TM0.init a) t=some y.2 ∧ Inside S y := by
    obtain ⟨y,o,i⟩ := w t ht
    refine ⟨y,o,?_,i⟩
    rw [←forget M (0,TM0.init a) t,o]
    rfl
  refine ⟨r,e,⟨q,v,halt,z⟩,?_,u⟩
  intro t
  constructor
  · intro f
    by_contra! a
    obtain ⟨_,_,g,_⟩ := u t a
    rw [f] at g
    contradiction
  exact fun lt => actual_after (actual_end v halt) lt


end ECDLP.Post

