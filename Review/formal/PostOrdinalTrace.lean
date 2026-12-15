import Review.formal.PostSupport

/-!
# A direct statement of single-tape execution

The time is the number of successful applications of TM0.step. The
configuration sequence begins at TM0.init and halts just when the head
returns to the original cell with the required entire tape. Every head
location and every nonblank cell stays within the same fixed interval.
-/
namespace ECDLP.Post.Ordinal
set_option autoImplicit false
open Turing

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable {M : TM0.Machine Γ Λ} {x y : List Γ} {t S : ℕ}

def Trajectory (M : TM0.Machine Γ Λ) (x y : List Γ) (t S : ℕ) : Prop :=
  x.length ≤ S+1 ∧ y.length ≤ S+1 ∧ ListBlank.mk y ∈ TM0.eval M x ∧
  ∃ (c : ℕ → TM0.Cfg Γ Λ) (p : ℕ → ℤ),
    c 0 = TM0.init x ∧ p 0 = 0 ∧
    (∀ i < t, TM0.step M (c i) = some (c (i+1)) ∧
      p (i+1) = p i + match M (c i).q (c i).Tape.head with
        | some (_,.move .right) => 1
        | some (_,.move .left) => -1
        | _ => 0) ∧
    (∀ i ≤ t, 0 ≤ p i ∧ p i ≤ S ∧
      ∀ z : ℤ, p i + z < 0 ∨ (S:ℤ) < p i + z → (c i).Tape.nth z = default) ∧
    p t = 0 ∧ (c t).Tape = Tape.mk₁ y ∧ TM0.step M (c t) = none

private theorem consecutive {w u v : View Γ Λ} {i : ℕ}
    (a : observe M w i = some u) (b : observe M w (i+1) = some v) :
    TM0.step M u.2 = some v.2 ∧ v.1 = u.1 + shift M u.2 := by
  unfold observe at a b
  rw [Function.iterate_succ_apply',a,Option.bind_some,inspectStep] at b
  obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp b
  exact ⟨h,rfl⟩

theorem trajectory (h : Executes M x y t S) : ∃ r ≤ t, Trajectory M x y r S := by
  have result := h.result
  obtain ⟨hx,hy,q,path,halt⟩ := h
  obtain ⟨r,hr,last,all⟩ := path.timeline (inside_init hx)
  simp only [Int.natCast_zero] at last all
  let w : View Γ Λ := (0,TM0.init x)
  let s (i : ℕ) := (observe M w i).getD w
  have valid (i : ℕ) (hi : i ≤ r) : observe M w i = some (s i) ∧ Inside S (s i) := by
    obtain ⟨v,a,inside⟩ := all i hi
    have p : s i = v := by simp only [s,show observe M w i = some v from a,Option.getD_some]
    rw [p]
    exact ⟨a,inside⟩
  have done : s r = (0,⟨q,Tape.mk₁ y⟩) := Option.some.inj ((valid _ le_rfl).1.symm.trans last)
  refine ⟨r,hr,hx,hy,result,fun i => (s i).2,fun i => (s i).1,rfl,rfl,?_,?_,?_⟩
  · exact fun i hi => consecutive (valid i hi.le).1 (valid (i+1) hi).1
  · exact fun i hi => (valid i hi).2
  · dsimp only
    rw [done]
    exact ⟨rfl,rfl,halt⟩

#print axioms trajectory

end ECDLP.Post.Ordinal
