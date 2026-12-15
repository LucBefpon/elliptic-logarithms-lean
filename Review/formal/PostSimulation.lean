import Review.formal.PostOutput

/-!
# The full execution on one tape
Each simulated instruction costs at most two scans. The output pass
takes at most three more, with a clean output starting at the boundary.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {A : Machine} {q r : A.Q} {v : File A.k}

variable {x y : Strip}

theorem steps (A : Machine) (x : Strip) (h : ∀ i, cells (A.run x i).2 ≤ N) (n : ℕ) :
    Walk A (N+1) (body (single A.input x)) 0 ⟨.ready,A.start⟩
      (body (A.run x n).2) 0 ⟨.ready,(A.run x n).1⟩ (n*cost N) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Travel.nil (Nat.zero_le _)
  | succ n ih =>
    have e : A.run x (n+1)=A.step (A.run x n) := Function.iterate_succ_apply' _ _ _
    rw [e,Nat.succ_mul]
    exact ih.thenDo (action A _ (h n))

theorem single_le (a : Fin k) (s : Strip) : s.length ≤ cells (single a s) := by
  have h := length_le (single a s) a
  simpa only [single,↓reduceIte] using h

theorem simulate (h : A.Realizes x y n N) :
    Executes (table A) (text A.input x.reverse) (text A.input y.reverse)
      (n*cost N+finalCost N) (N+1) := by
  have p : x.length ≤ N := (single_le A.input x).trans (h.2 0)
  obtain ⟨e,final⟩ := h.atTime
  have u := h.2 n
  rw [final] at u
  have v := (single_le _ _).trans u
  have z := steps A x h.2 n
  rw [final] at z
  have all := z.thenDo (finish _ _ v e)
  obtain ⟨T,a,t⟩ := all _ (literal A.input x)
  rw [a.unique (literal _ y)] at t
  refine ⟨?_,?_,⟨.done,(A.run x n).1⟩,t,?_⟩
  · simp only [text,List.length_cons,List.length_map,List.length_reverse]
    omega
  · simp only [text,List.length_cons,List.length_map,List.length_reverse]
    omega
  · rfl

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {M : TM0.Machine Γ Λ}

theorem Path.widen {c d : TM0.Cfg Γ Λ} (p : Path M m i c j d n) (e : m ≤ N) :
    Path M N i c j d n := by
  induction p with
  | done h => exact .done (h.trans e)
  | step h f _ ih => exact .step (h.trans e) f ih

theorem Executes.grow {a b : List Γ} (h : Executes M a b n m) (t : n ≤ l) (s : m ≤ N) :
    Executes M a b l N := by
  obtain ⟨i,j,q,p,z⟩ := h
  exact ⟨by omega,by omega,q,(p.grow t).widen s,z⟩


end ECDLP.Post

