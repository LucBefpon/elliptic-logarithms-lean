import Review.formal.PostBinary
import Review.formal.BitOrientation

/-!
# Uniform compilation to one conventional single-tape TM0 machine
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {A : Machine} {q r : A.Q} {v : File A.k}

open ECDLP.Parameters ECDLP.Gauss.Growth ECDLP.RAM
open ECDLP.BitStacks (binaryWord wire sym)
variable {ι : Type} {σ : Env ι} {z : ι → Data}

theorem on_wires {x y : Data}
    (p : A.Realizes (wire x).reverse (wire y).reverse n N) :
    (binary A).Runs (binaryWord x) (binaryWord y) (n*cost N+finalCost N) (N+1) := by
  have u := simulate p
  rw [List.reverse_reverse,List.reverse_reverse] at u
  rw [Binary.Runs,binary_code,binary_code,BitStacks.binary_wire,BitStacks.binary_wire]
  exact u

theorem compile (v : Build σ z) :
    ∃ (T : Binary) (time span : ι → ℕ),
      Subexp σ.s time ∧ Poly σ.s (fun i => span i + 1) ∧
      ∀ i, T.Runs (binaryWord (σ.arg i)) (binaryWord (z i)) (time i) (span i) := by
  obtain ⟨T,t,m,u,w,l⟩ := BitStacks.oriented v
  have c : Poly σ.s (fun i => cost (m i)) :=
    ((Bound.lit _ 2).mul w).add (Bound.lit _ 6)
  have d : Poly σ.s (fun i => finalCost (m i)) :=
    ((Bound.lit _ 3).mul w).add (Bound.lit _ 5)
  exact ⟨binary T,fun i => t i*cost (m i)+finalCost (m i),fun i => m i+1,
    (u.mul c.time).add d.time,(w.add (Bound.lit _ 1)).add (Bound.lit _ 1),
    fun i => on_wires (l i)⟩

#print axioms compile


end ECDLP.Post

