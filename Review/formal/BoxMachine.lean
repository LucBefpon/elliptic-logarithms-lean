import Review.formal.BoxExecution
import Review.formal.GaussRAMReduction
import Review.formal.PostOrdinal

/-!
# Arbitrary-precision sharp quadratic sums on a single finite table

All entries of the quadratic table are rational. No promise of bounded
denominators or definiteness is used. The error is in the complex norm.
The exponent is linear in dimension for time and constant for space.
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM ECDLP.Numerics
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Numerics.Cost
open Finset Matrix
open scoped Matrix

open ECDLP.Post.Ordinal ECDLP.BitStacks Turing

theorem quadratic_boxes :
    ∃ (m n : ℕ) (A : Table m n) (C D : ℕ), ∀ q : Request,
      let x := word m q.query
      let L := q.query.length + q.t + 2
      ∃ (z : ℚ × ℚ) (t S : ℕ),
        ‖(∑ y ∈ Poisson.box q.lo q.B, q.p.twist y) - value z‖ ≤ 1/(2:ℝ)^q.t ∧
        t ≤ L^(C*(q.d+1)) ∧ S+1 ≤ L^D ∧
        Trajectory (machine A) x (word m (response z)) t S ∧
        (∀ w, ListBlank.mk (word m (response w)) ∈ TM0.eval (machine A) x ↔ w=z) ∧
        ∃ c, simulate A x t S = some c ∧ c.head = 0 ∧
          c.tape = display S (word m (response z)) ∧ read A c = none := by
  obtain ⟨T,t,S,time,space,h⟩ := Post.compile (Request.compute reductionE)
  obtain ⟨C,D,u⟩ := resources time space
  obtain ⟨m,n,A,a⟩ := tabulate T
  refine ⟨m,n,A,C,D,fun q => ?_⟩
  obtain ⟨r,b,p⟩ := trajectory (a (h q))
  refine ⟨respond q,r,S q,verified q.p q.lo q.B q.t q.positive,
    b.trans (u q).1,(u q).2,p,?_,on_array p⟩
  intro z
  constructor
  · intro e
    exact response_inj (word_injective m (Part.mem_unique e p.2.2.1))
  · rintro rfl
    exact p.2.2.1

#print axioms quadratic_boxes
#print axioms Request.query_inj
#print axioms response_inj

end ECDLP.BoxSum

