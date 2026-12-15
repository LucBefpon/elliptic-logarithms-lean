import Review.formal.SharpDyadicProgram

/-! The actual time and cell bounds of the two fixed-convention machines. -/
namespace SharpQuadraticSum
set_option autoImplicit false
open EllipticLogarithm ECDLP ECDLP.RAM ECDLP.BoxSum
open ECDLP.Post.Ordinal ECDLP.BitStacks Turing
open _root_.SharpQuadraticSum.Dyadic

theorem wireCode (q : Query) :
    q.wire = request q.t q.p.A q.p.b q.p.c q.a q.B := by
  simp only [Query.wire,Query.data,joined,number,matCode,vecCode _ _ ratCode,
    ratCode,vecCode _ _ intCode,request]

theorem dyadic_solution (half : Bool) : dyadicStatement half := by
  obtain ⟨T,t,S,time,space,h⟩ := Post.compile (Query.compute half)
  obtain ⟨C,cost⟩ := to_polynomial Query.enough Query.lower time
  obtain ⟨D,span⟩ := space
  obtain ⟨E,den⟩ := Query.grid_bound
  obtain ⟨m,n,M,e⟩ := tabulate T
  refine ⟨m,n,machine M,C,D,E,?_⟩
  intro d u A v c a B symm
  let p : Numerics.Phi d := ⟨A,Matrix.ext (fun i j => symm j i),v,c⟩
  let q : Query := ⟨d,u,p,a,B⟩
  let z := q.reply half
  obtain ⟨k,b,path⟩ := trajectory (e (h q))
  have width : S q+1 ≤ q.length^D := span q
  have steps : k ≤ q.length^(C*(d+1)) := b.trans (cost q)
  have grid : Dyadic.grid B u ≤ q.length^E := den q
  have length : q.length = (request u A v c a B).length + u + 2 := by
    rw [Query.length,wireCode]
  rw [length] at width steps grid
  have r : run (machine M) q.wire (response z) k (S q) := run_of_path path
  rw [wireCode,replyCode] at r
  obtain ⟨s,w,hs,hw⟩ := Dyadic.form half p a B u
  exact ⟨z.1,z.2,k,S q,Dyadic.grid B u,s,w,hs,hw,grid,
    Dyadic.accuracy half p a B u,steps,width,r⟩

theorem Dyadic.solution : SharpQuadraticSum.Dyadic.statement := dyadic_solution

#print axioms Dyadic.solution
end SharpQuadraticSum
