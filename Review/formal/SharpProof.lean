import Review.formal.SharpStatement
import Review.formal.ProblemProof
import Review.formal.BoxMachine

/-! # Translation from the independent sum and its actual wire grammar -/
namespace SharpQuadraticSum
set_option autoImplicit false
open EllipticLogarithm ECDLP ECDLP.RAM ECDLP.BoxSum
open ECDLP.BitStacks (binaryWord)

theorem intCode (a : ℤ) : binaryWord (encI a) = integer a := by
  rw [encI,joined,integer,number,number]

theorem ratCode (a : ℚ) : binaryWord (encQ a) = rational a := by
  rw [encQ,joined,rational,intCode,number]

theorem vecCode {α : Type} {d : ℕ} (f : α → Data) (g : α → List Bool)
    (same : ∀ x, binaryWord (f x) = g x) (a : Fin d → α) :
    binaryWord (vectorData f a) = vec g a := by
  unfold vectorData table
  rw [show (fun i => f (a i)) = f ∘ a from rfl,←List.map_ofFn,vec]
  generalize List.ofFn a = l
  induction l with
  | nil => exact number 0
  | cons x l ih =>
    rw [List.map_cons,pack_cons,joined,same,ih,List.foldr_cons]

theorem matCode {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    binaryWord (matrixData encQ A) = vec (vec rational) A :=
  vecCode _ _ (vecCode _ _ ratCode) A

theorem requestCode (q : Request) :
    q.query = request q.t q.p.A q.p.b q.p.c q.lo q.B := by
  simp only [Request.query,Request.data,joined,number,matCode,vecCode _ _ ratCode,
    ratCode,vecCode _ _ intCode,request]

theorem replyCode (z : ℚ × ℚ) :
    response z = pair (rational z.1) (rational z.2) := by
  rw [response,BoxSum.answerData,joined,ratCode,ratCode]

theorem solution : statement := by
  obtain ⟨m,n,A,C,D,ok⟩ := quadratic_boxes
  refine ⟨m,n,Post.Ordinal.machine A,C,D,?_⟩
  intro d t P v c lo B symm pos
  have s : P.transpose = P := Matrix.ext (fun i j => symm j i)
  let q : Request := ⟨d,t,⟨P,s,v,c⟩,lo,B,pos⟩
  obtain ⟨z,steps,S,error,time,space,path,_⟩ := ok q
  rw [requestCode,replyCode] at path
  rw [requestCode] at time space
  exact ⟨z.1,z.2,steps,S,error,time,space,run_of_path path⟩

#print axioms solution

end SharpQuadraticSum
