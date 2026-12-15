import Review.formal.SharpDyadicValue
import Review.formal.GroupRAMAll

/-! The same binary grammar, with a test for the empty box before evaluation. -/
namespace SharpQuadraticSum.Dyadic
set_option autoImplicit false
open ECDLP ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM ECDLP.Numerics
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Numerics.Cost ECDLP.BoxSum
open ECDLP.BitStacks (binaryWord)

structure Query where
  d : ℕ
  t : ℕ
  p : Phi d
  a : Fin d → ℤ
  B : Fin d → ℤ

namespace Query

def data (q : Query) : Data :=
  .pair (.n q.d) (.pair (.n q.t) (.pair (matrixData encQ q.p.A)
    (.pair (vectorData encQ q.p.b) (.pair (encQ q.p.c)
      (.pair (vectorData encI q.a) (vectorData encI q.B))))))

def wire (q : Query) := binaryWord q.data
def length (q : Query) := q.wire.length + q.t + 2
def reply (half : Bool) (q : Query) := output half q.p q.a q.B q.t

theorem room (q : Query) : q.data.size ≤ q.length :=
  (binary_lower _).trans (by unfold length wire; omega)

theorem lower (q : Query) : q.d+1 ≤ q.length := by
  have z : q.d ≤ (vectorData encI q.a).size := by
    unfold vectorData table
    simpa only [List.length_ofFn] using
      pack_length (List.ofFn fun i => encI (q.a i))
  apply le_trans _ q.room
  simp only [data,Data.size_pair]
  omega

theorem enough (q : Query) : 2 ≤ q.length := Nat.le_add_left ..

def schedule := scale enough lower
def env : Env Query := ⟨schedule,data,⟨1,fun q => by rw [pow_one]; exact q.room⟩⟩

theorem small : SmallDim schedule d := ⟨1,fun _ => by rw [one_mul]; exact Nat.le_succ _⟩
theorem precision : Poly schedule t := by
  refine ⟨1,fun i => ?_⟩
  rw [pow_one]
  change i.t ≤ i.length
  unfold length
  omega

theorem hd : NatE env d := (Build.arg env).fst
theorem ht : NatE env t := (Build.arg env).snd.fst
theorem hp : PhaseE env p :=
  let u := (Build.arg env).snd.snd
  ⟨u.fst,u.snd.fst,u.snd.snd.fst⟩
theorem ha : ZVecE env a := (Build.arg env).snd.snd.snd.snd.snd.fst
theorem hb : ZVecE env B := (Build.arg env).snd.snd.snd.snd.snd.snd

theorem grid_bound : ∃ E : ℕ, ∀ i : Query, grid i.B i.t ≤ i.length^E := by
  obtain ⟨hn,_⟩ := inputCode hd small hb
  obtain ⟨_,pk⟩ := tileCode hd small (hn.add ht)
  exact (pk.add (precision.add (Bound.lit _ 2))).add (Bound.lit _ 1)

theorem prepared (half : Bool) : PhaseE env (fun i => adjust half i.p) := by
  refine ⟨?_,hp.lin,hp.scalar⟩
  apply MatE.generate hd hd small.poly small.poly
  intro κ f ρ w j k v z
  have a : RatE f (fun i => (ρ i).p.A (j i) (k i)) := (hp.mat.lift w).get j k v z
  cases half
  · exact (RatE.lit f 2).mul a
  · exact a

def positive (i : Query) : Prop := ∀ j, 0 < i.B j
instance : DecidablePred positive := fun i => inferInstanceAs (Decidable (∀ j, 0 < i.B j))

theorem test : BoolE env (fun i => decide (positive i)) := by
  apply BoolE.allFin hd small.poly.time (fun i j => 0 < i.B j)
  intro κ f ρ w j v
  exact (IntE.lit f 0).lt ((hb.lift w).get j v)

theorem compute (half : Bool) : Build env (fun i => BoxSum.answerData (reply half i)) := by
  refine Build.branch positive test ?_ ?_
  · have w := Over.restrict env positive
    refine (evaluateE reductionE (hd.lift w) (w.smallDim small) (ha.lift w) (hb.lift w)
      ((prepared half).lift w) (fun i => i.property) (ht.lift w) (w.poly precision)).congr ?_
    intro i
    exact congrArg BoxSum.answerData (ite_eq_left i.property).symm
  · have zero := RatE.lit (env.pull (Subtype.val : {i // ¬positive i} → Query)) 0
    refine (zero.pair zero).congr ?_
    intro i
    change BoxSum.answerData (0,0) = BoxSum.answerData (reply half i.val)
    have hn : ¬ ∀ j, 0 < i.val.B j := i.property
    unfold reply output
    rw [ite_eq_right hn]

end Query
end SharpQuadraticSum.Dyadic
