import Review.formal.GroupRAMSweep

/-! The conditional inversion primitive for the torsion-algebra calculation. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {A : RingCode ι} {F : ι → Extension}

def RingCode.optional (A : RingCode ι) (i : ι) : Option (A.R i) → Data
  | none => .n 0
  | some x => .pair (.n 1) (A.enc i x)

abbrev OptionalE (e : Env ι) (A : RingCode ι) (x : ∀ i, Option (A.R i)) :=
  Build e (fun i => A.optional i (x i))

abbrev Inverter (A : RingCode ι) := ∀ i, A.R i → List (A.R i) → Option (A.R i)

structure SolverE (e : Env ι) (A : RingCode ι) (s : Inverter A) : Prop where
  ring : RingPlan e A
  solve : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ {x : ∀ j, A.R (r j)} {J : ∀ j, List (A.R (r j))},
    ElemE d (A.atMap r) x → SeqE d (A.atMap r).enc J →
    OptionalE d (A.atMap r) (fun j => s (r j) (x j) (J j))

theorem SolverE.lift {s : Inverter A} (a : SolverE e A s) (w : Over e d r) :
    SolverE d (A.atMap r) (fun j => s (r j)) :=
  ⟨a.ring.lift w,fun v => a.solve (w.trans v)⟩

namespace RowsE
variable [∀ i, Algebra (F i).K (A.R i)]
  {ls : ∀ i, List (A.R i →ₗ[(F i).K] (F i).K)} (P : RowsE e F A ls)
include P

theorem lift (w : Over e d r) :
    RowsE d (fun j => F (r j)) (A.atMap r) (fun j => ls (r j)) where
  bank := P.bank.lift w
  arithmetic := P.arithmetic.lift w
  number := P.number.lift w
  length := w.poly P.length
  scale v := P.scale (w.trans v)
  read v := P.read (w.trans v)

theorem vanishes {x : ∀ i, A.R i} (a : ElemE e A x) :
    BoolE e (fun i => (ls i).all fun r => decide (r (x i)=0)) := by
  let p := fun i (k : Fin (ls i).length) => (ls i).get k (x i) = 0
  refine (BoolE.allFin P.number P.length.time p ?_).congr ?_
  · intro κ d r w k hk
    exact (P.bank.lift w).eq (P.read w _ hk (fun j => (k j).isLt) (a.over w)) (P.bank.lift w).zero
  · intro i
    rw [Bool.eq_iff_iff,decide_eq_true_eq,List.all_eq_true]
    constructor
    · intro u y hy
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
      exact decide_eq_true (u j)
    · exact fun u j => of_decide_eq_true (u _ (List.get_mem _ j))

theorem invert {V : ∀ i, List (A.R i × A.R i)} (v : SeqE e A.column V) :
    OptionalE e A (fun i =>
      let x := Trace.Gauss.sweep (ls i) (V i) (1,0)
      if (ls i).all (fun r => decide (r x.1=0)) then some x.2 else none) := by
  have t := P.sweep v (x:=fun _ => (1,0)) (P.arithmetic.one.pair P.arithmetic.zero)
  have z := P.vanishes t.left
  refine (Build.ite _ z.asTest ((NatE.lit e 1).pair t.right) (NatE.lit e 0)).congr ?_
  intro i
  dsimp only
  split <;> rfl

end RowsE

theorem gaussianSolver [∀ i, Algebra (F i).K (A.R i)] {I : ι → Type} [∀ i, Fintype (I i)]
    (b : ∀ i, Trace.Gauss.Frame (I i) (F i).K (A.R i)) (ls : ∀ i, List (I i))
    (p : RowsE e F A (fun i => (ls i).map (b i).row))
    (v : SeqE e A.enc (fun i => (ls i).map (b i).vec)) :
    SolverE e A (fun i => Trace.Gauss.solve (b i) (ls i)) := by
  refine ⟨p.arithmetic,?_⟩
  intro κ d r w x J h a
  exact (p.lift w).invert ((p.arithmetic.lift w).columns
    (fun j => (b (r j)).vec) (fun j => ls (r j)) (v.over w) h a)

end ECDLP.RAM
