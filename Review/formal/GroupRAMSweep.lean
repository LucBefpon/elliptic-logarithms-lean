import Review.formal.GroupRAMRows

/-!
The pivot search and each pass over the columns are first-order loops.
Every prefix keeps exactly the initial number of columns.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction

namespace Eliminate
variable {K T : Type} [Field K] [DecidableEq K] [CommRing T] [Algebra K T]

abbrev State (T : Type) := List (T × T) × (T × T)

def pass (s : State T) (r : T →ₗ[K] K) : State T :=
  match Trace.Gauss.pivot r s.1 with
  | none => s
  | some p => (s.1.map (Trace.Gauss.step r p),Trace.Gauss.step r p s.2)

theorem length (ls : List (T →ₗ[K] K)) (s : State T) :
    (ls.foldl pass s).1.length = s.1.length := by
  induction ls generalizing s with
  | nil => rfl
  | cons r ls ih =>
    rw [List.foldl_cons,ih]
    unfold pass
    split <;> simp

theorem result (ls : List (T →ₗ[K] K)) (s : State T) :
    (ls.foldl pass s).2 = Trace.Gauss.sweep ls s.1 s.2 := by
  induction ls generalizing s with
  | nil => rfl
  | cons r ls ih =>
    rw [List.foldl_cons,ih,Trace.Gauss.sweep]
    unfold pass
    cases Trace.Gauss.pivot r s.1 <;> rfl

end Eliminate

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {A : RingCode ι} {F : ι → Extension}

def RingCode.state (A : RingCode ι) (i : ι) (s : Eliminate.State (A.R i)) :=
  Data.pair (seqData (A.column i) s.1) (A.column i s.2)

abbrev StateE (e : Env ι) (A : RingCode ι) (x : ∀ i, Eliminate.State (A.R i)) :=
  Build e (fun i => A.state i (x i))

namespace RowsE
variable [∀ i, Algebra (F i).K (A.R i)]
  {ls : ∀ i, List (A.R i →ₗ[(F i).K] (F i).K)} (P : RowsE e F A ls)
include P

theorem pass (w : Over e d r) {k : κ → ℕ} (u : NatE d k)
    (valid : ∀ j, k j < (ls (r j)).length) {s : ∀ j, Eliminate.State (A.R (r j))}
    (b : StateE d (A.atMap r) s) :
    StateE d (A.atMap r) (fun j => Eliminate.pass (s j) ((ls (r j))[k j]'(valid j))) := by
  have V : SeqE d (A.atMap r).column (fun j => (s j).1) := b.fst
  have T : ColumnE d (A.atMap r) (fun j => (s j).2) := b.snd
  let row := fun j => (ls (r j))[k j]'(valid j)
  let test := fun j (p : A.R (r j) × A.R (r j)) => decide (row j p.1 ≠ 0)
  refine V.findCase test ?_ ?_ ?_
  · intro μ f g v x hx
    let B := P.bank.lift (w.trans v)
    have y := P.read (w.trans v) _ (u.lift v) (fun i => valid (g i)) hx.fst
    exact (B.eq y B.zero).not.congr (fun _ => (decide_not ..).symm)
  · intro μ f g v no
    exact (b.lift v).congr fun i => by
      have h : Trace.Gauss.pivot (row (g i)) (s (g i)).1 = none := no i
      simp only [Eliminate.pass,show (ls (r (g i)))[k (g i)]'(valid (g i))=row (g i) from rfl,h]
  · intro μ f g v p hp yes
    have a : ColumnE f (A.atMap (r ∘ g)) p := hp
    have tx := P.eliminate (w.trans v) (u.lift v) (fun i => valid (g i)) a (T.over v)
    have vs : SeqE f (A.atMap (r ∘ g)).column (fun i =>
        (s (g i)).1.map (Trace.Gauss.step (A:=A.R (r (g i))) (row (g i)) (p i))) := by
      refine (V.over v).map _ ?_
      intro τ h z m x hx
      exact P.eliminate ((w.trans v).trans m) ((u.lift v).lift m)
        (fun j => valid (g (z j))) (a.over m) hx
    exact (vs.pair tx).congr fun i => by
      have h : Trace.Gauss.pivot (row (g i)) (s (g i)).1=some (p i) := yes i
      dsimp only [row] at h
      simp only [Eliminate.pass,h]
      rfl

theorem sweep {V : ∀ i, List (A.R i × A.R i)} {x : ∀ i, A.R i × A.R i}
    (v : SeqE e A.column V) (a : ColumnE e A x) :
    ColumnE e A (fun i => Trace.Gauss.sweep (ls i) (V i) (x i)) := by
  let s := fun i k => ((ls i).take k).foldl Eliminate.pass (V i,x i)
  have y : StateE e A (fun i => s i (ls i).length) := by
    refine Build.steps P.number P.length.time (fun i k => A.state i (s i k))
      (v.pair a) ?_ ?_
    · intro κ d r w k _
      have p : Poly d.s (fun j => (s (r j) (k j)).1.length) :=
        (w.poly v.count).down fun _ => (Eliminate.length ..).le
      exact polyPair (SeqE.room (code:=(A.atMap r).column) p fun h t =>
        (P.arithmetic.lift (w.trans h)).columnRoom t)
          ((P.arithmetic.lift w).columnRoom (fun j => (s (r j) (k j)).2))
    · intro κ d r w k u valid b
      exact (P.pass w (s:=fun j => s (r j) (k j)) u valid b).congr fun j => by
        simp only [s,List.take_succ_eq_append_getElem (valid j),List.foldl_append,
          List.foldl_cons,List.foldl_nil]
        rfl
  have z : ColumnE e A (fun i => (s i (ls i).length).2) := y.snd
  exact z.congr fun i => by simp only [s,List.take_length,Eliminate.result]

end RowsE
end ECDLP.RAM
