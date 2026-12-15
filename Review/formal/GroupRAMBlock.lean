import Review.formal.GroupRAMRing

/-! Uniform power-basis ring operations, without irreducibility. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace

namespace BlockPlan
variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {A : RingCode ι} {n : ι → ℕ} {c : ∀ i, Vector (A.R i) (n i+1)}
    {x y : ∀ i, Block (c i)} {a : ∀ i, A.R i}

def prev {n : ℕ} (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1,by omega⟩

theorem shift_formula {R : Type} [CommRing R] {n : ℕ} {c : Vector R (n+1)}
    (x : Block c) (i : Fin (n+1)) :
    (if i.val=0 then 0 else x.get (prev i)) + x.get (Fin.last n)*c[i.val] =
      x.shift.get i := by
  cases i using Fin.cases
  · simp
  · rename_i j
    have h : prev j.succ=j.castSucc := by ext; simp [prev]
    simp [h]

def partialHorner {R : Type} [CommRing R] {n : ℕ} {c : Vector R (n+1)}
    (x y : Block c) (k : ℕ) : Block c :=
  ((List.finRange (n+1)).drop (n+1-k)).foldr (fun i z => x.get i • y + Block.shift z) 0

theorem partialHorner_start {R : Type} [CommRing R] {n : ℕ} {c : Vector R (n+1)}
    (x y : Block c) : partialHorner x y 0=0 := by
  simp only [partialHorner,Nat.sub_zero,List.drop_eq_nil_of_le
    (show (List.finRange (n+1)).length ≤ n+1 by rw [List.length_finRange]),
    List.foldr_nil]

theorem partialHorner_end {R : Type} [CommRing R] {n : ℕ} {c : Vector R (n+1)}
    (x y : Block c) : partialHorner x y (n+1) = x*y := by
  rw [partialHorner,Nat.sub_self,List.drop_zero]
  rfl

def revIdx {k n : ℕ} (h : k<n+1) : Fin (n+1) := ⟨n-k,by omega⟩

theorem partialHorner_step {R : Type} [CommRing R] {n k : ℕ} {c : Vector R (n+1)}
    (x y : Block c) (h : k<n+1) :
    x.get (revIdx h) • y + Block.shift (partialHorner x y k) = partialHorner x y (k+1) := by
  have a : n-k<(List.finRange (n+1)).length := by rw [List.length_finRange]; omega
  unfold partialHorner
  rw [show n+1-(k+1)=n-k by omega,List.drop_eq_getElem_cons a,List.foldr_cons,
    List.getElem_finRange,show n-k+1=n+1-k by omega]
  rfl

theorem getOver (u : ElemE e (A.block c) x) (w : Over e d r)
    (a : ∀ j, Fin (n (r j)+1)) (h : NatE d (fun j => (a j).val)) :
    ElemE d (A.atMap r) (fun j => (x (r j)).get (a j)) :=
  get (A:=A.atMap r) (n:=fun j => n (r j)+0) (c:=fun j => c (r j))
    (x:=fun j => x (r j)) (u.over w) a h

variable (B : BlockPlan e A c)
include B

theorem zero : ElemE e (A.block c) (fun _ => 0) := by
  apply B.ofGet
  intro κ d r w a ha
  exact (B.base.zero.over w).change fun _ => (Block.get_zero _).symm

theorem single (a : ∀ i, Fin (n i+1)) (h : NatE e (fun i => (a i).val))
    {z : ∀ i, A.R i} (v : ElemE e A z) :
    ElemE e (A.block c) (fun i => Block.single (a i) (z i)) := by
  apply B.ofGet
  intro κ d r w b hb
  refine (ElemE.ite (fun j => (a (r j)).val = (b j).val)
    (NatE.eq (h.lift w) hb) (v.over w) (B.base.zero.over w)).change ?_
  intro j
  simp only [Block.get_single,Fin.ext_iff]

theorem one : ElemE e (A.block c) (fun _ => 1) :=
  B.single (fun _ => 0) (NatE.lit e 0) B.base.one

theorem add (u : ElemE e (A.block c) x) (v : ElemE e (A.block c) y) :
    ElemE e (A.block c) (fun i => x i+y i) := by
  apply B.ofGet
  intro κ d r w a ha
  exact (B.base.plus w (getOver u w a ha) (getOver v w a ha)).change
    fun _ => (Block.get_add ..).symm

theorem neg (u : ElemE e (A.block c) x) : ElemE e (A.block c) (fun i => -x i) := by
  apply B.ofGet
  intro κ d r w a ha
  exact (B.base.negative w (getOver u w a ha)).change fun _ => (Block.get_neg ..).symm

theorem smul (h : ElemE e A a) (u : ElemE e (A.block c) x) :
    ElemE e (A.block c) (fun i => a i • x i) := by
  apply B.ofGet
  intro κ d r w b hb
  refine (B.base.times w (h.over w) (getOver u w b hb)).change ?_
  intro j
  rw [Block.get_smul,smul_eq_mul]

theorem shift (u : ElemE e (A.block c) x) :
    ElemE e (A.block c) (fun i => (x i).shift) := by
  have last : NatE e (fun i => n i) :=
    (B.degree.sub (NatE.lit _ 1)).congr fun _ => Nat.add_sub_cancel ..
  have top := get u (fun i => Fin.last (n i)) last
  apply B.ofGet
  intro κ d r w a ha
  have q := (B.lift w).coeff a ha
  have old := getOver u w (fun j => prev (a j)) (ha.sub (NatE.lit _ 1))
  have before := ElemE.ite (fun j => (a j).val = 0) (ha.eq (NatE.lit _ 0))
    (B.base.zero.over w) old
  exact ((B.base.lift w).add before (B.base.times w (top.over w) q)).change
    fun _ => shift_formula _ _

theorem root : ElemE e (A.block c) (fun i => Block.root (c i)) := B.shift B.one

theorem mul (u : ElemE e (A.block c) x) (v : ElemE e (A.block c) y) :
    ElemE e (A.block c) (fun i => x i*y i) := by
  let s := fun i k => (A.block c).enc i (partialHorner (x i) (y i) k)
  let deg := fun i => n i+1
  have size : ShortStates e deg s :=
    (B.lift (Over.pull e (row (n:=deg)))).room (fun j => partialHorner (x j.1) (y j.1) (col j))
  have z : ElemE e (A.block c) (fun i => partialHorner (x i) (y i) 0) :=
    B.zero.change fun _ => (partialHorner_start ..).symm
  refine (Build.fold B.degree B.length.time s z size ?_).congr ?_
  · let w := visit_over B.degree size
    have old : ElemE (visit B.degree size) ((A.block c).atMap row)
        (fun j => partialHorner (x j.1) (y j.1) (col j)) := visit_state B.degree size
    have last : NatE e (fun i => n i) :=
      (B.degree.sub (NatE.lit _ 1)).congr fun _ => Nat.add_sub_cancel ..
    have a := getOver u w (fun j => revIdx (col_lt j))
      (NatE.sub (last.lift w) (visit_index B.degree size))
    have m := (B.lift w).smul a (v.over w)
    exact ((B.lift w).add m ((B.lift w).shift old)).congr fun j =>
      congrArg ((A.block c).enc (row j)) (partialHorner_step _ _ (col_lt j))
  · intro i
    exact congrArg ((A.block c).enc i) (partialHorner_end (x i) (y i))

theorem ring : RingPlan e (A.block c) where
  sizes v := (B.lift v).room
  zero := B.zero
  one := B.one
  plus v := (B.lift v).add
  negative v := (B.lift v).neg
  times v := (B.lift v).mul

end BlockPlan
end ECDLP.RAM

