import Review.formal.GroupRAMBoxes

/-!
Only the at most d pivot boxes are visited. Their dimensions have a
polynomial bound, so the lower corners and side lengths can be
materialized even when the represented prefix is exponentially long.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.RadixBox Parameters

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι} {F : ι → Extension}
    {m D n b t : ι → ℕ}

theorem NatE.digitWidth (h : NatE e b) : NatE e (fun i => Parameters.width (b i)) :=
  (h.mul h.bitLength).sqrt.add (NatE.lit _ 1)

theorem NatE.digitCount (h : NatE e b) : NatE e (fun i => dim (b i)) :=
  (h.div h.digitWidth).add (NatE.lit _ 1)

theorem RingPlan.sumFin {A : RingCode ι} (a : RingPlan e A) (h : NatE e m)
    (t : Subexp e.s m) (x : ∀ i, Fin (m i) → A.R i)
    (read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ k : ∀ j, Fin (m (r j)), NatE d (fun j => (k j).val) →
      ElemE d (A.atMap r) (fun j => x (r j) (k j))) :
    ElemE e A (fun i => ∑ k, x i k) := by
  let s := fun i l => ∑ k ∈ Finset.range l, if h : k<m i then x i ⟨k,h⟩ else 0
  refine (a.fold h t s (a.zero.change fun i => by simp [s]) ?_).change ?_
  · intro κ d r w k hk lt old
    exact (a.plus w old (read w (fun j => ⟨k j,lt j⟩) hk)).change fun j => by
      simp only [s,Finset.sum_range_succ,lt j,dite_true]
  · intro i
    exact (Finset.sum_fin_eq_sum_range _).symm

theorem BankE.sumFin (B : BankE e F) (h : NatE e m)
    (t : Subexp e.s m) (x : ∀ i, Fin (m i) → (F i).K)
    (read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ k : ∀ j, Fin (m (r j)), NatE d (fun j => (k j).val) →
      FieldE d (F:=fun j => F (r j)) (fun j => x (r j) (k j))) :
    FieldE e (F:=F) (fun i => ∑ k, x i k) := B.ring.sumFin h t x read

namespace Pivot

theorem digitsE (h : NatE e m) (p : Poly e.s m) (a : NatE e D) (x : NatE e t) :
    ZVecE e (n:=m) (fun i => digits (m i) (D i) (t i)) := by
  apply VecE.generate h p
  intro κ d r w j hj
  have pw := NatE.pow (a.lift w) hj ((w.poly p).down fun i => (j i).isLt.le)
  exact IntE.natCast (NatE.mod (NatE.div (x.lift w) pw) (a.lift w))

variable {k : ∀ i, Fin (m i)} {y : ∀ i, Fin (m i) → ℤ}

theorem lowerE (h : NatE e m) (p : Poly e.s m)
    (hy : ZVecE e (n:=m) y) (hk : NatE e (fun i => (k i).val)) :
    ZVecE e (n:=m) (fun i => lower (y i) (k i)) := by
  apply VecE.generate h p
  intro κ d r w j hj
  exact IntE.ite (fun u => k (r u)<j u) (NatE.lt (hk.lift w) hj)
    ((hy.lift w).get j hj) (IntE.lit _ 0)

theorem lengthsE (h : NatE e m) (p : Poly e.s m) (a : NatE e D)
    (hy : ZVecE e (n:=m) y) (hk : NatE e (fun i => (k i).val)) :
    ZVecE e (n:=m) (fun i => lengths (D i) (y i) (k i)) := by
  apply VecE.generate h p
  intro κ d r w j hj
  have eq : BoolE d (fun u => decide (k (r u)=j u)) :=
    (NatE.eq (hk.lift w) hj).congr fun u => by simp only [Fin.ext_iff]
  exact IntE.ite (fun u => k (r u)<j u) (NatE.lt (hk.lift w) hj) (IntE.lit _ 1)
    (IntE.ite _ eq ((hy.lift w).get j hj) (IntE.natCast (a.lift w)))

end Pivot

theorem BankE.query (B : BankE e F) (h : NatE e m) (p : Poly e.s m)
    (a : NatE e D) (pos : ∀ i, 0<D i) (x : NatE e t)
    (R : ∀ i, Reader (m i) (F i).K)
    (read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ lo len : ∀ j, Fin (m (r j)) → ℤ,
      ZVecE d lo → ZVecE d len → (∀ j, ValidBox (D (r j)) (lo j) (len j)) →
      FieldE d (F:=fun j => F (r j))
        (fun j => R (r j) (t (r j)) (lo j) (len j))) :
    BoolE e (fun i => RadixBox.query (D i) (R i) (t i)) := by
  let y := fun i => digits (m i) (D i) (t i)
  let f := fun i k => R i (t i) (lower (y i) k) (lengths (D i) (y i) k)
  let v := fun i => RadixBox.visit (m i) (D i) (t i) (R i (t i))
  have val : FieldE e (F:=F) v := by
    refine (B.sumFin h p.time (fun i k => if 0<y i k then f i k else 0) ?_).change ?_
    · intro κ d r w k hk
      have hy : ZVecE d (n:=fun j => m (r j)) (fun j => y (r j)) :=
        (Pivot.digitsE h p a x).lift w
      have lo := Pivot.lowerE (k:=k) (h.lift w) (w.poly p) hy hk
      have len := Pivot.lengthsE (k:=k) (h.lift w) (w.poly p) (a.lift w) hy hk
      let q := fun j => 0<y (r j) (k j)
      have ok : BoolE d (fun j => decide (q j)) := (IntE.lit _ 0).lt (hy.get k hk)
      apply Build.branch q ok
      · let g := Over.restrict d q
        have valid (j : {u // q u}) :=
          valid_box (valid_digits (pos (r j.val)) (m (r j.val)) (t (r j.val)))
            (k:=k j.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩)
        exact (read (w.trans g) _ _ (lo.lift g) (len.lift g) valid).congr fun j => by
          dsimp only
          rw [ite_eq_left j.property]
      · exact (B.zero.lift (w.trans (Over.restrict d (fun j => ¬q j)))).congr fun j => by
          dsimp only
          rw [ite_eq_right j.property]
    · intro i
      exact (Finset.sum_filter (s:=Finset.univ) (p:=fun k => 0<y i k) (f i)).symm
  exact (B.eq val B.zero).not.congr fun _ => by simp only [RadixBox.query,v,ne_eq,decide_not]

namespace Over

variable {r : ι → Problem} (w : Over Problem.env e r)
include w

theorem bank : BankE e (fun i => (r i).F) := Problem.bank.lift w

theorem curve : CurveE e (F:=fun i => (r i).F) (fun i => (r i).W) := Problem.curve.over w

theorem size : NatE e (fun i => (r i).bits) := Problem.size.lift w

theorem length : Poly e.s (fun i => (r i).bits) := w.poly Problem.scale.input

theorem digits : SmallDim e.s (fun i => dim (r i).bits) := w.smallDim Problem.scale.digits

end Over

namespace BoxPlan
variable {B : Boxes} (plan : BoxPlan B)
    {r : ι → Problem} (w : Over Problem.env e r) {P Q : ∀ j, (r j).W.Point}
include plan w

theorem orderQuery (a : PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) P)
    (hn : NatE e n) (hd : NatE e D) (ht : NatE e t)
    (rad : ∀ j, RadixData (r j).bits (r j).F.p (n j) (D j)) :
    BoolE e (fun j => (B (r j)).queries.orderQuery (n j) (D j) (P j) (t j)) := by
  refine w.bank.query w.size.digitCount w.digits.poly hd
    (fun j => (Nat.two_pow_pos _).trans (rad j).lower) ht
    (fun j => (B (r j)).order (n j) (D j) (P j)) ?_
  intro κ d r' g lo len hl hb h
  exact plan.order (w.trans g) (a.over g) (hn.lift g) (hd.lift g) hl hb
    (fun j => rad (r' j)) h

theorem logQuery (a : PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) P)
    (b : PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) Q)
    (hn : NatE e n) (hd : NatE e D) (ht : NatE e t)
    (rad : ∀ j, RadixData (r j).bits (r j).F.p (n j) (D j)) :
    BoolE e (fun j => (B (r j)).queries.logQuery (n j) (D j) (P j) (Q j) (t j)) := by
  refine w.bank.query w.size.digitCount w.digits.poly hd
    (fun j => (Nat.two_pow_pos _).trans (rad j).lower) ht
    (fun j => (B (r j)).logarithm (n j) (D j) (P j) (Q j)) ?_
  intro κ d r' g lo len hl hb h
  exact plan.logarithm (w.trans g) (a.over g) (b.over g) (hn.lift g) (hd.lift g) hl hb
    (fun j => rad (r' j)) h

end BoxPlan
end ECDLP.RAM

