import Review.formal.GroupRAMLadder
import Review.formal.GroupRAMDense

/-! Building the degree-ℓ² truncation and the actual torsion relation. -/
namespace ECDLP.RAM.Tower
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

variable {ι : Type} {e : Env ι} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
  {l : ι → ℕ}

theorem truncation (B : BankE e F) (h : NatE e l) (p : Poly e.s l) :
    BlockPlan e (vectors F) (n:=fun i => l i^2) (fun i => Dense.truncation (F i).K (l i)) := by
  have n := (h.pow (NatE.lit _ 2) (Bound.lit _ 2)).add (NatE.lit _ 1)
  have b := (p.pow 2).add (Bound.lit _ 1)
  refine ⟨B.ring,n,b,Build.tabulate n b _ ?_⟩
  refine (B.zero.over (tab_over n)).congr ?_
  intro j
  simp only [Dense.truncation,Vector.getElem_replicate]
  rfl

theorem packed (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e l) (p : Poly e.s l) :
    ElemE e ((vectors F).block (n:=fun i => l i^2) (fun i => Dense.truncation (F i).K (l i)))
      (fun i => Dense.packed (W i) (l i)) := by
  let t := truncation B h p
  exact (t.ring.ladder (t.model w.model) t.root h).right

theorem pick (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e l) (p : Poly e.s l)
    (a : ∀ i, Fin (l i^2+1)) (u : NatE e (fun i => (a i).val)) :
    FieldE e (F:=F) (fun i => (Dense.packed (W i) (l i)).get (a i)) :=
  BlockPlan.get (A:=vectors F) (n:=fun i => l i^2) (c:=fun i => Dense.truncation (F i).K (l i))
    (packed B w h p) a u

theorem relation (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e l) (p : Poly e.s l) :
    BlockPlan e (vectors F) (n:=fun i => l i^2-2) (fun i => Dense.relation (W i) (l i)) := by
  have m := h.pow (NatE.lit _ 2) (Bound.lit _ 2)
  have n := (m.sub (NatE.lit _ 2)).add (NatE.lit _ 1)
  have b : Poly e.s (fun i => l i^2-2+1) :=
    ((p.pow 2).add (Bound.lit _ 1)).down fun _ => Nat.succ_le_succ (Nat.sub_le ..)
  have t := B.inv (pick B w h p (fun i => ⟨l i^2-1,by omega⟩) (m.sub (NatE.lit _ 1)))
  refine ⟨B.ring,n,b,Build.tabulate n b _ ?_⟩
  let v := tab_over n
  let idx := fun j : Rows (fun i => l i^2-2+1) =>
    (⟨col j,by have h' : col j < l j.1^2-2+1 := col_lt j; omega⟩ : Fin (l j.1^2+1))
  have u := pick (B.lift v) (w.over v) (h.lift v) (v.poly p) idx (tab_index n)
  refine ((B.lift v).mul ((B.lift v).neg u) (t.over v)).congr ?_
  intro j
  simp only [Dense.relation,Vector.getElem_ofFn]
  rfl

theorem trial (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e l) (p : Poly e.s l)
    {q j : ι → ℕ} (a : NatE e q) (b : NatE e j) :
    BoolE e (fun i => Dense.trial (W i) (q i) (l i) (j i)) :=
  execute B (relation B w h p) w a b

end ECDLP.RAM.Tower
