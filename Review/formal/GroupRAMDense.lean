import Review.formal.GroupRAMTower

/-!
Rows and vectors of the explicit tensor basis. Ordinal division by
the degree of the first polynomial selects the ordinate degree.
-/
namespace ECDLP.RAM.Tower
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

theorem index_formula {n k : ℕ} (h : k < (Dense.indices n).length) :
    ((Dense.indices n)[k]).1.val = k/(n+1) ∧ ((Dense.indices n)[k]).2.val = k%(n+1) := by
  unfold Dense.indices at h ⊢
  rw [get_product h]
  simp

variable {ι : Type} {e : Env ι} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
  {n k : ι → ℕ} {c : ∀ i, Vector (F i).K (n i+1)}

theorem number (P : BlockPlan e (vectors F) c) {I : ι → Type}
    (v : ∀ i, Dense.Index (n i) → I i) :
    NatE e (fun i => ((Dense.indices (n i)).map (v i)).length) :=
  ((NatE.lit _ 2).mul P.degree).congr fun _ => by rw [List.length_map,Dense.count]

theorem count (P : BlockPlan e (vectors F) c) {I : ι → Type}
    (v : ∀ i, Dense.Index (n i) → I i) :
    Poly e.s (fun i => ((Dense.indices (n i)).map (v i)).length) :=
  ((Bound.lit _ 2).mul P.length).down fun _ => by rw [List.length_map,Dense.count]

theorem coords (P : BlockPlan e (vectors F) c) (h : NatE e k)
    (valid : ∀ i, k i < (Dense.indices (n i)).length) :
    NatE e (fun i => ((Dense.indices (n i))[k i]'(valid i)).1.val) ∧
    NatE e (fun i => ((Dense.indices (n i))[k i]'(valid i)).2.val) :=
  ⟨(h.div P.degree).congr fun i => (index_formula (valid i)).1.symm,
   (h.mod P.degree).congr fun i => (index_formula (valid i)).2.symm⟩

theorem basis (B : BankE e F) (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W) :
    SeqE e (top F W c).enc (fun i => (Dense.indices (n i)).map (Dense.frame (W i) (c i)).vec) := by
  refine SeqE.ofRead (number P _) (count P _) ?_
  intro κ d r v k hk ok
  have u (j : κ) : k j < (Dense.indices (n (r j))).length := by simpa only [List.length_map] using ok j
  obtain ⟨a,b⟩ := coords (F:=fun j => F (r j)) (P.lift v) hk u
  let idx := fun j => (Dense.indices (n (r j)))[k j]'(u j)
  have g := (P.lift v).single (fun j => (idx j).2) b (B.lift v).one
  have y := ((quadratic P w).lift v).single (fun j => (idx j).1) a g
  exact y.congr fun j => by rw [List.getElem_map]; rfl

theorem row (P : BlockPlan e (vectors F) c) (h : NatE e k)
    (valid : ∀ i, k i < (Dense.indices (n i)).length)
    {x : ∀ i, Dense.Extension (W i) (c i)} (a : ElemE e (top F W c) x) :
    FieldE e (F:=F) (fun i =>
      (Dense.frame (W i) (c i)).row ((Dense.indices (n i))[k i]'(valid i)) (x i)) := by
  obtain ⟨u,v⟩ := coords P h valid
  let idx := fun i => (Dense.indices (n i))[k i]'(valid i)
  have g := BlockPlan.get (A:=(vectors F).block c) (n:=fun _ => 1)
    (c:=fun i => Dense.ordinateRule (W i) (c i)) (x:=x) a (fun i => (idx i).1) u
  exact BlockPlan.get (A:=vectors F) (c:=c) g (fun i => (idx i).2) v

theorem rows (B : BankE e F) (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W) :
    RowsE e F (top F W c) (fun i => (Dense.indices (n i)).map (Dense.frame (W i) (c i)).row) := by
  refine ⟨B,(quadratic P w).ring,number P _,count P _,?_,?_⟩
  · intro κ d r v s x a b
    exact scale (F:=fun j => F (r j)) (P.lift v) (w.over v) a b
  · intro κ d r v k hk ok x a
    have u (j : κ) : k j < (Dense.indices (n (r j))).length := by
      simpa only [List.length_map] using ok j
    have g := row (F:=fun j => F (r j)) (W:=fun j => W (r j)) (P.lift v) hk u (x:=x) a
    exact g.change fun _ => by rw [List.getElem_map]

theorem solver (B : BankE e F) (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W) :
    SolverE e (top F W c)
      (fun i => GroupReduction.Trace.Gauss.solve (Dense.frame (W i) (c i)) (Dense.indices (n i))) :=
  gaussianSolver (e:=e) (F:=F) (A:=top F W c) (I:=fun i => Dense.Index (n i)) (fun i => Dense.frame (W i) (c i)) (fun i => Dense.indices (n i))
    (rows B P w) (basis B P w)

theorem execute (B : BankE e F) (P : BlockPlan e (vectors F) c) (w : CurveE e (F:=F) W)
    {q j : ι → ℕ} (a : NatE e q) (b : NatE e j) :
    BoolE e (fun i => Dense.execute (W i) (c i) (q i) (j i)) :=
  ((solver B P w).trial (model P w) (point P w) a b (SeqE.nil e (top F W c).enc)).result

end ECDLP.RAM.Tower
