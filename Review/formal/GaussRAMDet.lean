import Review.formal.GaussRAMDetStack

/-!
# Uniform exact determinant program for arbitrary rational matrices
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open ECDLP.Gauss.Stack
open DLog.Kannan (project)
namespace DetStack

theorem pivotE {G : ∀ i, QMat (n i+1)} (v : QMatE e G)
    (h : NatE e (fun i => n i+1)) (p : Poly e.s (fun i => n i+1)) :
    NatE e (fun i => (pivot (G i)).val) := by
  apply NatE.picked h p (fun i => test (G i))
  have b : RatE (tab h) (fun i => G i.1 i.2 0) :=
    (v.lift (tab_over h)).get (fun i => i.2) (fun _ => 0) (tab_index h) (NatE.lit _ 0)
  exact ((b.eq (RatE.lit _ 0)).not).congr (fun _ => by simp [test])

theorem signedE {G : ∀ i, QMat (n i+1)}
    (j : ∀ i, Fin (n i+1)) (k : NatE e (fun i => (j i).val))
    (v : QMatE e (fun i => swapRows (G i) (j i))) :
    RatE e (fun i => signed (G i) (j i)) := by
  have b : RatE e (fun i => swapRows (G i) (j i) 0 0) :=
    v.get (fun _ => 0) (fun _ => 0) (NatE.lit _ 0) (NatE.lit _ 0)
  exact (RatE.ite _ (k.eq (NatE.lit _ 0)) b b.neg).congr
    (fun i => by simp only [signed,Fin.val_eq_zero_iff])

theorem solveSucc {G : ∀ i, QMat (n i+1)}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    Build e (fun i => code.action (solve _ (G i))) := by
  let j := fun i => pivot (G i)
  have pn := p.add (Bound.lit _ 1)
  have k := pivotE v h.next pn
  have t := v.swapRows h.next pn j k
  have r : RatE e (fun i => G i (j i) 0) :=
    v.get j (fun _ => 0) k (NatE.lit e 0)
  have left := doneE (fun _ => code) (fun _ => 0) (RatE.lit e 0)
  have right := callE (fun _ => code) (fun i => .inl ⟨n i,project (swapRows (G i) (j i))⟩)
    (fun i => signed (G i) (j i))
    ((NatE.lit e 0).pair (h.pair (QMatE.project t h p))) (signedE j k t)
  apply (Build.ite _ (r.eq (RatE.lit _ 0)) left right).congr
  intro i
  dsimp only [j]
  rw [solve]
  split <;> rfl

theorem solveE (G : ∀ i, QMat (n i)) (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    Build e (fun i => code.action (solve _ (G i))) := by
  apply Build.rankCases (A:=QMat) G (fun _ G => matrixData encQ G)
    (fun n G => code.action (solve n G)) v h p
  · intro κ f y _
    exact doneE (fun _ => code) (fun _ => 1) (RatE.lit f 1)
  · intro κ f m y w q u
    exact solveSucc w q u

theorem handlers (p : Poly e.s n) (a u : ι → ℕ) :
    Handlers e (fun _ => program) (fun i => guard (n i) (a i) (u i)) (fun _ => code) := by
  constructor
  · intro κ f ρ y x w b
    apply Build.sumCases x (fun _ => blockData) (fun _ => encQ) b
    · intro μ d σ z s g r
      have l := ((y.trans z).poly p).down (g:=fun j => (s j).1) (fun j => by
        have hi := w (σ j)
        rw [g] at hi
        exact Range.rank hi)
      have br : Build d (fun j => .pair (.n (s j).1) (matrixData encQ (s j).2)) := r
      exact (solveE (fun j => (s j).2) br.snd br.fst l).congr fun j => by rw [g]; rfl
    · intro μ d σ z q g r
      exact (doneE (fun _ => code) q r).congr fun j => by rw [g]; rfl
  · intro κ f ρ y k r _ _ t z
    exact (NatE.lit f 1).pair (RatE.mul (p:=k) (q:=r) t z)

end DetStack

theorem QMatE.det (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    RatE e (fun i => (G i).det) := by
  obtain ⟨a,u,ha,hu,g⟩ := v.range h p
  have b := DetStack.handlers p a u
  have y := ((NatE.lit e 3).mul h).next
  have t := Poly.time (((Bound.lit e.s.poly 3).mul p).add (Bound.lit _ 1))
  exact b.run (x:=fun i => .inl ⟨n i,G i⟩) (y:=fun i => (G i).det)
    ((NatE.lit e 0).pair (h.pair v)) y t p (DetStack.field_poly p ha hu)
    (fun _ => DetStack.sizes _ _ _) (fun i => DetStack.within (g i) Stage.start)

end ECDLP.RAM
