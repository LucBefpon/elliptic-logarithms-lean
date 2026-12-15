import Review.formal.GaussRAMDispatch
import Review.formal.GaussTables

/-!
# Uniform block arithmetic on the doubled ambient rank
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

open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open ECDLP.Gauss (Frame SVP.basis)
variable {d D : ι → ℕ} {S : ∀ i, State (n i)}


theorem order_left {d : ℕ} (i : Fin d) : ((Ambient.order d).symm (.inl i)).val = i.val := by
  simp [Ambient.order]

theorem order_right {d : ℕ} (i : Fin d) : ((Ambient.order d).symm (.inr i)).val = d+i.val := by
  simp [Ambient.order,Nat.add_comm]

def finData {d : ℕ} (i : Fin d) := Data.n i.val

theorem order_code {d : ℕ} (i : Fin (rank d)) :
    tagged finData finData (Ambient.order d i) =
      if i.val<d then .pair (.n 0) (.n i.val) else .pair (.n 1) (.n (i.val-d)) := by
  obtain ⟨j,rfl⟩ := (Ambient.order d).symm.surjective i
  rw [Equiv.apply_symm_apply]
  cases j with
  | inl j => rw [order_left,ite_eq_left j.isLt]; rfl
  | inr j => rw [order_right,ite_eq_right (by omega),Nat.add_sub_cancel_left]; rfl

theorem NatE.order (h : NatE e d) (i : ∀ k, Fin (rank (d k)))
    (t : NatE e (fun k => (i k).val)) :
    Build e (fun k => tagged finData finData (Ambient.order (d k) (i k))) :=
  (Build.ite _ (t.lt h) ((NatE.lit _ 0).pair t) ((NatE.lit _ 1).pair (t.sub h))).congr
    fun _ => (order_code _).symm

theorem MatE.blocks {A B C D : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α}
    (a : MatE e c A) (b : MatE e c B) (q : MatE e c C) (u : MatE e c D)
    (h : NatE e d) (p : Poly e.s d) :
    MatE e c (fun i => (fromBlocks (A i) (B i) (C i) (D i)).submatrix
      (Ambient.order (d i)) (Ambient.order (d i))) := by
  have n : NatE e (fun i => rank (d i)) :=
    ((NatE.lit e 2).mul h).congr (fun _ => (rank_eq _).symm)
  have m : Poly e.s (fun i => rank (d i)) :=
    ((Bound.lit _ 2).mul p).down (fun _ => (rank_eq _).le)
  apply MatE.generate n n m m
  intro κ f ρ y i j s t
  have x := NatE.order (h.lift y) i s
  have z := NatE.order (h.lift y) j t
  apply Build.sumCases (fun k => Ambient.order _ (i k)) (fun _ => finData) (fun _ => finData) x
  · intro μ g σ v r g₀ r₀
    apply Build.sumCases (fun k => Ambient.order _ (j (σ k))) (fun _ => finData)
      (fun _ => finData) (z.lift v)
    · intro ν e₁ τ w l h₀ l₀
      apply ((a.lift ((y.trans v).trans w)).get (fun k => r (τ k)) l (r₀.lift w) l₀).congr
      intro k
      simp only [submatrix_apply,g₀,h₀]
      rfl
    · intro ν e₁ τ w l h₀ l₀
      apply ((b.lift ((y.trans v).trans w)).get (fun k => r (τ k)) l (r₀.lift w) l₀).congr
      intro k
      simp only [submatrix_apply,g₀,h₀]
      rfl
  · intro μ g σ v r g₀ r₀
    apply Build.sumCases (fun k => Ambient.order _ (j (σ k))) (fun _ => finData)
      (fun _ => finData) (z.lift v)
    · intro ν e₁ τ w l h₀ l₀
      apply ((q.lift ((y.trans v).trans w)).get (fun k => r (τ k)) l (r₀.lift w) l₀).congr
      intro k
      simp only [submatrix_apply,g₀,h₀]
      rfl
    · intro ν e₁ τ w l h₀ l₀
      apply ((u.lift ((y.trans v).trans w)).get (fun k => r (τ k)) l (r₀.lift w) l₀).congr
      intro k
      simp only [submatrix_apply,g₀,h₀]
      rfl

theorem MatE.constant (h : NatE e n) (p : Poly e.s n) {a : ι → α}
    (v : Build e (fun i => c (a i))) :
    MatE e c (fun i => Matrix.of (fun (_ _ : Fin (n i)) => a i)) := by
  apply MatE.generate h h p p
  intro κ f ρ t _ _ _ _
  exact v.lift t

theorem MatE.diag {α : Type} [Zero α] {c : α → Data}
    {x : ∀ i, Fin (n i) → α} (v : VecE e c x) (h : NatE e n) (p : Poly e.s n)
    (z : Build e (fun _ => c 0)) :
    MatE e c (fun i => Matrix.diagonal (x i)) := by
  apply MatE.generate h h p p
  intro κ f ρ t i j a b
  apply (Build.ite _ (a.eq b) ((v.lift t).get i a) (z.lift t)).congr
  intro k
  simp only [Matrix.diagonal_apply,Fin.val_inj]
  split <;> rfl

end ECDLP.RAM
