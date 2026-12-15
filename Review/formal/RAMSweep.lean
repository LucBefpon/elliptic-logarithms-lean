import Review.formal.RAMProduct
import Review.formal.GaussRAMMatrix
import Review.formal.DyadicStream

/-!
# Product streams implemented by a single radix counter

A digit may encode an element more than once, with a computable test
keeping precisely one copy. Every decoded element, including duplicate
copies, is legal. No product-sized list or choice table is built.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}
variable {α : Type} {m d : ι → ℕ} {c : α → Data}

theorem BoolE.all (h : NatE e n) (t : Subexp e.s n) (b : ∀ i, Fin (n i) → Bool)
    (q : BoolE (tab h) (fun j => b j.1 j.2)) :
    BoolE e (fun i => decide (∀ j, b i j = true)) := by
  have g := NatE.sum h t (fun i j => (!(b i j)).toNat) q.not
  apply BoolE.congr (g.eq (NatE.lit e 0))
  intro i
  simp only [decide_eq_decide,sum_eq_zero_iff,mem_univ,forall_const]
  exact forall_congr' fun j => by cases b i j <;> decide

structure Sweep (s : Finset α) (m : ℕ) where
  read : Fin m → α
  keep : Fin m → Bool
  inside : ∀ j, read j ∈ s
  unique : ∀ j k, keep j = true → keep k = true → read j = read k → j=k
  onto : ∀ x ∈ s, ∃ j, keep j = true ∧ read j = x

namespace Sweep
section Exact
variable {d m : ℕ} {s : Fin d → Finset α} (C : ∀ j, Sweep (s j) m)

def point (y : Fin d → Fin m) (j : Fin d) : α := (C j).read (y j)

def valid (y : Fin d → Fin m) : Prop := ∀ j, (C j).keep (y j) = true

instance (y : Fin d → Fin m) : Decidable (valid C y) := by unfold valid;infer_instance

theorem point_mem (y : Fin d → Fin m) : point C y ∈ Fintype.piFinset s :=
  Fintype.mem_piFinset.mpr fun j => (C j).inside _

theorem total (f : (Fin d → α) → ℤ) :
    (∑ k : Fin (m^d), if valid C (finFunctionFinEquiv.symm k)
      then f (point C (finFunctionFinEquiv.symm k)) else 0) =
    Numerics.Stream.sum d s f := by
  rw [Numerics.Stream.sum_eq]
  calc
    _ = ∑ y : Fin d → Fin m, if valid C y then f (point C y) else 0 :=
      Fintype.sum_equiv finFunctionFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [←Finset.sum_filter]
      refine sum_bij (fun y _ => point C y) (fun y _ => point_mem C y) ?_ ?_ (fun _ _ => rfl)
      · intro y a z b h
        exact funext fun j => (C j).unique _ _ ((mem_filter.mp a).2 j)
          ((mem_filter.mp b).2 j) (congrFun h j)
      intro x t
      have u (j : Fin d) := (C j).onto _ (Fintype.mem_piFinset.mp t j)
      choose y hy hxy using u
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,funext hxy⟩
end Exact
end Sweep

theorem digitE (h : NatE e m) (p : Poly e.s d)
    (k : ∀ i, Fin ((m i)^(d i))) (z : NatE e (fun i => (k i).val))
    (j : ∀ i, Fin (d i)) (q : NatE e (fun i => (j i).val)) :
    NatE e (fun i => (finFunctionFinEquiv.symm (k i) (j i)).val) :=
  (z.div (h.pow q (p.down (fun i => (j i).isLt.le)))).mod h

variable {s : ∀ i, Fin (d i) → Finset α}
def SweepE (e : Env ι) (c : α → Data) (C : ∀ i j, Sweep (s i j) (m i)) : Prop :=
  ∀ {κ : Type} {g : Env κ} {r : κ → ι}, Over e g r →
    ∀ (j : ∀ a, Fin (d (r a))) (k : ∀ a, Fin (m (r a))),
      NatE g (fun a => (j a).val) → NatE g (fun a => (k a).val) →
      Build g (fun a => c ((C (r a) (j a)).read (k a))) ∧
      BoolE g (fun a => (C (r a) (j a)).keep (k a))

theorem IntE.sweep (hd : NatE e d) (pd : SmallDim e.s d) (hm : NatE e m) (pm : Poly e.s m)
    (C : ∀ i j, Sweep (s i j) (m i)) (r : SweepE e c C)
    (f : ∀ i, (Fin (d i) → α) → ℤ)
    (b : ∀ {κ : Type} {g : Env κ} {ρ : κ → ι}, Over e g ρ →
      ∀ x : ∀ a, Fin (d (ρ a)) → α, VecE g c x →
        (∀ a, x a ∈ Fintype.piFinset (s (ρ a))) → IntE g (fun a => f (ρ a) (x a))) :
    IntE e (fun i => Numerics.Stream.sum (d i) (s i) (f i)) := by
  have h := hm.pow hd pd.poly
  let y := fun a : Rows (fun i => (m i)^(d i)) => finFunctionFinEquiv.symm a.2
  let x := fun a : Rows (fun i => (m i)^(d i)) => Sweep.point (C a.1) (y a)
  have w := tab_over h
  have a := hd.lift w
  have p := w.poly pd.poly
  have u := tab_over a
  have read := r (w.trans u) (fun j => j.2) (fun j => y j.1 j.2) (tab_index a)
    (digitE (hm.lift (w.trans u)) (u.poly p) (fun j => j.1.2)
      ((tab_index h).lift u) _ (tab_index a))
  have colE : VecE (tab h) c x := Build.tabulate a p (fun i j => c (x i j)) read.1
  have test := BoolE.all a p.time (fun i j => (C i.1 j).keep (y i j)) read.2
  have body := b w x colE (fun _ => Sweep.point_mem _ _)
  have exactSum := IntE.sum h (pm.raise pd) (fun i k =>
    if Sweep.valid (C i) (finFunctionFinEquiv.symm k) then
      f i (Sweep.point (C i) (finFunctionFinEquiv.symm k)) else 0)
    (IntE.ite _ test body (IntE.lit _ 0))
  exact exactSum.congr fun i => Sweep.total (C i) (f i)

end ECDLP.RAM

