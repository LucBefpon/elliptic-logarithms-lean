import Review.formal.RAMFold
import Review.formal.TateRAMPrime

/-!
# Modular folds with a uniform body over an enlarged input context
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Parameters Finset
variable {ι : Type} {e : Env ι} {p : ι → Prime} {n k : ι → ℕ}

theorem finite_nat (len : NatE e n) (time : Subexp e.s n) (x : ι → ℕ → ℕ)
    (start : NatE e (fun i => x i 0)) (cap : NatE e k)
    (bound : ∀ i j, j<n i → x i j≤k i)
    (step : ∀ {κ : Type} {f : Env κ} {r : κ → ι} (_w : Over e f r)
      (j : κ → ℕ), NatE f j → (∀ v, j v < n (r v)) →
      NatE f (fun v => x (r v) (j v)) → NatE f (fun v => x (r v) (j v+1))) :
    NatE e (fun i => x i (n i)) := by
  have room : ShortStates e n (fun i j => .n (x i j)) :=
    ((poly_pull cap.width row).add (Bound.lit _ 1)).down fun v =>
      Nat.succ_le_succ (bits_monotone (bound _ _ (col_lt v)))
  exact Build.fold len time _ start room
    (step (visit_over len room) col (visit_index len room) col_lt (visit_state len room))

namespace PrimeE
variable (a : PrimeE e p)

theorem fold (len : NatE e n) (time : Subexp e.s n) (x : ∀ i, ℕ → (p i).K)
    (start : Elem e (fun i => x i 0))
    (step : ∀ {κ : Type} {f : Env κ} {r : κ → ι} (_w : Over e f r)
      (j : κ → ℕ), NatE f j → (∀ v, j v < n (r v)) →
      Elem f (fun v => x (r v) (j v)) → Elem f (fun v => x (r v) (j v+1))) :
    Elem e (fun i => x i (n i)) := by
  refine ⟨start.toPrimeE,finite_nat len time (fun i j => (x i j).val) start.val
    start.q (fun i j _ => (x i j).val_lt.le) ?_⟩
  intro κ f r w j hj lt h
  exact (step w j hj lt ⟨start.toPrimeE.lift w,h⟩).val

include a
theorem sumRange (len : NatE e n) (time : Subexp e.s n) (x : ∀ i, ℕ → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι} (_w : Over e f r)
      (j : κ → ℕ), NatE f j → (∀ v, j v < n (r v)) → Elem f (fun v => x (r v) (j v))) :
    Elem e (fun i => ∑ j ∈ range (n i), x i j) := by
  refine fold len time (fun i k => ∑ j ∈ range k, x i j) (a.zero.congr (by simp)) ?_
  intro κ f r w j hj lt h
  exact (h.add (body w j hj lt)).congr (fun _ => (sum_range_succ ..).symm)

theorem prodRange (len : NatE e n) (time : Subexp e.s n) (x : ∀ i, ℕ → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι} (_w : Over e f r)
      (j : κ → ℕ), NatE f j → (∀ v, j v < n (r v)) → Elem f (fun v => x (r v) (j v))) :
    Elem e (fun i => ∏ j ∈ range (n i), x i j) := by
  refine fold len time (fun i k => ∏ j ∈ range k, x i j) (a.one.congr (by simp)) ?_
  intro κ f r w j hj lt h
  exact (h.mul (body w j hj lt)).congr (fun _ => (prod_range_succ ..).symm)

theorem sum (len : NatE e n) (time : Subexp e.s n) (x : ∀ i, Fin (n i) → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι} (_w : Over e f r)
      (j : ∀ v, Fin (n (r v))), NatE f (fun v => (j v).val) → Elem f (fun v => x (r v) (j v))) :
    Elem e (fun i => ∑ j, x i j) := by
  let y := fun i (j : ℕ) => if h : j < n i then x i ⟨j,h⟩ else 0
  refine Elem.congr (a.sumRange len time y ?_) (fun i => (sum_fin_eq_sum_range _).symm)
  intro κ f r w j hj lt
  exact (body w (fun v => ⟨j v,lt v⟩) hj).congr (fun v => by simp only [y,dite_eq_left (lt v)])

theorem prod (len : NatE e n) (time : Subexp e.s n) (x : ∀ i, Fin (n i) → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι} (_w : Over e f r)
      (j : ∀ v, Fin (n (r v))), NatE f (fun v => (j v).val) → Elem f (fun v => x (r v) (j v))) :
    Elem e (fun i => ∏ j, x i j) := by
  let y := fun i (j : ℕ) => if h : j < n i then x i ⟨j,h⟩ else 1
  refine Elem.congr (a.prodRange len time y ?_) (fun i => (prod_fin_eq_prod_range _).symm)
  intro κ f r w j hj lt
  exact (body w (fun v => ⟨j v,lt v⟩) hj).congr (fun v => by simp only [y,dite_eq_left (lt v)])

end PrimeE

namespace Elem
variable {x : ∀ i, (p i).K} (a : Elem e x)
include a

theorem pow (len : NatE e n) (time : Subexp e.s n) :
    Elem e (fun i => x i ^ n i) := by
  refine PrimeE.fold len time (fun i k => x i ^ k) (a.one.congr (by simp)) ?_
  intro κ f r w j _ _ h
  exact (h.mul (a.lift w)).congr fun _ => (pow_succ _ _).symm

theorem powNat (k : ℕ) : Elem e (fun i => x i ^ k) := a.pow (NatE.lit e k) (Bound.lit _ _)

theorem inv : Elem e (fun i => (x i)⁻¹) := by
  have h := a.pow (a.q.sub (NatE.lit e 2)) (a.time.down fun _ => Nat.sub_le _ _)
  exact (ite (fun i => x i=0) (a.eq a.zero) a.zero h).congr fun i => ((p i).inverse _).symm

end Elem
end ECDLP.Tate.Uniform
