import Review.formal.TateRAMFold
import Review.formal.AuxGenerator

/-!
# Bounded searches, the auxiliary generator, and unit scans
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth
variable {ι : Type} {e : Env ι} {p : ι → Prime} {n : ι → ℕ}

theorem find_le (f : ℕ → Bool) (k : ℕ) : Aux.find f k ≤ k := by
  induction k with
  | zero => rfl
  | succ k h => rw [Aux.find]; split <;> omega

variable (len : NatE e n) (time : Subexp e.s n) (test : ι → ℕ → Bool)
  (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : κ → ℕ, NatE f j → (∀ v, j v < n (r v)) → BoolE f (fun v => test (r v) (j v)))

include len time body in
theorem find : NatE e (fun i => Aux.find (test i) (n i)) := by
  refine finite_nat len time (fun i j => Aux.find (test i) j) (NatE.lit e 0) len
    (fun i j h => (find_le _ _).trans h.le) ?_
  intro κ f r w j hj lt h
  have b : BoolE f (fun v => decide (test (r v) (j v) = true)) := by
    simpa using body w j hj lt
  exact (NatE.ite _ b hj h).congr (fun _ => by rw [Aux.find])

include len time body in
theorem every : BoolE e (fun i => Aux.test (test i) (n i)) := by
  refine finite_nat len time (fun i j => (Aux.test (test i) j).toNat) (NatE.lit e 1)
    (NatE.lit e 1) (fun _ _ _ => Bool.toNat_le _) ?_
  intro κ f r w j hj lt h
  have b : BoolE f (fun v => decide (test (r v) (j v) = true)) := by
    simpa using body w j hj lt
  apply NatE.congr (NatE.ite _ b h (NatE.lit f 0))
  intro v
  rw [Aux.test]
  split <;> rfl

theorem Elem.log {x y : ∀ i, (p i).K} (a : Elem e x) (b : Elem e y) :
    NatE e (fun i => Aux.log (x i) (y i)) := by
  unfold Aux.log
  refine find (a.q.sub (NatE.lit _ 1)) (a.time.down fun _ => Nat.sub_le _ _)
    (fun i j => decide ((x i)^j=y i)) ?_
  intro κ f r w j hj lt
  have ht := (w.subexp a.time).down fun v => (lt v).le.trans (Nat.sub_le _ _)
  exact ((a.lift w).pow hj ht).eq (b.lift w)

theorem log_le {q : ℕ} [Fact q.Prime] (x y : ZMod q) : Aux.log x y≤q :=
  (find_le _ _).trans (Nat.sub_le _ _)

theorem Elem.full {x : ∀ i, (p i).K} (a : Elem e x) :
    BoolE e (fun i => Aux.full (x i)) := by
  have h : BoolE e (fun i => Aux.test (fun j => decide
      ((j:(p i).K)=0 ∨ x i ^ Aux.log (x i) j = (j:(p i).K))) (p i).q) := by
    refine every a.q a.time _ ?_
    intro κ f r w j hj _
    let v := a.lift w
    let z := (a.toPrimeE.lift w).nat hj
    have u := v.pow (v.log z) (v.time.down fun _ => log_le _ _)
    have t := NatE.ite _ (z.eq z.zero) (NatE.lit f 1) (u.eq z)
    apply NatE.congr t
    intro i
    by_cases hz : (j i : (p (r i)).K) = 0
    · simp [hz]
    simp [hz]
  apply NatE.congr (NatE.ite _ (a.eq a.zero) (NatE.lit _ 0) h)
  intro i
  by_cases z : x i=0 <;> simp [Aux.full,z]

namespace PrimeE
variable (a : PrimeE e p)
include a

theorem base : Elem e (fun i => Aux.base (p i).q) := by
  unfold Aux.base
  refine a.nat (find a.q a.time (fun i j => Aux.full (j : (p i).K)) ?_)
  intro κ f r w j hj _
  exact ((a.lift w).nat hj).full

theorem scan (x : ∀ i, (p i).Kˣ → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).Kˣ, Elem f (fun v => (z v).val) →
      Elem f (fun v => x (r v) (z v))) :
    Elem e (fun i => ∑ z, x i z) := by
  let y := fun i j => x i (Schedule.Exec.units (p i).q j)
  refine Elem.congr (a.sum (a.q.sub (NatE.lit e 1)) (a.time.down (fun _ => Nat.sub_le _ _))
    y ?_) (fun i => Fintype.sum_equiv (Schedule.Exec.units (p i).q) _ _ (fun _ => rfl))
  intro κ f r w j hj
  exact body w (fun v => Schedule.Exec.units (p (r v)).q (j v))
    ((a.lift w).nat (hj.add (NatE.lit f 1)))

theorem extract (x : ∀ i, (p i).K → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).K, Elem f z → Elem f (fun v => x (r v) (z v)))
    (index : NatE e n) : Elem e (fun i => Interpolation.recover (n i) (x i)) := by
  have exp := (a.q.sub (NatE.lit e 1)).sub index
  refine Elem.neg (a.scan _ ?_)
  intro κ f r w z hz
  apply Elem.mul _ (body w _ hz)
  let k := fun i => (p i).q-1-n i
  have ht : Subexp e.s k := a.time.down fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..)
  exact (hz.pow (exp.lift w) (w.subexp ht)).congr fun _ => by
    unfold Prime.K
    rw [ZMod.card]

end PrimeE
end ECDLP.Tate.Uniform
