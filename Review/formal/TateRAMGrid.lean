import Review.formal.TateRAMProduct

/-!
# Uniform first-order access to a bivariate jet
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H n : ι → ℕ}

theorem restrictMap (w : Over e f r) (c : ι → Prop) :
    Over (e.pull (Subtype.val : {i // c i} → ι)) (f.pull (Subtype.val : {i // c (r i)} → κ))
      (fun i => ⟨r i.val,i.property⟩) := by
  constructor
  · simp only [Env.pull,w.scale]
    rfl
  exact w.arg.pull _

theorem Line.branch {a : ∀ i, Stream (p i).K} (m : PrimeE e p)
    (c : ι → Prop) [DecidablePred c] (h : BoolE e (fun i => decide (c i)))
    (x : Line (e.pull (Subtype.val : {i // c i} → ι)) (fun i => a i.val))
    (y : Line (e.pull (Subtype.val : {i // ¬c i} → ι)) (fun i => a i.val)) :
    Line e a := by
  constructor
  intro κ f r w j hj
  exact CodeE.branch (m.lift w) (fun i => c (r i)) (h.lift w)
    (x.coeff (restrictMap w c) (hj.pull _)) (y.coeff (restrictMap w (fun i => ¬c i)) (hj.pull _))

structure GridE (e : Env ι) {p : ι → Prime} (a : ∀ i, Grid (p i).K) : Prop where
  coeff : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ {j : κ → ℕ}, NatE f j → Line f (fun v => a (r v) (j v))

namespace GridE
variable {a b : ∀ i, Grid (p i).K}

theorem lift (h : GridE e a) (w : Over e f r) : GridE f (fun j => a (r j)) :=
  ⟨by intro μ m u z j hj; exact h.coeff (w.trans z) hj⟩

theorem atIndex (h : GridE e a) (idx : NatE e n) : Line e (fun i => a i (n i)) :=
  h.coeff (Over.refl _) idx

theorem low (d : Precision e p H) (a : ∀ i, Grid (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ {j : κ → ℕ}, NatE f j → (∀ v, j v ≤ H (r v)) →
      Line f (fun v => a (r v) (j v))) :
    GridE e (fun i => Grid.low (H i) (a i)) := by
  constructor
  intro κ f r w j hj
  let c := fun v => j v ≤ H (r v)
  let t := d.lift w
  apply Line.branch t.toPrimeE c (hj.le t.len)
  · let k := Over.restrict f c
    exact (body (w.trans k) (hj.lift k) (fun v => v.property)).congr
      (fun v => by simp only [Grid.low,ite_eq_left (show j v.val ≤ H (r v.val) from v.property)])
  let k := Over.restrict f (fun v => ¬ c v)
  exact ((Line.lit t t.zero).lift k).congr
    (fun v => by simp only [Grid.low,ite_eq_right (show ¬j v.val ≤ H (r v.val) from v.property)])

theorem C (d : Precision e p H) {x : ∀ i, Stream (p i).K} (h : Line e x) :
    GridE e (fun i => Grid.C (H i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  exact Line.ite (fun i => j i=0) (hj.eq (NatE.lit f 0)) (h.lift w) ((Line.lit d d.zero).lift w)

theorem lit (d : Precision e p H) {x : ∀ i, (p i).K} (h : Elem e x) :
    GridE e (fun i => Grid.lit (H i) (x i)) := C d (Line.lit d h)

theorem X (d : Precision e p H) :
    GridE e (fun i => Grid.X (K:=(p i).K) (H i)) := by
  apply low d
  intro κ f r w j hj _
  exact Line.ite (fun i => 1=j i) ((NatE.lit f 1).eq hj)
    ((Line.lit d d.one).lift w) ((Line.lit d d.zero).lift w)

theorem neg (h : GridE e a) (d : Precision e p H) :
    GridE e (fun i => Grid.neg (H i) (a i)) := by
  apply low d
  intro κ f r w j hj _
  exact (h.coeff w hj).neg (d.lift w)

theorem add (h : GridE e a) (g : GridE e b) (d : Precision e p H) :
    GridE e (fun i => Grid.add (H i) (a i) (b i)) := by
  apply low d
  intro κ f r w j hj _
  exact (h.coeff w hj).add (g.coeff w hj) (d.lift w)

theorem sub (h : GridE e a) (g : GridE e b) (d : Precision e p H) :
    GridE e (fun i => Grid.sub (H i) (a i) (b i)) := by
  apply low d
  intro κ f r w j hj _
  exact (h.coeff w hj).sub (g.coeff w hj) (d.lift w)

theorem mul (h : GridE e a) (g : GridE e b) (d : Precision e p H) :
    GridE e (fun i => Grid.mul (H i) (a i) (b i)) := by
  apply low d
  intro κ f r w j hj lt
  refine Line.sum (d.lift w) (hj.add (NatE.lit _ 1))
    ((d.lift w).limit.down (fun i => Nat.succ_le_succ (lt i))) _ ?_
  intro μ m u z k hk
  have ix : NatE m (fun t => j (u t)) := hj.lift z
  exact (h.coeff (w.trans z) hk).mul (g.coeff (w.trans z) (ix.sub hk)) (d.lift (w.trans z))

theorem sum (d : Precision e p H) (len : NatE e n) (time : Subexp e.s n)
    (x : ∀ i, Fin (n i) → Grid (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        GridE f (fun v => x (r v) (j v))) :
    GridE e (fun i => Grid.sum (H i) (n i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  refine Line.sum (d.lift w) (len.lift w) (w.subexp time) _ ?_
  intro μ m u z k hk
  exact (body (w.trans z) k hk).atIndex (hj.lift z)

end GridE
end ECDLP.Tate.Uniform
