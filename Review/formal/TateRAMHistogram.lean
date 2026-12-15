import Review.formal.TateRAMTable
import Review.formal.RAMProduct

/-!
# Uniform streamed histogram with signed integer numerators
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Laurent
variable {m : ι → ℕ} {u : ∀ i, Job (I i) (m i)}
    {l : ι → Gates} {q : ∀ i, Choice (l i)}
open ECDLP.FourierBox
variable {y' : ∀ i, Vec (Fin (m i+(l i).length*4))} {k : ∀ i, Row (l i)}
variable {v : ∀ i, Readings (I i) (p i).K} {s : ∀ i, (p i).K} {j : ∀ i, Key (I i)}

theorem PrimeE.integer {x : ι → ℤ} (h : PrimeE e p) (v : IntE e x) :
    Elem e (fun i => (x i : (p i).K)) := by
  refine ((h.nat v.toNat).sub (h.nat v.neg.toNat)).congr ?_
  intro i
  have m : ((x i).toNat:ℤ)-(-x i).toNat=x i := by omega
  exact (by simpa only [Int.cast_sub,Int.cast_natCast] using
    congrArg (fun z : ℤ => (z : (p i).K)) m)

theorem gather (h : NatE e n) (t : Subexp e.s n) (z : ι → ℕ → ℤ)
    (b : IntE (tab h) (fun j => z (row j) (col j))) :
    IntE e (fun i => Histogram.gather (z i) (n i) 0) :=
  (IntE.sumRange h t z b).congr (fun _ => by rw [Histogram.gather_eq,zero_add])

theorem extract (h : NatE e n) (t : Subexp e.s n) (z : ι → ℕ → ℤ)
    (b : IntE (tab h) (fun j => z (row j) (col j))) :
    IntE e (fun i => Histogram.extract (n i) 16 (z i)) :=
  let m := IntE.lit e 16
  let c := IntE.lit e 2
  let p := IntE.natCast h
  ((c.mul (gather h t z b)).add (m.mul p)).div ((c.mul m).mul p)

theorem sample (h : NatE e n) (t : Subexp e.s n) (r : Elem e s) (z : ι → ℕ → ℕ → ℤ)
    (b : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ j k : κ → ℕ, NatE f j → NatE f k →
        IntE f (fun i => z (ρ i) (j i) (k i))) :
    Elem e (fun i => Deform.sampleSum (n i) (s i) 16 (z i)) := by
  let l := h.add (NatE.lit e 1)
  let T := t.add (Bound.lit _ 1)
  refine (r.toPrimeE.sumRange l T
      (fun i j => (Histogram.extract (2*n i+1) 16 (z i j) : (p i).K) * (s i) ^ j) ?_).congr ?_
  · intro κ f ρ w j hj lt
    let U := ((NatE.lit f 2).mul (h.over w)).add (NatE.lit f 1)
    let D := ((Bound.lit _ 2).mul (w.subexp t)).add (Bound.lit _ 1)
    let u := tab_over U
    have y := extract U D (fun i => z (ρ i) (j i))
      (b (w.trans u) _ col (hj.over u) (tab_index U))
    have a := r.lift w
    exact (a.toPrimeE.integer y).mul (a.pow hj ((w.subexp T).down (fun i => (lt i).le)))
  intro i
  rw [Deform.sampleSum,Interpolation.loop_eq,zero_add]

theorem ReadingsE.hist {G : TableOracle} (h : ReadingsE e a v) (o : OracleE G)
    (job : JobE e a u) (t : Elem e s) (g : GatesE e l)
    (b : IndexE e (fun i => Axes.choices (l i)) q)
    (ok : ∀ i y, 0 < length (v i).H (l i) (q i) (u i).B y) :
    Elem e (fun i => (v i).hist (a i) (u i) G (l i) (q i) (s i)) := by
  refine Elem.ite _ ((h.count t).eq (IntE.lit e 0)) ?_ h.zero
  refine sample h.range h.rangeTime h.base _ ?_
  intro κ f r w j k hj hk
  exact (h.lift w).term o (job.lift w) (t.lift w) (g.lift w) (b.lift w) hj hk (fun i => ok (r i))
end ECDLP.Tate.Uniform
