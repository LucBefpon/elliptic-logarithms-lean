import Review.formal.TateRAMChoice
import Review.formal.RAMOracle

/-!
# Public data for uniform generation of one Laurent job
Each gate record comprises three natural numbers. A program only needs
to retrieve one row of the tree expansion and one linear form at a time.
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

def gateData : Marker.Gate → Data
  | .step i w => .pair (.n 0) (.pair (.n i) (.n w.m))
  | .delta i j => .pair (.n 1) (.pair (.n i) (.n j))
  | .left i j => .pair (.n 2) (.pair (.n i) (.n j))
  | .right i j => .pair (.n 3) (.pair (.n i) (.n j))

structure GatesE (e : Env ι) (l : ι → Gates) : Prop where
  len : NatE e (fun i => (l i).length)
  dim : SmallDim e.s (fun i => (l i).length)
  data : VecE e gateData (fun i => (l i).get)

structure JobE (e : Env ι) {I : ι → Type} (a : ∀ i, Axes (I i)) {m : ι → ℕ}
    (u : ∀ i, Job (I i) (m i)) : Prop where
  len : NatE e m
  dim : SmallDim e.s m
  lo : ZVecE e (fun i => (u i).lo)
  B : ZVecE e (fun i => (u i).B)
  g : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ x : ∀ j, I (r j), IndexE f (fun j => a (r j)) x →
      IntE f (fun j => (u (r j)).g (x j))
  form : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ {k : κ → ℕ}, NatE f k →
    ∀ x : ∀ j, I (r j), IndexE f (fun j => a (r j)) x →
      IntE f (fun j => ((u (r j)).x (k j) (x j)).base) ∧
      ZVecE f (fun j => ((u (r j)).x (k j) (x j)).coeff)
  rows : NatE e (fun i => (Marker.code (u i).tree).length)
  time : Subexp e.s (fun i => (Marker.code (u i).tree).length)
  code : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, Fin (Marker.code (u (r v)).tree).length, NatE f (fun v => (j v).val) →
      GatesE f (fun v => (Marker.code (u (r v)).tree).get (j v))

theorem GatesE.lift (h : GatesE e l) (w : Over e f r) :
    GatesE f (fun i => l (r i)) := ⟨h.len.over w,w.smallDim h.dim,Build.lift (r:=r) h.data w⟩

theorem GatesE.choices (h : GatesE e l) : Extent e (fun i => Axes.choices (l i)) :=
  ⟨(NatE.lit _ 4).pow h.len h.dim.poly,Poly.raise (Bound.lit _ 4) h.dim⟩

theorem JobE.lift (h : JobE e a u) (w : Over e f r) :
    JobE f (fun i => a (r i)) (fun i => u (r i)) :=
  ⟨h.len.over w,w.smallDim h.dim,VecE.lift h.lo w,VecE.lift h.B w,
    fun z => h.g (w.trans z),fun z => h.form (w.trans z),
    h.rows.over w,w.subexp h.time,fun z => h.code (w.trans z)⟩

theorem IndexE.choice (h : IndexE e (fun i => Axes.choices (l i)) q)
    (t : GatesE e l) (j : ∀ i, Row (l i)) (u : NatE e (fun i => (j i).val)) :
    NatE e (fun i => (q i (j i)).val) := by
  have v := (NatE.lit e 4).pow u (t.dim.poly.down (fun i => (j i).isLt.le))
  apply ((h.ord.div v).mod (NatE.lit e 4)).congr
  intro i
  exact congrArg (fun y => (y (j i)).val) ((Axes.choices (l i)).enum.apply_symm_apply (q i))

end ECDLP.Tate.Uniform
