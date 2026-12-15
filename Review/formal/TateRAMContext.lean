import Review.formal.TateRAMSite

/-!
# Families of signed branch queries over the auxiliary sample space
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
open ECDLP.FourierBox ECDLP.Tate.Schedule.LaurentReader
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {c : ∀ i, Lab (I i) (p i)} {s : ∀ i, I i → Bool}
    {pick : ∀ i, Lattice.Picker (I i)} {power : ι → ℕ} {G : TableOracle}

structure LabE (e : Env ι) {p : ι → Prime} {I : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (a : ∀ i, Axes (I i)) (c : ∀ i, Lab (I i) (p i)) {m : ι → ℕ}
    (u : ∀ i, Job (I i) (m i)) (pick : ∀ i, Lattice.Picker (I i)) (power : ι → ℕ) : Prop where
  data : Precision e p (fun i => (c i).H)
  axis : AxisE e a
  job : JobE e a u
  exponent : NatE e power
  time : Subexp e.s power
  ordered : ∀ i, Suffix.Ordered (a i) (pick i)
  order : ∀ i, (c i).idx = rank (a i)
  fit : ∀ i, Fit (I i) (p i).K (c i).H
  counts : ∀ i, Counts (u i) (c i).H (p i).q
  valid : ∀ i, ∃ N D, (u i).Valid (c i).H N D
  sheet : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ s : ∀ j, I (r j) → Bool, IndexE f (fun j => (a (r j)).signs) s →
      SheetE f (fun j => p (r j)) (fun j => (c (r j)).H) (fun j => (c (r j)).W)
        (fun j => (c (r j)).g.val) (fun j => a (r j)) (fun j => (c (r j)).d) s

namespace LabE
variable (h : LabE e a c u pick power)
include h

theorem lift (w : Over e f r) :
    LabE f (fun j => a (r j)) (fun j => c (r j)) (fun j => u (r j)) (fun j => pick (r j))
      (fun j => power (r j)) :=
  ⟨h.data.lift w,h.axis.lift w,h.job.lift w,h.exponent.over w,w.subexp h.time,
    fun i => h.ordered (r i),fun i => h.order (r i),fun i => h.fit (r i),
    fun i => h.counts (r i),fun i => h.valid (r i),fun z => h.sheet (w.trans z)⟩

theorem feed (o : OracleE G) (sign : IndexE e (fun i => (a i).signs) s) (j : NatE e n) :
    Elem e (fun i => (c i).feed G (u i) (s i) (n i)) := by
  choose N D valid using h.valid
  have b := h.sheet (Over.refl _) s sign
  exact (b.coefficient o h.job j valid).congr (fun i =>
    (c i).coefficient (a i) (h.order i) (h.fit i) (u i) (s i) (h.counts i) G (n i))

theorem sample {t : ∀ i, (p i).K} (o : OracleE G)
    (sign : IndexE e (fun i => (a i).signs) s) (z : Elem e t) :
    Elem e (fun i => Clear.scalar (pick i) (power i) (c i).H
      (fun j => Jet.coeff ((c i).chart.branchWeight (s i) j))
      (fun k => Jet.coeff (((c i).chart.model (s i)).env k)) ((c i).feed G (u i) (s i)) (t i)) := by
  let b := h.sheet (Over.refl _) s sign
  have x := (b.seeds z).common h.ordered
  have y := h.data.label z (fun i => (c i).feed G (u i) (s i))
    (by intro κ f r w k j _; exact (h.lift w).feed o (sign.lift w) j)
  exact (((b.weights z).mul (x.pow h.exponent h.time)).mul y).congr
    (fun i => ((c i).identify (a i) (h.order i) (h.fit i).room (s i)
      (pick i) (power i) ((c i).feed G (u i) (s i)) (t i)).symm)

theorem recoverOne (o : OracleE G)
    (sign : IndexE e (fun i => (a i).signs) s) (j : NatE e n) :
    Elem e (fun i => (c i).chart.recoverOne (pick i) (power i)
      ((c i).feed G (u i)) (s i) (n i)) :=
  h.data.toPrimeE.recover j _ (fun w _ t => (h.lift w).sample o (sign.lift w) t)

theorem finish (o : OracleE G) :
    Elem e (fun i => (c i).chart.finish (pick i) (power i) ((c i).feed G (u i))) := by
  refine h.data.sumRange h.data.next h.data.limit _ ?_
  intro κ f r w j hj _
  let b := h.lift w
  exact b.axis.signs.elemSum b.data.toPrimeE _ (fun v _ t =>
    (b.lift v).recoverOne o t (hj.over v))

end LabE
end ECDLP.Tate.Uniform
