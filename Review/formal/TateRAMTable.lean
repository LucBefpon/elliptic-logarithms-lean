import Review.formal.TateRAMFrequency
import Review.formal.RAMPolar

/-!
# Passing a fully generated finite rational table to the numerical program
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

theorem tableCall {G : TableOracle} (o : OracleE G) (len : NatE e m) (dim : SmallDim e.s m)
    {lo B : ∀ i, Vec (Fin (m i))} {T j k : ι → ℕ}
    (low : ZVecE e lo) (high : ZVecE e B) (F : ∀ i, Vec (Fin (m i)) → ℤ)
    (val : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ y : ∀ x, Vec (Fin (m (r x))), ZVecE f y → IntE f (fun x => F (r x) (y x)))
    (t : NatE e T) (h : NatE e j) (v : NatE e k)
    (pos : ∀ i, 0<T i) (ok : ∀ i j, 0<B i j) :
    IntE e (fun i => transmit G (lo i) (B i) (T i) (F i) (j i) (k i)) := by
  have p := PhaseE.ofEval len dim F val t h v
  refine (o len dim t low high p ok ?_).congr (fun _ => (transmit_eq ..).symm)
  intro i x y
  have a := (Polar.small (Polar.twisted (F i) (j i) (k i)) (pos i)).1 x y
  exact (abs_of_nonneg a.1).trans_le a.2.le

theorem ReadingsE.term {G : TableOracle} {J K : ι → ℕ} (h : ReadingsE e a v) (o : OracleE G)
    (job : JobE e a u) (t : Elem e s) (g : GatesE e l)
    (b : IndexE e (fun i => Axes.choices (l i)) q)
    (j : NatE e J) (k : NatE e K)
    (ok : ∀ i y, 0 < length (v i).H (l i) (q i) (u i).B y) :
    IntE e (fun i => (v i).term (a i) (u i) G (l i) (q i) (s i) (J i) (K i)) := by
  let c := job.layoutE g
  let F := fun i => (v i).freq (a i) (u i) (s i) (l i) (q i) ∘ pull (layout (m i) (l i))
  refine tableCall o c.size c.small (c.lower job.lo h.len b) (c.length job.B h.len b)
    F ?_ h.period j k (fun _ => Nat.succ_pos _) (fun i _ => ok i _)
  intro κ f r w y hy
  exact (h.lift w).frequency (job.lift w) (t.lift w) (g.lift w) (b.lift w) hy

end ECDLP.Tate.Uniform
