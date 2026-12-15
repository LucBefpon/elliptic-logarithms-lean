import Review.formal.TateRAMHistogram

/-!
# Uniform scalar Laurent program, including tree rows and all finite choices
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
variable {G : TableOracle} {N D : ι → ℕ}
namespace ReadingsE
variable (h : ReadingsE e a v) (o : OracleE G) (job : JobE e a u)
    (idx : NatE e n)
include h o job idx

theorem oneGate (g : GatesE e l) (b : IndexE e (fun i => Axes.choices (l i)) q)
    (ok : ∀ i y, 0 < length (v i).H (l i) (q i) (u i).B y) :
    CodeE e (fun i => (v i).one (a i) ((v i).hist (a i) (u i) G) (n i) (l i) (q i)) := by
  let A := fun i t => (v i).atPoint (a i) t (l i) (q i) ((v i).hist (a i) (u i) G (l i) (q i) t)
  refine CodeE.congr (CodeE.extract h.toPrimeE idx A ?_) ?_
  · intro κ f r w y hy
    have b' := b.lift w
    have g' := g.lift w
    have h' := h.lift w
    exact h'.atPoint hy g' b' (h'.hist o (job.lift w) hy g' b' (fun i => ok (r i)))
  intro i
  rw [Readings.one,h.card]

theorem mono (g : GatesE e l)
    (ok : ∀ i b y, 0 < length (v i).H (l i) b (u i).B y) :
    CodeE e (fun i => (v i).mono (a i) ((v i).hist (a i) (u i) G) (n i) (l i)) := by
  refine g.choices.sum h.toPrimeE _ ?_
  intro κ f r w j hj
  exact (h.lift w).oneGate o (job.lift w) (idx.over w) (g.lift w) hj (fun i => ok (r i) (j i))

theorem program (valid : ∀ i, (u i).Valid (v i).H (N i) (D i)) :
    CodeE e (fun i => (v i).program (a i) (u i) G (n i)) := by
  refine CodeE.sum h.toPrimeE job.rows job.time _ ?_
  intro κ f r w j hj
  refine (h.lift w).mono o (job.lift w) (idx.over w) (job.code w j hj) ?_
  intro i b y
  have q := valid (r i)
  exact ((q.small _ (List.get_mem _ (j i))).shape q.size b y).2.1
end ReadingsE

theorem SheetE.coefficient {H : ι → ℕ} {W : ∀ i, WeierstrassCurve.Affine (p i).K}
    {g : ∀ i, (p i).K} {d : ∀ i, Curve.Data (I i) (p i).K} {s : ∀ i, I i → Bool}
    [∀ i, DecidableEq (I i)] (h : SheetE e p H W g a d s) (o : OracleE G)
    (job : JobE e a u) (idx : NatE e n) (valid : ∀ i, (u i).Valid (H i) (N i) (D i)) :
    Elem e (fun i => Exec.eval (Exec.coefficient (a i) (H i) (W i) (g i)
      (rank (a i)) (d i) (s i) (u i) G (n i))) :=
  (h.readings.program o job idx valid).eval

end ECDLP.Tate.Uniform
