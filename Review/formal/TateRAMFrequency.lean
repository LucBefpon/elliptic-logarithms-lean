import Review.formal.TateRAMAccess

/-!
# A uniformly evaluable signed frequency
No list of logarithms is carried as input. Each logarithm is recovered
by the bounded scan of one auxiliary prime field.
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

namespace ReadingsE
variable (h : ReadingsE e a v)
include h

theorem range : NatE e (fun i => (v i).range (a i)) :=
  let L := h.q.sub (NatE.lit e 1)
  (L.mul h.cap).add (h.axis.keys.len.mul (L.mul ((NatE.lit e 2).mul h.cap)))

theorem rangeTime : Subexp e.s (fun i => (v i).range (a i)) :=
  let L := h.time.down (g:=fun i => (p i).q-1) (fun _ => Nat.sub_le _ _)
  (L.mul h.capTime).add (h.axis.keys.time.mul (L.mul ((Bound.lit _ 2).mul h.capTime)))

theorem period : NatE e (fun i => 2*(v i).range (a i)+1) :=
  ((NatE.lit e 2).mul h.range).add (NatE.lit e 1)

theorem positive (t : Elem e s) (j' : IndexE e (fun i => (a i).keys) j) :
    Elem e (fun i => (v i).positive (s i) (j i)) := (h.pos t j').eval

theorem count (t : Elem e s) : IntE e (fun i => (v i).count (a i) (s i)) := by
  refine h.axis.keys.total _ ?_
  intro κ f r w k hk
  let y := (h.lift w).positive (t.lift w) hk
  exact IntE.ite _ ((IntE.natCast y.val).eq (IntE.lit f 0)) (IntE.lit f 1) (IntE.lit f 0)

theorem frequency (job : JobE e a u) (t : Elem e s)
    (g : GatesE e l) (b : IndexE e (fun i => Axes.choices (l i)) q)
    (y : ZVecE e y') :
    IntE e (fun i => (v i).freq (a i) (u i) (s i) (l i) (q i)
      (pull (layout (m i) (l i)) (y' i))) := by
  have x := job.expression g b h.axis y
  have root : IndexE e (fun i => (a i).keys) (fun _ => Sum.inl false) := ⟨NatE.lit e 0⟩
  have d := (IntE.natCast (h.base.log t)).mul (x.get root)
  refine d.add (h.axis.keys.total _ ?_)
  intro κ f r w k hk
  have u := h.lift w
  have v := u.base.log (u.positive (t.lift w) hk)
  exact (IntE.natCast v).mul ((IntE.natCast u.cap).add (x.read w k hk))
end ReadingsE
end ECDLP.Tate.Uniform
