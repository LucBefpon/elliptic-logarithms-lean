import Review.formal.TateRAMBranch

/-! # Computing an arbitrary entry of the normalization matrix -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H : ι → ℕ} {W : ∀ i, Affine (p i).K} {g : ∀ i, (p i).K}
    {I : ι → Type} {a : ∀ i, Axes (I i)} {d : ∀ i, Curve.Data (I i) (p i).K}
    {s : ∀ i, I i → Bool} {x y : ∀ i, I i}
    [∀ i, DecidableEq (I i)]

namespace SheetE
variable (h : SheetE e p H W g a d s)
include h

omit [∀ i, DecidableEq (I i)] in
theorem single (u : IndexE e a x) :
    Line e (fun i => (branch p H W g a d s i).single (x i)) :=
  let m := h.simple
  let t := m.mul h.reciprocal (m.E2 h.nome (h.argument u))
  m.mul (h.inputC u) (m.inv t)

omit [∀ i, DecidableEq (I i)] in
theorem pair (u : IndexE e a x) (v : IndexE e a y) :
    Line e (fun i => (branch p H W g a d s i).pair (x i) (y i)) :=
  let m := h.simple
  let t := m.mul h.reciprocal (m.E2 h.nome (m.mul (h.argument u) (h.argument v)))
  m.mul (h.inputCP u v) (m.inv t)

theorem matrix (u : IndexE e a x) (v : IndexE e a y) :
    Line e (fun i => (branch p H W g a d s i).matrix (rank (a i)) (x i) (y i)) :=
  let m := h.simple
  Line.ite (fun i => x i=y i) (u.eq v) (h.single u)
    (Line.ite (fun i => rank (a i) (x i) < rank (a i) (y i)) (u.ord.lt v.ord)
      (m.mul (h.pair u v) (m.inv (m.mul (h.single u) (h.single v)))) (m.lit 1))

theorem flag {b : ι → Bool} (u : BoolE e b) :
    Line e (fun i => (branch p H W g a d s i).unit (rank (a i)) (.inl (b i))) := by
  refine (Line.ite (fun i => b i=true) (by simpa using u)
    ((Line.lit h.toPrecision h.one).neg h.toPrecision) (h.nome.tail h.toPrecision)).congr ?_
  intro i
  cases b i <;> rfl

theorem unit {k : ∀ i, Laurent.Key (I i)} (u : IndexE e (fun i => (a i).keys) k) :
    Line e (fun i => (branch p H W g a d s i).unit (rank (a i)) (k i)) := by
  constructor
  intro κ f r w j hj
  let m := h.lift w
  let v := u.lift w
  refine ⟨⟨m.toPrimeE,?_⟩⟩
  let F := fun (l : κ) (k : Laurent.Key (I (r l))) =>
    Data.n (((branch p H W g a d s (r l)).unit (rank (a (r l))) k (j l)).run.val)
  refine IndexE.select (a:=fun _ => Axes.mk 2 finTwoEquiv)
    (b:=fun l => (a (r l)).combine (a (r l)).pair) v
    (NatE.lit _ 2) F ?_ ?_
  · intro μ d' t z b hb
    exact (((m.lift z).flag hb.bool).atIndex (hj.over z)).run.val
  intro μ d' t z b hb
  let n := m.lift z
  exact IndexE.select (a:=fun l => a (r (t l))) (b:=fun l => (a (r (t l))).pair)
    hb n.axis.len (fun i q => F (t i) (.inr q))
    (fun y _ hu => (((n.lift y).argument hu).atIndex (hj.over (z.trans y))).run.val)
    (fun y _ hu =>
      let q := n.lift y
      ((q.matrix (hu.fst q.axis.len) (hu.snd q.axis.len)).atIndex (hj.over (z.trans y))).run.val)

end SheetE
end ECDLP.Tate.Uniform
