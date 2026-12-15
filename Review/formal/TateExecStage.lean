import Review.formal.TateEngineStage
import Review.formal.TateExecTarget

/-!
# Erasing the two implicit equations in the curve deformation
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open WeierstrassCurve
variable {K : Type} [Field K] {H : ℕ}

structure Seed (K : Type) [Field K] extends Params K where
  left : Stream K
  right : Stream K

def seed (q H : ℕ) (W : Affine K) (g : K) : Seed K :=
  ⟨⟨q,H,W⟩,Stream.lit H g,Stream.pow q H (Stream.lit H g) 2⟩

namespace Seed
variable (d : Seed K)

def anchors : Frame (Grid K) :=
  d.v.prepare d.H (Grid.X d.H) (Grid.C d.H d.left) (Grid.C d.H d.right)

def equation : Grid K :=
  let e := d.v
  let v := e.profile d.H d.anchors
  let t := d.target
  e.sub (e.mul (e.cube (e.invariantA v)) (e.sq (Grid.C d.H (d.u.invariantB t))))
    (e.mul (e.sq (e.invariantB v)) (e.cube (Grid.C d.H (d.u.invariantA t))))

def nome : Stream K := Grid.argument d.q d.H d.equation
def chart : Frame (Stream K) := d.u.prepare d.H d.nome d.left d.right
def invariants : Coeffs (Stream K) := d.u.profile d.H d.chart

def denominator : Stream K := d.u.mul (d.u.invariantA d.target) (d.u.invariantB d.invariants)
def s : Stream K := d.u.mul (d.u.mul (d.u.invariantB d.target) (d.u.invariantA d.invariants))
    (d.u.inv d.denominator)
def reciprocal : Stream K := d.u.inv d.s
def z : Stream K := d.u.mul d.inv12 (d.u.sub d.target.lam (d.u.mul d.s d.invariants.lam))
def squareEquation : Grid K :=
  d.v.sub (d.v.sq (d.v.add (d.v.lit 1) (Grid.X d.H))) (Grid.C d.H (d.u.cube d.s))
def k : Stream K := d.u.add (d.u.lit 1) (Grid.argument d.q d.H d.squareEquation)

end Seed

variable [Fintype K] [DecidableEq K] {room : Room K H} {p : Path.Stage K H} (v : Start room p)

noncomputable def project : Seed K :=
  ⟨params p,(simpleMap room).out v.left,(simpleMap room).out v.right⟩

theorem raw_seed (room : Room K H) (g : Kˣ) (pos : 1≤H) (order : 6 < orderOf g)
    (W : Affine K) (i : K) (u : 12*i = 1) :
    project (beginPath room g pos order W i u) = seed (Fintype.card K) H W g := by
  unfold project beginPath seed
  dsimp only
  erw [Forget.up,raw_read,Forget.sq,raw_read]
  rfl

theorem raw_anchors : (nestedMap room).frame v.anchors = (project v).anchors := by
  unfold Start.anchors Seed.anchors
  have a : (nestedMap room).out Start.universal.nome = Grid.X H :=
    ((nestedMap room).up (second room) (show 0≤1 by decide)).trans (raw_second room)
  have l := ((nestedMap room).cast v.left_eq.symm (lift room v.left)).trans (raw_lift room v.left)
  have r := ((nestedMap room).cast v.right_eq.symm (lift room v.right)).trans (raw_lift room v.right)
  erw [Forget.prepare,a,l,r]
  rfl

theorem raw_difference {R A : Type} [CommRing R] {e : Engine R H} {u : Ops A}
    (c : Forget e u) {x y z t : R} {n m j l : ℕ}
    (a : e.C n x) (b : e.C m y) (d : e.C j z) (f : e.C l t) :
    c.out (e.sub (e.mul (e.cube a) (e.sq b)) (e.mul (e.sq d) (e.cube f))) =
      u.sub (u.mul (u.cube (c.out a)) (u.sq (c.out b))) (u.mul (u.sq (c.out d)) (u.cube (c.out f))) := by
  rw [c.sub,c.mul,c.cube,c.sq,c.mul,c.sq,c.cube]
  rfl

theorem raw_equation : (nestedMap room).out v.equation = (project v).equation := by
  refine (raw_difference (nestedMap room) v.anchors.profile.A
    (lift room (Target.profile room p).B) v.anchors.profile.B
    (lift room (Target.profile room p).A)).trans ?_
  unfold Seed.equation
  dsimp only
  erw [Forget.invariantA,Forget.profile,raw_anchors,raw_lift,Forget.invariantB,
    raw_target,Forget.invariantB,Forget.profile,raw_anchors,raw_lift,Forget.invariantA,raw_target]
  rfl

theorem raw_nome : (simpleMap room).out v.nome = (project v).nome := by
  unfold Start.nome Seed.nome
  erw [Forget.cast,raw_solve,raw_equation]
  rfl

theorem raw_unit : (simpleMap room).out v.unitNome = Stream.tail H (project v).nome := by
  unfold Start.unitNome
  erw [raw_tail,raw_nome]

theorem raw_chart : (simpleMap room).frame v.chart = (project v).chart := by
  unfold Start.chart Seed.chart
  dsimp only
  have e : (simpleMap room).out v.source.nome = (project v).nome := raw_nome _
  erw [Forget.prepare,e,Forget.up,Forget.cast,Forget.up,Forget.cast] <;> rfl

theorem raw_profile : (simpleMap room).coeffs v.chart.profile = (project v).invariants := by
  unfold Seed.invariants
  erw [Forget.profile,raw_chart]
  rfl

theorem raw_denominator : (simpleMap room).out v.denominator = (project v).denominator := by
  unfold Start.denominator Seed.denominator
  erw [Forget.mul,Forget.invariantA,raw_target,Forget.invariantB,raw_profile]
  rfl

theorem raw_s : (simpleMap room).out v.s = (project v).s := by
  unfold Start.s Seed.s
  dsimp only
  erw [Forget.mul,Forget.mul,Forget.invariantB,raw_target,Forget.invariantA,raw_profile,
    Forget.inv,raw_denominator]
  rfl

theorem raw_reciprocal : (simpleMap room).out v.reciprocal = (project v).reciprocal := by
  unfold Start.reciprocal Seed.reciprocal
  erw [Forget.inv,raw_s]
  rfl

theorem raw_z : (simpleMap room).out v.z = (project v).z := by
  have a : (simpleMap room).out (Target.profile room p).lam = (params p).target.lam :=
    congrArg Coeffs.lam (raw_target room p)
  have b : (simpleMap room).out v.chart.profile.lam = (project v).invariants.lam :=
    congrArg Coeffs.lam (raw_profile v)
  unfold Start.z Seed.z
  dsimp only
  erw [Forget.mul,raw_inv12,Forget.sub,a,Forget.mul,raw_s,b]
  rfl

theorem raw_squareEquation :
    (nestedMap room).out v.squareEquation = (project v).squareEquation := by
  unfold Start.squareEquation Seed.squareEquation
  dsimp only
  erw [Forget.sub,Forget.sq,Forget.add,Forget.one,raw_second,raw_lift,Forget.cube,raw_s]
  rfl

theorem raw_k : (simpleMap room).out v.k = (project v).k := by
  unfold Start.k Seed.k
  erw [Forget.add,Forget.one,raw_solve,raw_squareEquation]
  rfl

end ECDLP.Tate.Schedule.Exec
