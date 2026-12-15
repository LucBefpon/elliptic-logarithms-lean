import Review.formal.TateEnginePoint
import Review.formal.TateExecStage

/-!
# Point deformation and the two finite sign choices
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {K : Type} [Field K] {H : ℕ}

def Frame.map {A B : Type} (f : A → B) (b : Frame A) : Frame B :=
  ⟨f b.z,f b.l,f b.r,f b.ia,f b.ib,f b.id⟩

namespace Params
variable (p : Params K) (w : Code K)

def start :=
  let h := Stream.C p.H w
  p.u.add p.inv12 (p.u.inv (p.u.sq (p.u.sub h (p.u.inv h))))

def X (x : K) :=
  let r := p.start w
  p.u.add r (p.u.mul (Stream.X p.H) (p.u.sub (Stream.lit p.H x) r))

def perturb := p.v.add (Grid.C p.H (Stream.C p.H w)) (Grid.X p.H)

end Params

namespace Seed
variable (d : Seed K) (w : Code K) (x : K)

def inner := Frame.map (Grid.C d.H) d.chart

def pointEquation :=
  let u := d.perturb w
  let e := d.v
  let z := e.sub (Grid.C d.H d.z) (Grid.C d.H (d.X w x))
  e.add (e.h d.H d.inner u) (e.mul (e.mul z (Grid.C d.H d.reciprocal)) (e.E2 d.H d.inner.z u))

def U := d.u.add (Stream.C d.H w) (Grid.argument d.q d.H (d.pointEquation w x))

def arg (sign : Bool) := if sign then d.U w x else d.u.inv (d.U w x)

def invE2 := d.u.inv (d.u.E2 d.H d.nome (d.U w x))

def T (sign : Bool) :=
  let b := d.arg w x sign
  let num := d.u.neg (d.u.half d.H d.nome (d.u.mul b b))
  d.u.mul d.k (d.u.mul num (d.u.sq (d.invE2 w x)))

def Y (sign : Bool) :=
  let e := d.u
  let xn := e.mul d.a₁ (d.X w x)
  e.mul (e.mul (e.lit 6) d.inv12) (e.sub (e.sub (d.T w x sign) xn) d.a₃)

end Seed

variable [Fintype K] [DecidableEq K] {room : Room K H} {p : Path.Stage K H} (v : Start room p)
    {a : Path.Node K} (w : Scalar K 1 a.h) (x : K)

theorem raw_initial (room : Room K H) :
    (simpleMap room).out (Initial.h room w) = Stream.C H w.code := get_C w

theorem raw_start (room : Room K H) (p : Path.Stage K H) :
    (simpleMap room).out (Initial.start room p w) = (params p).start w.code := by
  unfold Initial.start Params.start
  dsimp only
  erw [Forget.cast,Forget.add]
  refine congrArg₂ (params p).u.add (raw_inv12 room p) ?_
  erw [Forget.inv,Forget.cast,Forget.sq,Forget.cast,
    Forget.sub,raw_initial,Forget.inv,raw_initial]
  rfl

theorem raw_X (room : Room K H) (p : Path.Stage K H) :
    (simpleMap room).out (Initial.X room p w x) = (params p).X w.code x := by
  unfold Initial.X Params.X
  dsimp only
  erw [Forget.add,raw_start,Forget.mul,raw_first,Forget.sub,raw_read,raw_start]
  rfl

theorem raw_perturb (room : Room K H) (p : Path.Stage K H) :
    (nestedMap room).out (Initial.perturb room w) = (params p).perturb w.code := by
  unfold Initial.perturb Params.perturb
  dsimp only
  erw [Forget.cast,Forget.add,raw_lift,raw_initial,raw_second]
  rfl

theorem raw_inner : (nestedMap room).frame v.inner = (project v).inner := by
  refine Eq.trans ?_ (congrArg (Frame.map (Grid.C H)) (raw_chart v))
  unfold Start.inner Forget.frame Frame.map
  dsimp only
  congr 1 <;> exact raw_lift room _

theorem raw_pointEquation :
    (nestedMap room).out (v.pointEquation w x) = (project v).pointEquation w.code x := by
  have f : (nestedMap room).out v.inner.nome = (project v).inner.z :=
    congrArg Frame.z (raw_inner v)
  have g := ((nestedMap room).up (Initial.perturb room w) (show 2≤78 by decide)).trans
    (raw_perturb w room p)
  unfold Start.pointEquation Seed.pointEquation
  dsimp only
  erw [Forget.add]
  refine congrArg₂ (project v).v.add ?_ ?_
  · erw [Forget.h,raw_inner,g]
    rfl
  erw [Forget.mul]
  refine congrArg₂ (project v).v.mul ?_ ?_
  · erw [Forget.mul]
    refine congrArg₂ (project v).v.mul ?_ ?_
    · erw [Forget.sub]
      refine congrArg₂ (project v).v.sub ?_ ?_
      · erw [raw_lift,raw_z]
        rfl
      erw [raw_lift,raw_X]
      rfl
    erw [raw_lift,raw_reciprocal]
    rfl
  erw [Forget.E2,f,g]
  rfl

theorem raw_U : (simpleMap room).out (v.U w x) = (project v).U w.code x := by
  unfold Start.U Seed.U
  dsimp only
  erw [Forget.cast,Forget.add,raw_initial,raw_solve,raw_pointEquation]
  rfl

theorem raw_arg (s : Bool) :
    (simpleMap room).out (v.arg w x s) = (project v).arg w.code x s := by
  cases s
  · exact ((simpleMap room).rev (v.U w x)).trans
      (congrArg (project v).u.inv (raw_U v w x))
  exact ((simpleMap room).up (v.U w x) (show 137≤138 by decide)).trans (raw_U v w x)

theorem raw_source {m : ℕ} (h : 65 ≤ m) :
    (simpleMap room).out (v.source.up h).nome = (project v).nome :=
  ((simpleMap room).source_up v.source h).trans (raw_nome v)

theorem raw_invE2 : (simpleMap room).out (v.invE2 w x) = (project v).invE2 w.code x := by
  unfold Start.invE2 Seed.invE2
  dsimp only
  erw [Forget.inv,Forget.E2,raw_source,raw_U]
  rfl

theorem raw_T (s : Bool) : (simpleMap room).out (v.T w x s) = (project v).T w.code x s := by
  unfold Start.T Seed.T
  dsimp only
  erw [Forget.mul,raw_k,Forget.mul,Forget.neg,Forget.half,raw_source,Forget.times,
    raw_arg,Forget.sq,raw_invE2]
  rfl

theorem raw_Y (s : Bool) : (simpleMap room).out (v.Y w x s) = (project v).Y w.code x s := by
  unfold Start.Y Seed.Y
  dsimp only
  erw [Forget.mul,Forget.mul,Forget.cast,Forget.lit,raw_inv12,Forget.sub,Forget.sub,
    raw_T,Forget.mul,raw_a₁,raw_X,raw_a₃]
  rfl

end ECDLP.Tate.Schedule.Exec
