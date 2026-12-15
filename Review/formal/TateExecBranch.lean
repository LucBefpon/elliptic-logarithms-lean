import Review.formal.TateEngineBranch
import Review.formal.TateExecPoint

/-!
# Raw finite point input and sign schedules
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open ECDLP.Clear
variable {I K : Type} [Field K] {H n : ℕ}

theorem forget_mpr {R A : Type} [CommRing R] {e : Engine R H} {u : Ops A} {c : Forget e u}
    {x y : R} {eq : e.C n x = e.C n y} {a : e.C n y} {b : A} (h : x=y)
    (v : c.out a = b) : c.out (Eq.mpr eq a) = b := by
  subst y
  exact v

structure Sheet (I K : Type) [Field K] extends Seed K where
  initial : I → Code K
  data : Curve.Data I K
  sign : I → Bool

def sheet (q H : ℕ) (W : WeierstrassCurve.Affine K) (g : K)
    (index : I → ℕ) (d : Curve.Data I K) (sign : I → Bool) : Sheet I K :=
  ⟨seed q H W g,fun j => .unary (.pow (2^index j)) (.read g),d,sign⟩

def Params.weightPath (p : Params K) (x : K) :=
  let e := p.u
  e.add (e.lit 1) (e.mul (Stream.X p.H) (e.sub (Stream.lit p.H x) (e.lit 1)))

namespace Sheet
variable (v : Sheet I K)

def input : Key I → Stream K
  | .a₁ => v.a₁
  | .a₂ => v.a₂
  | .a₃ => v.a₃
  | .a₄ => v.a₄
  | .a₆ => v.a₆
  | .X i => v.X (v.initial i) (v.data.X i)
  | .Y i => v.Y (v.initial i) (v.data.X i) (v.sign i)
  | .c i => v.weightPath (v.data.c i)
  | .cp i j => v.weightPath (v.data.cp i j)

def weight (i : I) :=
  let w := v.initial i
  let x := v.data.X i
  let y := Stream.lit v.H (v.data.Y i)
  let denom := v.u.inv (v.T w x true)
  if v.sign i then v.u.mul (v.u.sub y (v.Y w x false)) denom
  else v.u.mul (v.u.sub (v.Y w x true) y) denom

def argument (i : I) := v.arg (v.initial i) (v.data.X i) (v.sign i)

end Sheet

variable [Fintype K] [DecidableEq K] {room : Room K H} {p : Path.Stage K H}
    {a : I → Path.Node K} (b : Branch room p a) (d : Curve.Data I K) (sign : I → Bool)

noncomputable def page : Sheet I K :=
  ⟨project b.toStart,fun i => (b.initial i).code,d,sign⟩

theorem raw_sheet {m : ℕ} (room : Room K H) (g : Kˣ) (pos : 1≤H) (bound : 8*2^m<orderOf g)
    (index : I → ℕ) (lt : ∀ i, index i<m) (W : WeierstrassCurve.Affine K)
    (i : K) (u : 12*i=1) :
    page (branch room g pos bound index lt W i u) d sign =
      sheet (Fintype.card K) H W g index d sign := by
  unfold page branch sheet
  dsimp only
  rw [raw_seed]
  rfl

theorem raw_weightPath (room : Room K H) (p : Path.Stage K H) (x : K) :
    (simpleMap room).out (Branch.weightPath room x) = (params p).weightPath x := by
  unfold Branch.weightPath Params.weightPath
  dsimp only
  erw [Forget.add,Forget.one,Forget.mul,raw_first,Forget.sub,raw_read,Forget.one]
  rfl

theorem raw_input (k : Key I) :
    (simpleMap room).out (b.input d sign k) = (page b d sign).input k := by
  cases k with
  | a₁ => exact raw_a₁ room p
  | a₂ => exact raw_a₂ room p
  | a₃ => exact raw_a₃ room p
  | a₄ => exact raw_a₄ room p
  | a₆ => exact raw_a₆ room p
  | X i => exact raw_X (b.initial i) (d.X i) room p
  | Y i => exact raw_Y b.toStart (b.initial i) (d.X i) (sign i)
  | c i => exact raw_weightPath room p _
  | cp i j => exact raw_weightPath room p _

theorem raw_targetY (room : Room K H) (p : Path.Stage K H) (a : I → Path.Node K) (i : I) :
    (simpleMap room).out (Branch.targetY room p a d i) = Stream.lit H (d.Y i) := by
  unfold Branch.targetY
  refine forget_mpr ?_ (raw_read room _)
  rw [p.base_eq]

theorem raw_weight (i : I) :
    (simpleMap room).out (b.weight d sign i) = (page b d sign).weight i := by
  change (simpleMap room).out (b.weight d (fun _ => sign i) i) =
    (page b d (fun _ => sign i)).weight i
  cases sign i
  · unfold Branch.weight Sheet.weight
    dsimp only [page,Bool.false_eq_true,ite_false]
    erw [Forget.mul]
    refine congrArg₂ (project b.toStart).u.mul ?_ ?_
    · erw [Forget.sub,raw_Y,raw_targetY]
      rfl
    erw [Forget.inv,raw_T]
    rfl
  unfold Branch.weight Sheet.weight
  dsimp only [page,ite_true]
  erw [Forget.mul]
  refine congrArg₂ (project b.toStart).u.mul ?_ ?_
  · erw [Forget.sub,raw_targetY,raw_Y]
    rfl
  erw [Forget.inv,raw_T]
  rfl

theorem raw_argument (i : I) :
    (simpleMap room).out (b.argument d sign i) = (page b d sign).argument i :=
  raw_arg b.toStart (b.initial i) (d.X i) (sign i)

end ECDLP.Tate.Schedule.Exec
