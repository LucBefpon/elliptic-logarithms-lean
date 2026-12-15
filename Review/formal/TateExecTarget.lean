import Review.formal.TateEngineStart
import Review.formal.TateExecChart

/-!
# Scalar target interpolation from the five Weierstrass coefficients
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open WeierstrassCurve
variable {K : Type} [Field K] {H : ℕ}

structure Params (K : Type) [Field K] where
  q : ℕ
  H : ℕ
  W : Affine K

namespace Params
variable (p : Params K)

def u : Ops (Stream K) := simple p.q p.H
def v : Ops (Grid K) := nested p.q p.H
def inv12 : Stream K := p.u.inv (p.u.lit 12)

def node (x : K) := p.u.mul (Stream.lit p.H x) (p.u.sq (Stream.X p.H))

def quad (a b : Stream K) (z : K) :=
  let e := p.u
  e.add (e.add a (e.mul b (Stream.X p.H)))
    (e.mul (e.sub (e.sub (Stream.lit p.H z) a) b) (e.sq (Stream.X p.H)))

def a₁ := p.node p.W.a₁
def a₂ := p.node p.W.a₂
def a₃ := p.node p.W.a₃
def a₄ := p.quad (p.u.mul (p.u.neg (p.u.lit 3)) (p.u.sq p.inv12)) (p.u.neg (p.u.lit 5)) p.W.a₄
def a₆ := p.quad (p.u.mul (p.u.lit 2) (p.u.cube p.inv12))
    (p.u.mul (p.u.neg (p.u.lit 7)) p.inv12) p.W.a₆

def target : Coeffs (Stream K) :=
  let e := p.u
  let l := e.neg (e.add (e.sq p.a₁) (e.mul (e.lit 4) p.a₂))
  let m := e.neg (e.add (e.mul (e.lit 2) p.a₄) (e.mul p.a₁ p.a₃))
  let t := e.neg (e.add (e.sq p.a₃) (e.mul (e.lit 4) p.a₆))
  ⟨l,m,t⟩

end Params

variable [Fintype K] [DecidableEq K] (room : Room K H) (p : Path.Stage K H)

noncomputable def params : Params K := ⟨Fintype.card K,H,p.W⟩

theorem raw_inv12 : (simpleMap room).out (Target.i room p) = (params p).inv12 := by
  unfold Target.i Params.inv12
  dsimp only
  erw [Forget.inv,Forget.cast,Forget.lit]
  rfl

theorem raw_node (x : K) : (simpleMap room).out (Target.node room x) = (params p).node x := by
  unfold Target.node Params.node
  erw [Forget.mul,raw_read,Forget.sq,raw_first]
  rfl

theorem raw_quad {x y : Jet K H} (a : (base room).C 3 x) (b : (base room).C 3 y) (z : K) :
    (simpleMap room).out (Target.quad room a b z) =
      (params p).quad ((simpleMap room).out a) ((simpleMap room).out b) z := by
  unfold Target.quad Params.quad
  dsimp only
  erw [Forget.add,Forget.add,Forget.mul,raw_first,Forget.mul,Forget.sub,Forget.sub,
    raw_read,Forget.sq,raw_first]
  rfl

theorem raw_a₁ : (simpleMap room).out (Target.a₁ room p) = (params p).a₁ := raw_node room p _
theorem raw_a₂ : (simpleMap room).out (Target.a₂ room p) = (params p).a₂ := raw_node room p _
theorem raw_a₃ : (simpleMap room).out (Target.a₃ room p) = (params p).a₃ := raw_node room p _

theorem raw_a₄ : (simpleMap room).out (Target.a₄ room p) = (params p).a₄ := by
  unfold Target.a₄ Params.a₄
  dsimp only
  erw [raw_quad room p,Forget.mul,Forget.neg,Forget.three,Forget.sq,raw_inv12,
    Forget.up,Forget.neg,Forget.cast,Forget.lit]
  rfl

theorem raw_a₆ : (simpleMap room).out (Target.a₆ room p) = (params p).a₆ := by
  unfold Target.a₆ Params.a₆
  dsimp only
  erw [raw_quad room p,Forget.mul,Forget.two,Forget.cube,Forget.up,Forget.mul,
    raw_inv12,Forget.neg,Forget.cast,Forget.lit]
  rfl

theorem raw_target : (simpleMap room).coeffs (Target.profile room p) = (params p).target := by
  unfold Target.profile Params.target Forget.coeffs
  dsimp only
  congr 1
  · erw [(simpleMap room).up,Forget.neg,Forget.add,Forget.sq,raw_a₁,Forget.mul,Forget.four,raw_a₂]
    rfl
  · erw [Forget.neg,Forget.add,Forget.mul,Forget.two,raw_a₄,Forget.mul,raw_a₁,raw_a₃]
    rfl
  erw [Forget.neg,Forget.add,Forget.sq,raw_a₃,Forget.mul,Forget.four,raw_a₆]
  rfl

end ECDLP.Tate.Schedule.Exec
