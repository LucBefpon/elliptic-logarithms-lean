import Review.formal.TateEngineCurve

/-!
# Input and target registers for the deformation
The twelve-inverse uses the inverse gate. The fixed anchors are the
constant jets of g and g², both recovered from one scalar input g.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open WeierstrassCurve
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H n : Nat}

structure Start (room : Room K H) (p : Path.Stage K H) where
  l : Jet K H
  r : Jet K H
  left : (base room).C 1 l
  right : (base room).C 1 r
  left_eq : p.source.a 1=Jet.C l
  right_eq : p.source.b 1=Jet.C r

def beginPath (room : Room K H) (g : Kˣ) (pos : 1≤H) (order : 6<orderOf g) (W : Affine K)
    (i : K) (u : 12*i=1) : Start room (Path.make g H pos order W i u) where
  l := Jet.C (g:K)
  r := Jet.C (g:K)^2
  left := (base room).up (read room g) (by decide)
  right := (base room).sq (read room g)
  left_eq := by
    change Path.carrier g H 1=Jet.C (Jet.C (g:K))
    rw [Path.carrier,←Char.map_val,←Char.map_val,Char.powers_one]
  right_eq := by
    change Path.carrier g H (2*1)=Jet.C ((Jet.C (g:K))^2)
    rw [←show ((2:Nat):Int)*1=2*1 from rfl,←Char.natPow,Path.carrier,
      ←Char.map_val,←Char.map_val,Char.powers_one,map_pow]

namespace Target
variable (room : Room K H) (p : Path.Stage K H)

def i : (base room).C 1 (Jet.C p.i) :=
  let k : (base room).C 0 12 := (base room).cast (by simp) ((base room).lit 12)
  (base room).inverse k (Path.twelve_map p.u Jet.C)

def node (x : K) : (base room).C 2 (Jet.C x*Jet.X^2) :=
  (base room).mul (read room x) ((base room).sq (first room))

def quad {x y : Jet K H} (a : (base room).C 3 x) (b : (base room).C 3 y) (z : K) :
    (base room).C 7 (Path.quad x y (Jet.C z) Jet.X) :=
  let e := base room
  e.add (e.add a (e.mul b (first room)))
    (e.mul (e.sub (e.sub (read room z) a) b) (e.sq (first room)))

def a₁ : (base room).C 2 p.target.a₁ := node room p.W.a₁
def a₂ : (base room).C 2 p.target.a₂ := node room p.W.a₂
def a₃ : (base room).C 2 p.target.a₃ := node room p.W.a₃

def a₄ : (base room).C 7 p.target.a₄ :=
  let e := base room
  let k : e.C 0 5 := e.cast (by simp) (e.lit 5)
  quad room (e.mul (e.neg e.three) (e.sq (i room p))) (e.up (e.neg k) (by decide)) p.W.a₄

def a₆ : (base room).C 7 p.target.a₆ :=
  let e := base room
  let k : e.C 0 7 := e.cast (by simp) (e.lit 7)
  quad room (e.mul e.two (e.cube (i room p)))
    (e.up (e.mul (e.neg k) (i room p)) (by decide)) p.W.a₆

def profile : Profile (base room) 10 (Curve.cubic p.target) :=
  let e := base room
  let l := e.neg (e.add (e.sq (a₁ room p)) (e.mul e.four (a₂ room p)))
  let m := e.neg (e.add (e.mul e.two (a₄ room p)) (e.mul (a₁ room p) (a₃ room p)))
  let t := e.neg (e.add (e.sq (a₃ room p)) (e.mul e.four (a₆ room p)))
  ⟨e.up l (by decide),m,t⟩

end Target
end
end ECDLP.Tate.Schedule
