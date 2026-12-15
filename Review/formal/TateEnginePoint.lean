import Review.formal.TateEngineStage

/-!
# Accessing the lifted point without an ordinate oracle
Every input to a point inversion is a scalar read or the output of
a preceding stage. The starting node is computed from the generator
by the bounded exponent instruction.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H m : Nat}
    {room : Room K H} {p : Path.Stage K H} {a : Path.Node K}

def node (g : Kˣ) (bound : 8*2^m<orderOf g) (j : Nat) (lt : j<m) :
    Scalar K 1 (Path.node g bound j lt).h := by
  have size := orderOf_le_card_univ (x:=g)
  rw [Fintype.card_units] at size
  have u : 2^j<(2:Nat)^m := pow_lt_pow_right₀ (by decide) lt
  exact (Scalar.read (g:K)).pow (j:=2^j) (by omega)

namespace Initial
variable (room : Room K H) (p : Path.Stage K H) (w : Scalar K 1 a.h)

def h : (base room).C 1 (Jet.C a.h) :=
  View.up (View.C w) (by unfold grade; decide)

def start : (base room).C 6 (Jet.C (a.start p.i)) := by
  let e := base room
  let x := h room w
  let y := e.inverse x (show (Jet.C a.h:Jet K H)*Jet.C a.h⁻¹=1 by
    rw [←map_mul,a.inv,map_one])
  let z := e.cast (map_sub Jet.C a.h a.h⁻¹).symm (e.sub x y)
  let r : e.C 4 (Jet.C a.b) := e.cast (map_pow Jet.C a.gap 2).symm (e.sq z)
  let u := e.inverse r (show (Jet.C a.b:Jet K H)*Jet.C a.b⁻¹=1 by
    rw [←map_mul,mul_inv_cancel₀ a.b_ne,map_one])
  exact e.cast (map_add Jet.C p.i a.b⁻¹).symm (e.add (Target.i room p) u)

def X (x : K) : (base room).C 9 (a.abscissa H p.i x) :=
  let e := base room
  let r := start room p w
  e.add r (e.mul (first room) (e.sub (read room x) r))

def perturb : (outer room).C 2 (a.perturb H 1) :=
  let e := outer room
  e.cast a.perturb_one.symm (e.add (lift room (h room w)) (second room))

end Initial

namespace Start
variable (v : Start room p) (w : Scalar K 1 a.h) (x : K)

def inner : Chart (outer room) 78 (p.a.map Jet.C) where
  prec := rfl
  nome := lift room v.chart.nome
  left := lift room v.chart.left
  right := lift room v.chart.right
  ia := lift room v.chart.ia
  ib := lift room v.chart.ib
  id := lift room v.chart.id

def pointEquation : (outer room).C 135 (p.pointEquation a x) :=
  let e := outer room
  let u := e.up (Initial.perturb room w) (m:=78) (by decide)
  let z := e.sub (lift room v.z) (lift room (Initial.X room p w x))
  e.add (v.inner.h u) (e.mul (e.mul z (lift room v.reciprocal)) (v.inner.E2 u))

def U : (base room).C 137 (p.U a x 1) :=
  let e := base room
  e.cast (p.U_one a x).symm
    (e.add (Initial.h room w) (solve room (v.pointEquation w x)))

def arg (sign : Bool) : (base room).C 138 (p.arg a x sign 1) := by
  cases sign
  · exact (base room).rev (v.U w x)
  exact (base room).up (v.U w x) (by decide)

def invE2 : (base room).C 148 (Path.inv (p.t.E2 (p.U a x))) :=
  let u := v.source.up (m:=137) (by decide)
  (base room).inverse (u.E2 (v.U w x)) (Path.inv_eq _ (p.U_unit _ _))

def T (sign : Bool) : (base room).C 151 (p.T a x sign) :=
  let e := base room
  let u := v.source.up (m:=139) (by decide)
  let b := v.arg w x sign
  let num := e.neg (u.half (e.times b b))
  e.mul v.k (e.mul num (e.sq (v.invE2 w x)))

def Y (sign : Bool) : (base room).C 154 (p.Y a x sign) :=
  let e := base room
  let k : e.C 0 6 := e.cast (by simp) (e.lit 6)
  let xn := e.mul (Target.a₁ room p) (Initial.X room p w x)
  e.mul (e.mul k (Target.i room p)) (e.sub (e.sub (v.T w x sign) xn) (Target.a₃ room p))

end Start
end
end ECDLP.Tate.Schedule
