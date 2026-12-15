import Review.formal.TateEngineStart

/-!
# A bounded scalar schedule for the curve deformation
The specialization of the anchors at the solved nome does not require
dense polynomial composition. Constant arguments stay constant and
their three inverses are recomputed against the specialized nome.
-/
namespace ECDLP.Tate.Schedule.Start
set_option autoImplicit false
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H : Nat}
    {room : Room K H} {p : Path.Stage K H} (v : Start room p)

def universal : Source (outer room) 1 (Path.universal K H) :=
  ⟨rfl,(outer room).up (second room) (by decide)⟩

def anchors : Chart (outer room) 14 p.source :=
  Chart.prepare universal
    ((outer room).cast v.left_eq.symm (lift room v.left))
    ((outer room).cast v.right_eq.symm (lift room v.right))

def equation : (outer room).C 64 p.equation :=
  let e := outer room
  let u := v.anchors.profile
  let t := Target.profile room p
  e.sub (e.mul (e.cube u.A) (e.sq (lift room t.B)))
    (e.mul (e.sq u.B) (e.cube (lift room t.A)))

def nome : (base room).C 65 p.t.q :=
  (base room).cast p.nome.symm (solve room v.equation)

def unitNome : (base room).C 65 (Path.tail p.t.q) := tail room v.nome

def source : Source (base room) 65 p.t := ⟨rfl,v.nome⟩

def chart : Chart (base room) 78 p.a := by
  have l : p.a.a 1=v.l := by
    change p.regular.substitution (p.source.a 1)=_
    rw [v.left_eq,Path.Simple.sub_C]
  have r : p.a.b 1=v.r := by
    change p.regular.substitution (p.source.b 1)=_
    rw [v.right_eq,Path.Simple.sub_C]
  let e := base room
  exact Chart.prepare v.source (e.up (e.cast l.symm v.left) (by decide))
    (e.up (e.cast r.symm v.right) (by decide))

def denominator : (base room).C 126 p.denominator :=
  (base room).mul (Target.profile room p).A v.chart.profile.B

def s : (base room).C 128 p.s := by
  let e := base room
  have u : IsUnit p.denominator := by apply Jet.unit; rw [p.den_const]; exact isUnit_one
  exact e.mul (e.mul (Target.profile room p).B v.chart.profile.A)
    (e.inverse v.denominator (Path.inv_eq _ u))

def reciprocal : (base room).C 129 p.r := (base room).inverse v.s p.sr

def z : (base room).C 131 p.z :=
  let e := base room
  e.mul (Target.i room p) (e.sub (Target.profile room p).lam (e.mul v.s v.chart.profile.lam))

def squareEquation : (outer room).C 130 p.squareEquation :=
  let e := outer room
  e.sub (e.sq (e.add e.one (second room))) (lift room ((base room).cube v.s))

def k : (base room).C 132 p.k := (base room).add (base room).one (solve room v.squareEquation)

end
end ECDLP.Tate.Schedule.Start
