import Review.formal.TateEngineTheta

/-!
# Scalar schedules for the anchor chart and its invariants
All frame coefficients are evaluated by the four-corner interpolation
formula. The records below carry access to both normalized invariants and
the translation parameter, with no oracle for a modular form.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
noncomputable section
variable {R : Type} [CommRing R] {H n m : Nat} {e : Engine R H}
    {t : Trunc R} {a : t.Anchors}

structure Chart (e : Engine R H) (n : Nat) {t : Trunc R} (a : t.Anchors)
    extends Source e n t where
  left : e.C n (a.a 1)
  right : e.C n (a.b 1)
  ia : e.C n a.ia
  ib : e.C n a.ib
  id : e.C n a.id

structure Profile (e : Engine R H) (n : Nat) (c : Cubic R) where
  lam : e.C n c.lam
  mu : e.C n c.mu
  nu : e.C n c.nu

namespace Profile
variable {c : Cubic R} (v : Profile e n c)

def A : e.C (n+2) c.A :=
  let k : e.C 0 24 := e.cast (by simp) (e.lit 24)
  e.up (e.add (e.mul k v.mu) (e.sq v.lam)) (by omega)

def B : e.C (n+4) c.B :=
  let k : e.C 0 216 := e.cast (by simp) (e.lit 216)
  let l : e.C 0 36 := e.cast (by simp) (e.lit 36)
  e.up (e.sub (e.sub (e.mul (e.neg k) v.nu) (e.mul (e.mul l v.mu) v.lam))
    (e.cube v.lam)) (by omega)

end Profile

namespace Chart
variable (b : Chart e n a) {p q s : Char R}

def up (h : n≤m) : Chart e m a :=
  ⟨b.toSource.up h,e.up b.left h,e.up b.right h,e.up b.ia h,e.up b.ib h,e.up b.id h⟩

def prepare (z : Source e n t) (l : e.C n (a.a 1)) (r : e.C n (a.b 1)) :
    Chart e (n+13) a where
  toSource := z.up (by omega)
  left := e.up l (by omega)
  right := e.up r (by omega)
  ia := e.up (e.inverse (z.E2 l) a.unitA) (by omega)
  ib := e.up (e.inverse (z.E2 r) a.unitB) (by omega)
  id := e.inverse (z.D l r) a.unitD

def h (x : e.C n (p 1)) : e.C (n+13) (a.h p) :=
  e.up (e.mul (b.D b.left x) b.ia) (by omega)

def U (x : e.C n (p 1)) : e.C (n+14) (a.coordinates.U p) :=
  e.up (e.mul (b.h x) (b.E2 x)) (by omega)

def V (x : e.C n (p 1)) : e.C (n+11) (a.coordinates.V p) := e.sq (b.E2 x)

def va : e.C (n+1) a.coordinates.va := e.sq b.ia

def ub : e.C (n+12) a.coordinates.ub :=
  e.up (e.mul (e.mul b.id (b.E2 b.left)) b.ib) (by omega)

def universal (x : e.C n (p 1)) (y : e.C n (q 1)) (z : e.C n (s 1)) :
    e.C (n+21) (a.universal p q s) := by
  let u := b.h x
  let v := b.h y
  let w := b.h z
  let i := b.E2 x
  let j := b.E2 y
  let k := b.E2 z
  let l := e.mul (e.mul (e.sq u) (e.sq v)) (e.sq k)
  let m := e.mul (e.mul (e.sq v) (e.sq w)) (e.sq i)
  let r := e.mul (e.mul (e.sq w) (e.sq u)) (e.sq j)
  let c := e.mul (e.mul (e.mul e.two u) v) w
  let d := e.add (e.add (e.mul (e.mul u j) k) (e.mul (e.mul v i) k)) (e.mul (e.mul w i) j)
  exact e.up (e.sub (e.add (e.add l m) r) (e.mul c d)) (by omega)

def rem (x : e.C n (p 1)) (y : e.C n (q 1)) (z : e.C n (s 1)) :
    e.C (n+22) (a.rem p q s) :=
  e.up (e.sub (b.four x y z) (b.universal x y z)) (by omega)

def rho : e.C (n+23) a.curve.rho :=
  e.up (e.mul (b.rem b.left b.left b.left) (e.cube b.va)) (by omega)

def nu : e.C (n+28) a.curve.nu := by
  let d := e.mul (e.mul b.rho (e.sq (b.V b.left))) (b.V b.right)
  let v := e.sub (b.rem b.left b.left b.right) d
  exact e.up (e.mul (e.mul v (e.sq b.va)) b.ub) (by omega)

def mu : e.C (n+36) a.curve.mu := by
  let c := e.mul (e.mul (e.mul (e.mul e.two b.nu) (b.V b.left)) (b.U b.right)) (b.V b.right)
  let d := e.mul (e.mul b.rho (b.V b.left)) (e.sq (b.V b.right))
  let v := e.sub (e.sub (b.rem b.left b.right b.right) c) d
  exact e.up (e.mul (e.mul v b.va) (e.sq b.ub)) (by omega)

def lam : e.C (n+43) a.curve.lam := by
  let m := e.mul (e.mul (e.mul e.three b.mu) (e.sq (b.U b.right))) (b.V b.right)
  let c := e.mul (e.mul (e.mul e.three b.nu) (b.U b.right)) (e.sq (b.V b.right))
  let d := e.mul b.rho (e.cube (b.V b.right))
  let v := e.sub (e.sub (e.sub (b.rem b.right b.right b.right) m) c) d
  exact e.up (e.mul v (e.cube b.ub)) (by omega)

def profile : Profile e (n+43) a.curve :=
  ⟨b.lam,e.up b.mu (by omega),e.up b.nu (by omega)⟩

end Chart
end
end ECDLP.Tate.Schedule
