import Review.formal.TateEngineCurve
import Review.formal.TateExecTheta

/-!
# Finite anchor identities without implicit ring data

A frame stores six stream functions. Evaluation at an index instantiates
only the corresponding coefficient expression. The profile stores three.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {A R : Type} [CommRing R] {H m n : ℕ}

structure Frame (A : Type) where
  z : A
  l : A
  r : A
  ia : A
  ib : A
  id : A

structure Coeffs (A : Type) where
  lam : A
  mu : A
  nu : A

namespace Ops
variable (u : Ops A) (H : ℕ)

def sq (x : A) := u.pow x 2
def cube (x : A) := u.pow x 3

def invariantA (v : Coeffs A) := u.add (u.mul (u.lit 24) v.mu) (u.sq v.lam)

def invariantB (v : Coeffs A) :=
  u.sub (u.sub (u.mul (u.neg (u.lit 216)) v.nu) (u.mul (u.mul (u.lit 36) v.mu) v.lam))
    (u.cube v.lam)

def prepare (z l r : A) : Frame A :=
  ⟨z,l,r,u.inv (u.E2 H z l),u.inv (u.E2 H z r),u.inv (u.D H z l r)⟩

variable (b : Frame A)

def h (x : A) := u.mul (u.D H b.z b.l x) b.ia
def U (x : A) := u.mul (u.h H b x) (u.E2 H b.z x)
def V (x : A) := u.sq (u.E2 H b.z x)
def va := u.sq b.ia
def ub := u.mul (u.mul b.id (u.E2 H b.z b.l)) b.ib

def universal (x y z : A) :=
  let r := u.h H b x
  let s := u.h H b y
  let t := u.h H b z
  let i := u.E2 H b.z x
  let j := u.E2 H b.z y
  let k := u.E2 H b.z z
  let a := u.mul (u.mul (u.sq r) (u.sq s)) (u.sq k)
  let c := u.mul (u.mul (u.sq s) (u.sq t)) (u.sq i)
  let d := u.mul (u.mul (u.sq t) (u.sq r)) (u.sq j)
  let f := u.mul (u.mul (u.mul (u.lit 2) r) s) t
  let g := u.add (u.add (u.mul (u.mul r j) k) (u.mul (u.mul s i) k)) (u.mul (u.mul t i) j)
  u.sub (u.add (u.add a c) d) (u.mul f g)

def rem (x y z : A) := u.sub (u.four H b.z x y z) (u.universal H b x y z)
def rho := u.mul (u.rem H b b.l b.l b.l) (u.cube (u.va b))

def nu :=
  let d := u.mul (u.mul (u.rho H b) (u.sq (u.V H b b.l))) (u.V H b b.r)
  let v := u.sub (u.rem H b b.l b.l b.r) d
  u.mul (u.mul v (u.sq (u.va b))) (u.ub H b)

def mu :=
  let c := u.mul (u.mul (u.mul (u.mul (u.lit 2) (u.nu H b)) (u.V H b b.l)) (u.U H b b.r)) (u.V H b b.r)
  let d := u.mul (u.mul (u.rho H b) (u.V H b b.l)) (u.sq (u.V H b b.r))
  let v := u.sub (u.sub (u.rem H b b.l b.r b.r) c) d
  u.mul (u.mul v (u.va b)) (u.sq (u.ub H b))

def lam :=
  let m := u.mul (u.mul (u.mul (u.lit 3) (u.mu H b)) (u.sq (u.U H b b.r))) (u.V H b b.r)
  let c := u.mul (u.mul (u.mul (u.lit 3) (u.nu H b)) (u.U H b b.r)) (u.sq (u.V H b b.r))
  let d := u.mul (u.rho H b) (u.cube (u.V H b b.r))
  let v := u.sub (u.sub (u.sub (u.rem H b b.r b.r b.r) m) c) d
  u.mul v (u.cube (u.ub H b))

def profile : Coeffs A := ⟨u.lam H b,u.mu H b,u.nu H b⟩

end Ops

namespace Forget
variable {e : Engine R H} {u : Ops A} (c : Forget e u)
    {p q s : Char R} {t : Trunc R} {a : t.Anchors} {v : Cubic R}

def frame (b : Chart e n a) : Frame A :=
  ⟨c.out b.nome,c.out b.left,c.out b.right,c.out b.ia,c.out b.ib,c.out b.id⟩

def coeffs (f : Profile e n v) : Coeffs A := ⟨c.out f.lam,c.out f.mu,c.out f.nu⟩

theorem invariantA (f : Profile e n v) : c.out f.A = u.invariantA (c.coeffs f) := by
  unfold Profile.A Ops.invariantA Ops.sq
  dsimp only
  erw [c.up,c.add,c.mul,c.cast,c.lit,c.sq]
  rfl

theorem invariantB (f : Profile e n v) : c.out f.B = u.invariantB (c.coeffs f) := by
  unfold Profile.B Ops.invariantB Ops.cube
  dsimp only
  erw [c.up,c.sub,c.sub,c.mul,c.mul,c.mul,c.neg,c.cast,c.cast,c.lit,c.lit,c.cube]
  rfl

theorem prepare (z : Source e n t) (l : e.C n (a.a 1)) (r : e.C n (a.b 1)) :
    c.frame (Chart.prepare z l r) = u.prepare H (c.out z.nome) (c.out l) (c.out r) := by
  unfold frame Chart.prepare Ops.prepare
  dsimp only
  erw [c.source_up,c.up,c.up,c.up,c.up,c.inv,c.inv,c.inv,c.E2,c.E2,c.D]

variable (b : Chart e n a)

theorem h (x : e.C n (p 1)) : c.out (b.h x) = u.h H (c.frame b) (c.out x) := by
  unfold Chart.h Ops.h
  erw [c.up,c.mul,c.D]
  rfl

theorem U (x : e.C n (p 1)) : c.out (b.U x) = u.U H (c.frame b) (c.out x) := by
  unfold Chart.U Ops.U
  erw [c.up,c.mul,c.h,c.E2]
  rfl

theorem V (x : e.C n (p 1)) : c.out (b.V x) = u.V H (c.frame b) (c.out x) := by
  unfold Chart.V Ops.V
  erw [c.sq,c.E2]
  rfl

theorem va : c.out b.va = u.va (c.frame b) := c.sq _

theorem ub : c.out b.ub = u.ub H (c.frame b) := by
  unfold Chart.ub Ops.ub
  erw [c.up,c.mul,c.mul,c.E2]
  rfl

theorem universal (x : e.C n (p 1)) (y : e.C n (q 1)) (z : e.C n (s 1)) :
    c.out (b.universal x y z) = u.universal H (c.frame b) (c.out x) (c.out y) (c.out z) := by
  unfold Chart.universal Ops.universal
  dsimp only
  erw [c.up,c.sub,c.add,c.add,c.mul,c.mul,c.mul,c.mul,c.mul,c.mul,c.mul,c.mul,c.mul,c.mul,
    c.two,c.add,c.add,c.mul,c.mul,c.mul,c.mul,c.mul,c.mul,
    c.sq (b.h x),c.sq (b.h y),c.sq (b.h z),c.sq (b.E2 x),c.sq (b.E2 y),c.sq (b.E2 z),
    c.h,c.h,c.h,c.E2,c.E2,c.E2]
  rfl

theorem rem (x : e.C n (p 1)) (y : e.C n (q 1)) (z : e.C n (s 1)) :
    c.out (b.rem x y z) = u.rem H (c.frame b) (c.out x) (c.out y) (c.out z) := by
  unfold Chart.rem Ops.rem
  erw [c.up,c.sub,c.corners,c.universal]
  rfl

theorem rho : c.out b.rho = u.rho H (c.frame b) := by
  unfold Chart.rho Ops.rho
  erw [c.up,c.mul,c.rem,c.cube,c.va]
  rfl

theorem nu : c.out b.nu = u.nu H (c.frame b) := by
  unfold Chart.nu Ops.nu
  dsimp only
  erw [c.up,c.mul,c.mul,c.sub,c.rem,c.mul,c.mul,c.rho,c.sq (b.V b.left),c.sq b.va,c.V,c.V,c.va,c.ub]
  rfl

theorem mu : c.out b.mu = u.mu H (c.frame b) := by
  unfold Chart.mu Ops.mu
  dsimp only
  erw [c.up,c.mul,c.mul,c.sub,c.sub,c.rem,c.mul,c.mul,c.mul,c.mul,c.two,c.nu,
    c.mul,c.mul,c.rho,c.sq (b.V b.right),c.sq b.ub,c.V,c.V,c.U,c.va,c.ub]
  rfl

theorem lam : c.out b.lam = u.lam H (c.frame b) := by
  unfold Chart.lam Ops.lam
  dsimp only
  erw [c.up,c.mul,c.sub,c.sub,c.sub,c.rem,c.mul,c.mul,c.mul,c.mu,c.sq (b.U b.right),
    c.mul,c.mul,c.mul,c.three,c.nu,c.sq (b.V b.right),c.mul,c.rho,c.cube,c.cube,c.U,c.V,c.ub]
  rfl

theorem profile : c.coeffs b.profile = u.profile H (c.frame b) := by
  unfold coeffs Chart.profile Ops.profile
  dsimp only
  erw [c.up b.mu,c.up b.nu,c.lam,c.mu,c.nu]

end Forget
end ECDLP.Tate.Schedule.Exec
