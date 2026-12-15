import Review.formal.TateRAMTheta

/-!
# Fixed RAM programs for the finite anchor chart
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.Tate.Schedule.Exec
variable {ι : Type} {H : ι → ℕ} {A : ι → Type}
    {u : ∀ i, Ops (A i)} {P : (∀ i, A i) → Prop}

structure FrameE (P : (∀ i, A i) → Prop) (b : ∀ i, Schedule.Exec.Frame (A i)) : Prop where
  z : P (fun i => (b i).z)
  l : P (fun i => (b i).l)
  r : P (fun i => (b i).r)
  ia : P (fun i => (b i).ia)
  ib : P (fun i => (b i).ib)
  id : P (fun i => (b i).id)

structure CoeffsE (P : (∀ i, A i) → Prop) (c : ∀ i, Coeffs (A i)) : Prop where
  lam : P (fun i => (c i).lam)
  mu : P (fun i => (c i).mu)
  nu : P (fun i => (c i).nu)

namespace AlgebraE
variable {b : ∀ i, Schedule.Exec.Frame (A i)} {c : ∀ i, Coeffs (A i)}
    {x y z : ∀ i, A i} (a : AlgebraE u H P)
include a

theorem invariantA (v : CoeffsE P c) : P (fun i => (u i).invariantA (c i)) :=
  a.add (a.mul (a.lit 24) v.mu) (a.sq v.lam)

theorem invariantB (v : CoeffsE P c) : P (fun i => (u i).invariantB (c i)) :=
  a.sub (a.sub (a.mul (a.neg (a.lit 216)) v.nu) (a.mul (a.mul (a.lit 36) v.mu) v.lam))
    (a.cube v.lam)

theorem prepare (h : P z) (l : P x) (r : P y) :
    FrameE P (fun i => (u i).prepare (H i) (z i) (x i) (y i)) :=
  ⟨h,l,r,a.inv (a.E2 h l),a.inv (a.E2 h r),a.inv (a.D h l r)⟩

variable (v : FrameE P b)
include v

theorem h (s : P x) : P (fun i => (u i).h (H i) (b i) (x i)) :=
  a.mul (a.D v.z v.l s) v.ia
theorem U (s : P x) : P (fun i => (u i).U (H i) (b i) (x i)) :=
  a.mul (a.h v s) (a.E2 v.z s)
theorem V (s : P x) : P (fun i => (u i).V (H i) (b i) (x i)) := a.sq (a.E2 v.z s)
theorem va : P (fun i => (u i).va (b i)) := a.sq v.ia
theorem ub : P (fun i => (u i).ub (H i) (b i)) := a.mul (a.mul v.id (a.E2 v.z v.l)) v.ib

theorem universal (hx : P x) (hy : P y) (hz : P z) :
    P (fun i => (u i).universal (H i) (b i) (x i) (y i) (z i)) :=
  let r := a.h v hx
  let s := a.h v hy
  let t := a.h v hz
  let i := a.E2 v.z hx
  let j := a.E2 v.z hy
  let k := a.E2 v.z hz
  let l := a.mul (a.mul (a.sq r) (a.sq s)) (a.sq k)
  let c := a.mul (a.mul (a.sq s) (a.sq t)) (a.sq i)
  let d := a.mul (a.mul (a.sq t) (a.sq r)) (a.sq j)
  let f := a.mul (a.mul (a.mul (a.lit 2) r) s) t
  let g := a.add (a.add (a.mul (a.mul r j) k) (a.mul (a.mul s i) k)) (a.mul (a.mul t i) j)
  a.sub (a.add (a.add l c) d) (a.mul f g)

theorem rem (hx : P x) (hy : P y) (hz : P z) :
    P (fun i => (u i).rem (H i) (b i) (x i) (y i) (z i)) :=
  a.sub (a.four v.z hx hy hz) (a.universal v hx hy hz)

theorem rho : P (fun i => (u i).rho (H i) (b i)) :=
  a.mul (a.rem v v.l v.l v.l) (a.cube (a.va v))

theorem nu : P (fun i => (u i).nu (H i) (b i)) :=
  let d := a.mul (a.mul (a.rho v) (a.sq (a.V v v.l))) (a.V v v.r)
  let t := a.sub (a.rem v v.l v.l v.r) d
  a.mul (a.mul t (a.sq (a.va v))) (a.ub v)

theorem mu : P (fun i => (u i).mu (H i) (b i)) :=
  let c := a.mul (a.mul (a.mul (a.mul (a.lit 2) (a.nu v)) (a.V v v.l)) (a.U v v.r)) (a.V v v.r)
  let d := a.mul (a.mul (a.rho v) (a.V v v.l)) (a.sq (a.V v v.r))
  let t := a.sub (a.sub (a.rem v v.l v.r v.r) c) d
  a.mul (a.mul t (a.va v)) (a.sq (a.ub v))

theorem lam : P (fun i => (u i).lam (H i) (b i)) :=
  let m := a.mul (a.mul (a.mul (a.lit 3) (a.mu v)) (a.sq (a.U v v.r))) (a.V v v.r)
  let c := a.mul (a.mul (a.mul (a.lit 3) (a.nu v)) (a.U v v.r)) (a.sq (a.V v v.r))
  let d := a.mul (a.rho v) (a.cube (a.V v v.r))
  let t := a.sub (a.sub (a.sub (a.rem v v.r v.r v.r) m) c) d
  a.mul t (a.cube (a.ub v))

theorem profile : CoeffsE P (fun i => (u i).profile (H i) (b i)) :=
  ⟨a.lam v,a.mu v,a.nu v⟩

end AlgebraE
end ECDLP.Tate.Uniform
