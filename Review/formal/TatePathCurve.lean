import Review.formal.TatePathBase

/-!
# A quadratic path to an arbitrary general Weierstrass tuple
The target may reduce to a singular curve over the auxiliary prime. The
path starts at the short nodal model and has a prescribed first jet.
-/
namespace ECDLP.Tate.Path
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {H : Nat}

def quad (a b c t : R) := a+b*t+(c-a-b)*t^2

def tuple (W : Affine R) (i t : R) : Affine R where
  a₁ := W.a₁*t^2
  a₂ := W.a₂*t^2
  a₃ := W.a₃*t^2
  a₄ := quad (-3*i^2) (-5) W.a₄ t
  a₆ := quad (2*i^3) (-7*i) W.a₆ t

theorem tuple_one (W : Affine R) (i : R) : tuple W i 1=W := by
  cases W
  simp only [tuple,quad,one_pow,mul_one,WeierstrassCurve.mk.injEq]
  exact ⟨trivial,trivial,trivial,by ring,by ring⟩

theorem tuple_map (W : Affine R) (i t : R) (f : R →+* S) :
    (tuple W i t).map f=tuple (W.map f) (f i) (f t) := by
  simp [tuple,quad,map_ofNat,WeierstrassCurve.map]

theorem tuple_jet (W : Affine R) {i t : R} (u : 12*i=1) (j : t^2=0) :
    (Curve.cubic (tuple W i t)).A=1+240*t ∧ (Curve.cubic (tuple W i t)).B=1-504*t := by
  simp only [Cubic.A,Cubic.B,Curve.cubic,b₂,b₄,b₆,tuple,quad,j,mul_zero,add_zero]
  constructor <;> grobner

theorem tuple_lam (W : Affine R) (i : R) : (Curve.cubic (tuple W i 0)).lam=0 := by
  simp [Curve.cubic,tuple,b₂]

def curve (H : Nat) (W : Affine K) (i : K) : Affine (Jet K H) :=
  tuple (W.map Jet.C) (Jet.C i) Jet.X

theorem curve_const (W : Affine K) (i : K) :
    (curve H W i).map Jet.const=tuple W i 0 := by
  rw [curve,tuple_map,Jet.const_C,Jet.const_X]
  congr 1
  simp [WeierstrassCurve.map]

theorem curve_down (W : Affine K) (i : K) (h : 1≤H) :
    (curve H W i).map (Jet.down h)=curve 1 W i := by
  rw [curve,tuple_map,Jet.down_C,Jet.down_X,curve]
  congr 1
  simp [WeierstrassCurve.map]

theorem twelve_map {i : R} (u : 12*i=1) (f : R →+* S) : 12*f i=1 := by
  rw [←map_ofNat f,←map_mul,u,map_one]

theorem curve_profiles (W : Affine K) {i : K} (u : 12*i=1) :
    Jet.const (Curve.cubic (curve H W i)).A=1 ∧ Jet.const (Curve.cubic (curve H W i)).B=1 := by
  rw [Cubic.A_map,Cubic.B_map,Curve.map_cubic,curve_const]
  simpa using tuple_jet W u (show (0:K)^2=0 by ring)

theorem curve_lam (W : Affine K) (i : K) :
    Jet.const (Curve.cubic (curve H W i)).lam=0 := by
  change ((Curve.cubic (curve H W i)).map Jet.const).lam=0
  rw [Curve.map_cubic,curve_const,tuple_lam]

theorem curve_jet (W : Affine K) {i : K} (u : 12*i=1) (h : 1≤H) :
    Jet.down h (Curve.cubic (curve H W i)).A=1+240*Jet.X ∧
    Jet.down h (Curve.cubic (curve H W i)).B=1-504*Jet.X := by
  rw [Cubic.A_map,Cubic.B_map,Curve.map_cubic,curve_down]
  exact tuple_jet _ (twelve_map u Jet.C) Jet.X_pow

end
end ECDLP.Tate.Path
