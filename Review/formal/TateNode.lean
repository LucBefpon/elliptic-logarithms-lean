import Review.formal.TateStage

/-!
# Nodal arguments and first-order abscissas
The multiplicative argument is a half argument. Its square represents
the ordinary nodal parameter, so the forbidden condition is h⁴=1.
-/
namespace ECDLP.Tate
set_option autoImplicit false
noncomputable section
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {H : Nat}

namespace Trunc.Anchors
variable {t : Trunc R} (a : t.Anchors)

theorem at_node {i : R} (u : 12*i=1) (j : t.q=0) (p : Char R) (X : R) :
    a.h p+(-i*a.curve.lam-X)*t.E2 p=1+(i-X)*p.b := by
  have e := congrArg Coordinate.h (a.coord_jet (by rw [j]; ring) p)
  have d := t.E2_jet (by rw [j]; ring) p
  simp only [Coordinate.change,coord,Trunc.jet,j] at e d
  rw [a.shift_zero u j]
  grobner

theorem coord_back (f : R →+* S) (g : S →+* R) (h : ∀ a, g (f a)=a) (p : Char S) :
    ((a.map f).coord p).map g=a.coord (p.map g) := by
  rw [(a.map f).map_coord]
  calc
    _ = ((a.map f).map g).coord (((p.map g).map f).map g) := by rw [Char.map_back _ _ _ h]
    _ = _ := by rw [←map_coord,←map_coord,Coordinate.map_back _ _ _ h]

theorem h_back (f : R →+* S) (g : S →+* R) (h : ∀ a, g (f a)=a) (p : Char S) :
    g ((a.map f).h p)=a.h (p.map g) :=
  congrArg Coordinate.h (a.coord_back f g h p)

end Trunc.Anchors

namespace Path
structure Node (K : Type) [Field K] where
  h : K
  nz : h≠0
  fourth : h^4≠1

namespace Node
variable (a : Node K)

def gap := a.h-a.h⁻¹

def b := a.gap^2

def deriv := 2*a.gap*(1+(a.h⁻¹)^2)

def start (i : K) := i+a.b⁻¹

theorem inv : a.h*a.h⁻¹=1 := mul_inv_cancel₀ a.nz

theorem gap_ne : a.gap≠0 := by
  intro e
  have h := a.inv
  unfold gap at e
  apply a.fourth
  grobner

theorem b_ne : a.b≠0 := pow_ne_zero _ a.gap_ne

theorem slope_ne : 1+(a.h⁻¹)^2≠0 := by
  intro e
  have h := a.inv
  apply a.fourth
  grobner

theorem deriv_ne (two : (2:K)≠0) : a.deriv≠0 :=
  mul_ne_zero (mul_ne_zero two a.gap_ne) a.slope_ne

def abscissa (H : Nat) (i X : K) : Jet K H :=
  Jet.C (a.start i)+Jet.X*(Jet.C X-Jet.C (a.start i))

theorem x_const (i X : K) : Jet.const (a.abscissa H i X)=a.start i := by simp [abscissa]

theorem unit (H : Nat) : IsUnit (Jet.C (Jet.C a.h)+Jet.X : Jet (Jet K H) H) := by
  apply Jet.unit
  simp only [map_add,Jet.const_C,Jet.const_X,add_zero]
  exact (isUnit_iff_ne_zero.mpr a.nz).map _

def perturb (H : Nat) : Char (Jet (Jet K H) H) :=
  Char.powers (Curve.Alignment.unitOf outerInv outerInv_eq _ (a.unit H))

theorem perturb_one : a.perturb H 1=Jet.C (Jet.C a.h)+Jet.X := by
  rw [perturb,Char.powers_one]
  rfl

theorem perturb_initial (h : 1≤H) :
    (a.perturb H).map (initial h) 1=Jet.C a.h+Jet.X := by
  rw [←Char.map_val,a.perturb_one,map_add,initial_X,initial_C,Jet.const_C]

theorem reciprocal (p : Char (Jet K 1)) (e : p 1=Jet.C a.h+Jet.X) :
    p (-1)=Jet.C (a.h⁻¹)-Jet.X*(Jet.C (a.h⁻¹))^2 := by
  apply (p.unit 1).mul_left_cancel
  rw [p.inv,e]
  have m : (Jet.C a.h:Jet K 1)*Jet.C (a.h⁻¹)=1 := by rw [←map_mul,a.inv,map_one]
  have x : (Jet.X:Jet K 1)^2=0 := Jet.X_pow
  grobner

theorem tangent (p : Char (Jet K 1)) (e : p 1=Jet.C a.h+Jet.X) :
    p.b=Jet.C a.b+Jet.X*Jet.C a.deriv := by
  have z : (Jet.X:Jet K 1)^2=0 := Jet.X_pow
  rw [Char.b,Char.delta,e,a.reciprocal p e,b,deriv,gap]
  simp only [map_pow,map_mul,map_sub,map_add,map_one,map_ofNat]
  grobner

theorem initial_x (p : Char (Jet K 1)) (e : p 1=Jet.C a.h+Jet.X) (i : K) :
    1+(Jet.C i-Jet.C (a.start i))*p.b=Jet.X*Jet.C (-a.b⁻¹*a.deriv) := by
  have m : (Jet.C a.b:Jet K 1)*Jet.C (a.b⁻¹)=1 := by
    rw [←map_mul,mul_inv_cancel₀ a.b_ne,map_one]
  rw [a.tangent p e,start,map_add,map_mul,map_neg]
  grobner

end Node
end Path
end
end ECDLP.Tate
