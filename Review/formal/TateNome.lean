import Review.formal.TatePathCurve

/-!
# Determining the nome without analytic uniformization
Cross-multiplying the two normalized invariants gives a single scalar
equation. Its derivative at the nodal input is 1728. The selected target
path forces the nome to have initial term t.
-/
namespace ECDLP.Tate
set_option autoImplicit false
noncomputable section
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {H : Nat}

theorem Trunc.Anchors.profiles_map {t : Trunc R} (a : t.Anchors)
    (f : R →+* S) (two : IsUnit (2:S)) (j : f t.q ^ 2=0) :
    f a.curve.A=1+240*f t.q ∧ f a.curve.B=1-504*f t.q := by
  rw [Cubic.A_map,Cubic.B_map,a.map_curve]
  exact (a.map f).profiles two j

namespace Path
open WeierstrassCurve

def universal (K : Type) [Field K] (H : Nat) : Trunc (Jet (Jet K H) H) :=
  ⟨Jet.X,H,Jet.X_pow⟩

structure Stage (K : Type) [Field K] (H : Nat) where
  W : Affine K
  i : K
  u : 12*i=1
  positive : 1≤H
  source : (universal K H).Anchors

theorem down_linear (h : 1≤H) (p : Jet R H) :
    Jet.down h p = Jet.X*Jet.C (Jet.coeff p 1)+Jet.C (Jet.const p) := by
  have e := congrArg (Jet.down h) (split p)
  have b := congrArg (Jet.down h) (split (tail p))
  rw [map_add,map_mul,Jet.down_X,Jet.down_C,tail_const] at b
  rw [map_add,map_mul,Jet.down_X,Jet.down_C,b,mul_add,←mul_assoc,←sq,
    show (Jet.X:Jet R 1)^2=0 from Jet.X_pow,zero_mul,zero_add] at e
  exact e

theorem unit1728 {i : R} (u : 12*i=1) : IsUnit (1728:R) :=
  IsUnit.of_mul_eq_one (i^3) (by grobner)

namespace Stage
variable (p : Stage K H)

def target : Affine (Jet K H) := curve H p.W p.i

def equation : Jet (Jet K H) H :=
  p.source.curve.A^3 * (Jet.C (Curve.cubic p.target).B)^2 -
    p.source.curve.B^2 * (Jet.C (Curve.cubic p.target).A)^3

theorem target_AB :
    Jet.const (Curve.cubic p.target).A=1 ∧ Jet.const (Curve.cubic p.target).B=1 :=
  curve_profiles _ p.u

theorem linear :
    initial p.positive p.equation=Jet.X*Jet.C (1728:K) := by
  have j : (Jet.X : Jet K 1)^2=0 := Jet.X_pow
  have e : initial p.positive (universal K H).q=Jet.X := initial_X _
  have ⟨a,b⟩ := p.source.profiles_map (initial p.positive)
    (Cubic.two_unit (twelve_map p.u Jet.C)) (by rw [e,j])
  rw [equation,map_sub,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    initial_C,initial_C,p.target_AB.1,p.target_AB.2,a,b,e,map_one,map_ofNat]
  grobner

theorem regular : Simple p.equation :=
  simple p.positive (unit1728 p.u).ne_zero p.linear

def t := (universal K H).map p.regular.substitution

def a : p.t.Anchors := p.source.map p.regular.substitution

theorem nome : p.t.q=argument p.equation := p.regular.sub_X

theorem origin : Jet.const p.t.q=0 := by rw [p.nome,p.regular.zero]

theorem response :
    p.a.curve.A^3 * (Curve.cubic p.target).B^2 -
    p.a.curve.B^2 * (Curve.cubic p.target).A^3=0 := by
  have e : p.regular.substitution (p.source.curve.A^3 * (Jet.C (Curve.cubic p.target).B)^2 -
      p.source.curve.B^2 * (Jet.C (Curve.cubic p.target).A)^3)=0 := p.regular.solved
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    Simple.sub_C,Simple.sub_C,Cubic.A_map,Cubic.B_map,p.source.map_curve] at e
  exact e

theorem a_AB : Jet.const p.a.curve.A=1 ∧ Jet.const p.a.curve.B=1 := by
  have e := p.a.profiles_map Jet.const (Cubic.two_unit p.u) (by rw [p.origin]; ring)
  simpa only [p.origin,mul_zero,add_zero,sub_zero] using e

theorem initial_nome : Jet.down p.positive p.t.q=Jet.X := by
  have q : (Jet.down p.positive p.t.q)^2=0 := by
    apply Jet.nil
    rw [Jet.const_down,p.origin]
  have x : (Jet.X:Jet K 1)^2=0 := Jet.X_pow
  have ⟨a,b⟩ := p.a.profiles_map (Jet.down p.positive)
    (Cubic.two_unit (twelve_map p.u Jet.C)) q
  have ⟨c,d⟩ := curve_jet p.W p.u p.positive
  have z := congrArg (Jet.down p.positive) p.response
  rw [map_sub,map_zero,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    a,b,target,c,d] at z
  apply (unit1728 (twelve_map p.u Jet.C)).mul_left_cancel
  grobner

theorem first : Jet.coeff p.t.q 1=1 := by
  apply unique_linear
  have e := p.initial_nome
  rw [down_linear,p.origin,map_zero,add_zero] at e
  rw [e,map_one,mul_one]

theorem split_nome : p.t.q=Jet.X*tail p.t.q ∧ Jet.const (tail p.t.q)=1 := by
  constructor
  · simpa only [p.origin,map_zero,add_zero] using split p.t.q
  · rw [tail_const,p.first]

theorem unit_nome : IsUnit (tail p.t.q) := by
  apply Jet.unit
  rw [p.split_nome.2]
  exact isUnit_one

end Stage
end Path
end
end ECDLP.Tate
