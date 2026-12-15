import Review.formal.TateProfiles
import Review.formal.TateStreamCoeff

/-!
# Auxiliary jet operations and a uniform one-variable equation solver
We use one jet variable for the deformation and a second, outer variable
for a scalar equation. The latter may be the nome, a square-root increment
or an increment to one of the multiplicative arguments.
-/
namespace ECDLP.Tate.Path
set_option autoImplicit false
noncomputable section
open Polynomial
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {H : Nat}

def tail (x : Jet R H) : Jet R H := Jet.mk (Jet.rep x).divX

theorem split (x : Jet R H) : x=Jet.X*tail x+Jet.C (Jet.const x) := by
  have e := congrArg (Jet.mk : R[X] →+* Jet R H) (X_mul_divX_add (Jet.rep x))
  rw [map_add,map_mul,Jet.mk_X,Jet.mk_C,Jet.mk_rep] at e
  exact e.symm.trans (by rw [←Jet.coeff_zero]; rfl)

theorem tail_const (x : Jet R H) : Jet.const (tail x)=Jet.coeff x 1 := by
  rw [tail,Jet.const_mk,coeff_divX]
  rfl

def invert (inv : R → R) (x : Jet R H) :=
  let y := Jet.C (inv (Jet.const x))
  y * Inversion.geometric H (1-y*x)

theorem invert_eq {inv : R → R} (u : ∀ a, IsUnit a → a*inv a=1)
    (x : Jet R H) (hx : IsUnit x) : x*invert inv x=1 := by
  let y : Jet R H := Jet.C (inv (Jet.const x))
  have e : Jet.const (1-y*x)=0 := by
    rw [map_sub,map_one,map_mul,mul_comm,show Jet.const y=inv (Jet.const x) from Jet.const_C _,
      u _ (Jet.unit_iff.mp hx),sub_self]
  have t := Inversion.geometric_mul H (1-y*x)
  rw [sub_sub_cancel,Jet.nil _ e,sub_zero] at t
  change x*(y*_) = _
  rw [←mul_assoc,mul_comm x y,t]

def inv (x : Jet K H) := invert (·⁻¹) x

theorem inv_eq (x : Jet K H) (h : IsUnit x) : x*inv x=1 :=
  invert_eq (fun _ u => mul_inv_cancel₀ u.ne_zero) _ h

def outerInv (x : Jet (Jet K H) H) := invert inv x

theorem outerInv_eq (x : Jet (Jet K H) H) (h : IsUnit x) : x*outerInv x=1 :=
  invert_eq inv_eq _ h

theorem const_inv {x : Jet K H} (h : Jet.const x=1) : Jet.const (inv x)=1 := by
  have e := congrArg Jet.const (inv_eq x (Jet.unit (h.symm ▸ isUnit_one)))
  rw [map_mul,map_one,h,one_mul] at e
  exact e

theorem first_order (x : Jet R 1) : x=Jet.X*Jet.C (Jet.coeff x 1)+Jet.C (Jet.const x) := by
  have e := split x
  have a := split (tail x)
  rw [tail_const] at a
  rw [a,mul_add,←mul_assoc,←sq,show (Jet.X:Jet R 1)^2=0 from Jet.X_pow,zero_mul,zero_add] at e
  exact e

theorem unique_linear {a b : R} (h : Jet.X*Jet.C a=(Jet.X:Jet R 1)*Jet.C b) : a=b := by
  have e : (Jet.mk (X*C a) : Jet R 1)=Jet.mk (X*C b) := by simpa only [map_mul,Jet.mk_X,Jet.mk_C] using h
  have s := (Jet.mk_eq_mk _ _).mp e 1 le_rfl
  simpa only [coeff_X_mul,coeff_C,ite_true] using s

/-- Reduce the coefficients to their constants and keep the first-order
part of the outer jet. -/
def initial (h : 1≤H) : Jet (Jet K H) H →+* Jet K 1 :=
  Jet.lift (Jet.C.comp Jet.const) Jet.X (pow_eq_zero_of_le (Nat.succ_le_succ h) Jet.X_pow)

@[simp] theorem initial_X (h : 1≤H) : initial (K:=K) h Jet.X=Jet.X := Jet.lift_X ..

@[simp] theorem initial_C (h : 1≤H) (x : Jet K H) : initial h (Jet.C x)=Jet.C (Jet.const x) :=
  Jet.lift_C ..

theorem initial_const (h : 1≤H) (F : Jet (Jet K H) H) :
    Jet.const (initial h F)=Jet.const (Jet.const F) := by
  have e := congrArg (initial h) (split F)
  rw [map_add,map_mul,initial_X,initial_C] at e
  rw [e]
  simp

theorem initial_coeff (h : 1≤H) (F : Jet (Jet K H) H) :
    initial h F=Jet.X*Jet.C (Jet.const (Jet.coeff F 1))+Jet.C (Jet.const (Jet.const F)) := by
  have e := congrArg (initial h) (split F)
  have a := congrArg (initial h) (split (tail F))
  rw [map_add,map_mul,initial_X,initial_C,tail_const] at a
  rw [map_add,map_mul,initial_X,initial_C,a,mul_add,←mul_assoc,←sq,
    show (Jet.X:Jet K 1)^2=0 from Jet.X_pow,zero_mul,zero_add] at e
  exact e

structure Simple (F : Jet (Jet K H) H) : Prop where
  origin : Jet.const (Jet.const F)=0
  linear : Jet.const (Jet.coeff F 1) ≠ 0

theorem simple {F : Jet (Jet K H) H} (h : 1≤H) {d : K} (nz : d≠0)
    (e : initial h F=Jet.X*Jet.C d) : Simple F := by
  have z : Jet.const (Jet.const F)=0 := by rw [←initial_const h,e]; simp
  rw [initial_coeff,z,map_zero,add_zero] at e
  exact ⟨z,by rw [unique_linear e]; exact nz⟩

def argument (F : Jet (Jet K H) H) := Inversion.revert F (inv (Jet.coeff F 1))

namespace Simple
variable {F : Jet (Jet K H) H} (h : Simple F)
include h

theorem zero : Jet.const (argument F)=0 := by
  obtain ⟨x,hx⟩ := Inversion.revert_dvd F (inv (Jet.coeff F 1)) (Jet.nil _ h.origin)
  rw [argument,hx,map_mul,h.origin,zero_mul]

theorem nil : argument F^(H+1)=0 := Inversion.revert_nil _ _ (Jet.nil _ h.origin)

def substitution : Jet (Jet K H) H →+* Jet K H :=
  Jet.lift (RingHom.id _) (argument F) h.nil

@[simp] theorem sub_C (x : Jet K H) : h.substitution (Jet.C x)=x := Jet.lift_C ..
@[simp] theorem sub_X : h.substitution Jet.X=argument F := Jet.lift_X ..

theorem solved : h.substitution F=0 :=
  Inversion.revert_eq (inv_eq _ (Jet.unit (isUnit_iff_ne_zero.mpr h.linear))) (Jet.nil _ h.origin)

end Simple
end
end ECDLP.Tate.Path
