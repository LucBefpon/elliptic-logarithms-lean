import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Truncated coefficient arithmetic

A jet of order H retains coefficients 0 through H inclusive. All
maps here are over arbitrary commutative rings, unless a hypothesis
to the contrary is explicitly present.
-/

namespace ECDLP
open Polynomial
set_option autoImplicit false
noncomputable section
abbrev Jet (R : Type) [CommRing R] (H : ℕ) :=
  AdjoinRoot (Polynomial.X^(H+1) : R[X])

namespace Jet
variable {R S : Type} [CommRing R] [CommRing S] {H N : ℕ}

def mk : R[X] →+* Jet R H := AdjoinRoot.mk _
def C : R →+* Jet R H := AdjoinRoot.of _
def X : Jet R H := AdjoinRoot.root _
def rep (x : Jet R H) : R[X] := AdjoinRoot.modByMonicHom (monic_X_pow _) x
def coeff (x : Jet R H) (n : ℕ) := (rep x).coeff n

@[simp] theorem mk_C (r : R) : mk (Polynomial.C r) = (C r : Jet R H) := AdjoinRoot.mk_C _
@[simp] theorem mk_X : mk Polynomial.X = (X : Jet R H) := rfl
@[simp] theorem X_pow : (X : Jet R H)^(H+1) = 0 := by
  rw [←mk_X,←map_pow]
  exact AdjoinRoot.mk_self

@[simp] theorem mk_rep (x : Jet R H) : mk (rep x) = x :=
  AdjoinRoot.mk_leftInverse (monic_X_pow _) x

theorem rep_mk (p : R[X]) :
    rep (mk p : Jet R H) = p %ₘ Polynomial.X^(H+1) :=
  AdjoinRoot.modByMonicHom_mk _ _

theorem mk_eq_mk (p q : R[X]) :
    (mk p : Jet R H) = mk q ↔ ∀ j ≤ H, p.coeff j = q.coeff j := by
  simp only [mk,AdjoinRoot.mk_eq_mk,X_pow_dvd_iff,Nat.lt_succ_iff,
    coeff_sub,sub_eq_zero]

theorem coeff_mk (p : R[X]) {j : ℕ} (h : j ≤ H) :
    coeff (mk p : Jet R H) j = p.coeff j :=
  (mk_eq_mk _ _).mp (mk_rep (mk p : Jet R H)) j h

theorem rep_small [Nontrivial R] (x : Jet R H) : (rep x).natDegree ≤ H := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  change (rep (mk p : Jet R H)).natDegree ≤ H
  rw [rep_mk]
  have h := degree_modByMonic_lt p (monic_X_pow (H+1))
  rw [degree_X_pow] at h
  by_cases z : p %ₘ Polynomial.X^(H+1) = 0
  · simp [z]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt z).mpr h)

theorem rep_low [Nontrivial R] (p : R[X]) (h : p.natDegree ≤ H) :
    rep (mk p : Jet R H) = p := by
  rw [rep_mk,modByMonic_eq_self_iff (monic_X_pow _),degree_X_pow]
  exact degree_lt_degree (by simpa using h : p.natDegree < (Polynomial.X^(H+1) : R[X]).natDegree)
    |>.trans_le (degree_X_pow _).le

theorem hom_mk (f : Jet R H →+* S) (p : R[X]) :
    f (mk p) = p.eval₂ (f.comp C) (f X) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,eval₂_add]
  | monomial n a => simp [←C_mul_X_pow_eq_monomial]

def lift (f : R →+* S) (t : S) (h : t^(H+1)=0) : Jet R H →+* S :=
  AdjoinRoot.lift f t (by rw [eval₂_pow,eval₂_X,h])

@[simp] theorem lift_mk (f : R →+* S) (t : S) (h : t^(H+1)=0) (p : R[X]) :
    lift f t h (mk p) = p.eval₂ f t := AdjoinRoot.lift_mk _ _

@[simp] theorem lift_C (f : R →+* S) (t : S) (h : t^(H+1)=0) (x : R) :
    lift f t h (C x) = f x := by rw [←mk_C,lift_mk,eval₂_C]

@[simp] theorem lift_X (f : R →+* S) (t : S) (h : t^(H+1)=0) :
    lift f t h X = t := by rw [←mk_X,lift_mk,eval₂_X]

def const : Jet R H →+* R := lift (RingHom.id R) 0 (by simp)

@[simp] theorem const_C (x : R) : const (C x : Jet R H) = x := lift_C ..
@[simp] theorem const_X : const (X : Jet R H) = 0 := lift_X ..

@[simp] theorem const_mk (p : R[X]) : const (mk p : Jet R H) = p.coeff 0 := by
  rw [const,lift_mk,eval₂_at_zero]; rfl

theorem coeff_zero (x : Jet R H) : coeff x 0 = const x := by
  rw [←mk_rep x,const_mk,coeff_mk _ (Nat.zero_le _)]

def down (h : N ≤ H) : Jet R H →+* Jet R N :=
  lift C X (pow_eq_zero_of_le (Nat.succ_le_succ h) X_pow)

@[simp] theorem down_C (h : N ≤ H) (r : R) : down h (C r) = C r := lift_C ..
@[simp] theorem down_X (h : N ≤ H) : down h (X : Jet R H) = X := lift_X ..

@[simp] theorem down_mk (h : N ≤ H) (p : R[X]) : down h (mk p) = mk p := by
  rw [down,lift_mk]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval₂_add,hp,hq]
  | monomial n a => simp [←C_mul_X_pow_eq_monomial]

@[simp] theorem const_down (h : N ≤ H) (x : Jet R H) : const (down h x) = const x := by
  rw [←mk_rep x,down_mk,const_mk,const_mk]

theorem vanish (x : Jet R H) (h : const x=0) : ∃ y, x=X*y := by
  obtain ⟨p,hp⟩ := X_dvd_iff.mpr (show (rep x).coeff 0=0 from (coeff_zero x).trans h)
  exact ⟨mk p,by rw [←mk_X,←map_mul,←hp,mk_rep]⟩

theorem nil (x : Jet R H) (h : const x=0) : x^(H+1) = 0 := by
  obtain ⟨y,rfl⟩ := vanish x h
  rw [mul_pow,X_pow,zero_mul]

theorem unit {x : Jet R H} (h : IsUnit (const x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := h.exists_right_inv
  have v : IsNilpotent (x * C y - 1) := ⟨H+1,nil _ (by simp [hy])⟩
  have u := v.isUnit_one_add
  rw [add_sub_cancel] at u
  exact isUnit_of_mul_isUnit_left u

theorem unit_iff {x : Jet R H} : IsUnit x ↔ IsUnit (const x) := ⟨fun h => h.map const,unit⟩

end Jet
end
end ECDLP
