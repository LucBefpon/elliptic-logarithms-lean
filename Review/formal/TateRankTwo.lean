import Review.formal.TateRealize
import Review.formal.TateEvaluate
import Mathlib.Tactic.FinCases

/-!
# Rank-two normalization without using the discrete logarithm

The integer scalar relating the two points occurs only inside the proof of
existence. Both singleton and positive pair inputs are public point reads.
The same family supplies every large-index value and every marker gate.
-/
namespace ECDLP.Tate
set_option autoImplicit false
open ECDLP.Tate.Lattice
variable {K G H : Type} [Field K] [AddCommGroup G] [AddCommGroup H]

namespace Resolved
variable {C : Cubic K} {k : G → Coordinate K} {p : G →+ H}
  {c : H → H → K} {w F : G → K} (a : Resolved C k p c w F)
include a

theorem unit_iff (v : G) : IsUnit (k v).e ↔ p v≠0 := by
  rw [a.signed.square,isUnit_iff_ne_zero,pow_ne_zero_iff (by decide : 2≠0),Ne,a.F_zero]

theorem admissible {I : Type} (A : (I → Int) →+ G)
    (h : ∀ v, Lattice.Small v → p (A v)≠0) : Admissible (fun v => k (A v)) :=
  fun v hv => (a.unit_iff _).mpr (h v hv)

theorem pull {I : Type} [AddCommGroup I] (A : I →+ G) :
    Resolved C (fun v => k (A v)) (p.comp A) c (fun v => w (A v)) (fun v => F (A v)) where
  family := a.family.pull A (map_zero A) (map_neg A) (map_add A) (map_sub A)
  signed := ⟨fun _ => a.signed.square _,fun x y => by rw [map_add,map_sub,a.signed.det]⟩
  nonzero _ := a.nonzero _
  origin := by rw [map_zero,a.origin]
  at_zero _ := a.at_zero _
  away _ := a.away _
  root := a.root
  pair x y := by rw [map_add,map_sub]; exact a.pair _ _
end Resolved

namespace RankTwo
open Orbit

abbrev Index := Fin 2 → Int

def points (P Q : H) (i : Fin 2) := if i=0 then P else Q

def represent (P Q : H) : Index →+ H where
  toFun v := v 0 • P + v 1 • Q
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply,add_smul]; abel

def linear (r : Int) : Index →+ Int where
  toFun v := v 0 + v 1*r
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply]; ring

theorem represent_basis (P Q : H) (i : Fin 2) :
    represent P Q (basis i)=points P Q i := by
  fin_cases i <;> simp [represent,points,basis_apply]

theorem represent_eq (P : H) (r : Int) :
    integerImage P (linear r) = represent P (r • P) := by
  ext v
  simp [integerImage,linear,represent,add_smul,mul_smul]

def inputs (k : H → Coordinate K) (P Q : H) : Seeds (Fin 2) K where
  single i := k (points P Q i)
  pair i j := k (points P Q i + points P Q j)

theorem normalize (D : Int → Int → K) (h : Conditions D) (r : Int) :
    ∃ L : Index → K, Quadratic L ∧ (∀ v, L v≠0) ∧
      (∀ i, weight D (linear r) L (basis i)=1) ∧
      (∀ i j, i≠j → weight D (linear r) L (basis i+basis j)=1) := by
  let x := Char.powers (Units.mk0 (seq D r) (h.nonzero r))⁻¹
  let y := Char.powers ((Units.mk0 (seq D r) (h.nonzero r)) /
    (Units.mk0 (seq D (1+r)) (h.nonzero (1+r))))
  let L : Index → K := fun v => x (v 1*v 1) * y (v 0*v 1)
  have xp : x 1=(seq D r)⁻¹ := by simp [x,Char.powers_one]
  have yp : y 1=seq D r / seq D (1+r) := by simp [y,Char.powers_one]
  refine ⟨L,?_,?_,?_,?_⟩
  · let a := Pi.evalAddMonoidHom (fun _ : Fin 2 => Int) (0:Fin 2)
    let b := Pi.evalAddMonoidHom (fun _ : Fin 2 => Int) (1:Fin 2)
    exact (Quadratic.pair x b b).mul (Quadratic.pair y a b)
  · intro v
    exact mul_ne_zero (x.unit _).ne_zero (y.unit _).ne_zero
  · intro i
    fin_cases i <;> simp [weight,L,linear,basis_apply,x.zero,y.zero,Orbit.next,xp,h.nonzero]
  · intro i j ne
    have f : weight D (linear r) L (basis 0+basis 1)=1 := by
      simp only [weight,L,linear,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,basis_apply]
      simp [xp,yp,div_eq_mul_inv]
      calc
        _ = (seq D (1+r)*(seq D (1+r))⁻¹)*(seq D r*(seq D r)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (h.nonzero _),mul_inv_cancel₀ (h.nonzero _),one_mul]
    fin_cases i <;> fin_cases j
    · exact False.elim (ne rfl)
    · exact f
    · rw [add_comm]
      exact f
    · exact False.elim (ne rfl)

theorem small_ne (P Q : H) (a : P≠0) (b : Q≠0) (c : P+Q≠0) (d : P-Q≠0)
    (v : Index) (h : Lattice.Small v) : represent P Q v ≠ 0 := by
  have hh (i : Fin 2) : v i= -1 ∨ v i=0 ∨ v i=1 := by have := h.2 i; omega
  have m : -P+Q≠0 := by rw [show -P+Q= -(P-Q) by abel]; exact neg_ne_zero.mpr d
  have n : -P+-Q≠0 := by rw [show -P+-Q= -(P+Q) by abel]; exact neg_ne_zero.mpr c
  have nz : v 0=0 → v 1≠0 := fun x y => h.1 (funext (Fin.forall_fin_two.mpr ⟨x,y⟩))
  change v 0 • P+v 1 • Q≠0
  rcases hh 0 with f|f|f <;> rcases hh 1 with e|e|e <;>
    first | exact False.elim (nz f e) | simpa [f,e,←sub_eq_add_neg] using n |
      simpa [f,e,←sub_eq_add_neg] using m | simp [f,e,←sub_eq_add_neg,a,b,c,d]

variable [DecidableEq K] [DecidableEq H]
theorem scaled_family {C : Cubic K} {k : H → Coordinate K} {Y : H → K}
    (d : Secants C k Y) (P Q : H) (h : ∃ r : Int, Q=r • P) :
    ∃ w F : Index → K,
      Resolved C (Secants.scaled k (represent P Q) w) (represent P Q) (diff k Y) w F ∧
      Matches (inputs k P Q) (Secants.scaled k (represent P Q) w) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨L,l,u,s,t⟩ := normalize _ (d.conditions P) r
  have h := d.cyclic_family P (linear r) L l u
  dsimp only at h
  rw [represent_eq] at h
  refine ⟨_,_,h,?_⟩
  constructor
  · intro i
    simp [inputs,Secants.scaled,represent_basis,s,Coordinate.scale]
  · intro i j ne
    simp [inputs,Secants.scaled,map_add,represent_basis,t i j ne,Coordinate.scale]

theorem public_family {C : Cubic K} {k : H → Coordinate K} {Y : H → K}
    (d : Secants C k Y) (P Q : H) (h : ∃ r : Int, Q=r • P) :
    ∃ (z : Index → Coordinate K) (w F : Index → K),
      Resolved C z (represent P Q) (diff k Y) w F ∧ Matches (inputs k P Q) z := by
  obtain ⟨w,F,a,b⟩ := scaled_family d P Q h
  exact ⟨_,w,F,a,b⟩

end RankTwo
end ECDLP.Tate
