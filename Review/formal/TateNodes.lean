import Review.formal.TateOrdinate

/-!
# Signed-subset freedom on all auxiliary branches
The condition is imposed only on the initial multiplicative nodes. It
persists along the deformation and after any subset of sign reversals.
-/
namespace ECDLP.Tate
set_option autoImplicit false
noncomputable section
open ECDLP.Tate.Lattice
variable {K R I : Type} [Field K] [CommRing R] {H : Nat}

theorem Char.eq_one_value {x y : Char R} (h : x 1=y 1) : x=y := by
  have hn : x (-1)=y (-1) := by
    apply (x.unit 1).mul_left_cancel
    rw [x.inv,h,y.inv]
  apply Char.ext
  intro i
  induction i using Int.induction_on with
  | zero => rw [x.zero,y.zero]
  | succ i ih => rw [x.add,y.add,ih,h]
  | pred i ih => rw [sub_eq_add_neg,x.add,y.add,ih,hn]

namespace Path
namespace Node
variable (a : Node K)
def unitVal := Units.mk0 a.h a.nz

def char := Char.powers a.unitVal

theorem char_one : a.char 1=a.h := Char.powers_one _

theorem char_b : a.char.b=a.b := by
  simp [Char.b,Char.delta,char,Char.powers,unitVal,b,gap]

end Node

variable [Fintype I]

def Independent (a : I → Node K) :=
  ∀ v, Lattice.Small v → monomial (fun i => (a i).char) v 2≠1

def signed (sign : I → Bool) (v : I → Int) (i : I) := if sign i then v i else -v i

omit [Fintype I] in
theorem signed_small (sign : I → Bool) {v : I → Int} (h : Lattice.Small v) :
    Lattice.Small (signed sign v) := by
  constructor
  · intro z
    apply h.1
    funext i
    have e := congrFun z i
    simp only [signed,Pi.zero_apply] at e
    split at e
    · exact e
    · exact neg_eq_zero.mp e
  · intro i
    have e := h.2 i
    simp only [signed]
    split <;> omega

namespace Stage
variable (p : Stage K H) (a : I → Node K) (x : I → K) (sign : I → Bool)

def args (i : I) := p.arg (a i) (x i) (sign i)

omit [Fintype I] in
theorem arg_const (i : I) :
    (p.args a x sign i).map Jet.const =
      if sign i then (a i).char else (a i).char.rev := by
  have e : (p.U (a i) (x i)).map Jet.const=(a i).char := by
    apply Char.eq_one_value
    rw [←Char.map_val,p.U_const,Node.char_one]
  unfold args arg
  split <;> simp only [Char.map_rev,e]

theorem monomial_const (v : I → Int) :
    Jet.const (monomial (p.args a x sign) v 2)=
      monomial (fun i => (a i).char) (signed sign v) 2 := by
  simp only [monomial,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Char.map_val,p.arg_const,signed]
  split
  · rfl
  · rw [Char.rev_val,neg_mul]

theorem signed_unit (h : Independent a) (v : I → Int) (b : Lattice.Small v) :
    IsUnit (p.t.E2 (monomial (p.args a x sign) v)) := by
  apply Trunc.E2_unit
  apply Jet.unit
  rw [map_sub,map_one,p.monomial_const]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h _ (signed_small sign b)).symm)
end Stage

namespace Independent
variable [DecidableEq I] {a : I → Node K} (h : Independent a)
include h

theorem distinct (i j : I) (ne : i≠j) : (a i).b≠(a j).b := by
  have e := h _ (Curve.small_plus i j ne)
  have f := h _ (Curve.small_minus i j ne)
  rw [(monomial_laws _).add,monomial_basis,monomial_basis] at e
  rw [(monomial_laws _).sub,monomial_basis,monomial_basis] at f
  have u := Char.delta_unit _ (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr e.symm))
  have v := Char.delta_unit _ (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr f.symm))
  have k := (u.mul v).ne_zero
  rw [Char.delta_product,Node.char_b,Node.char_b] at k
  exact sub_ne_zero.mp k

theorem starts (r : K) (i j : I) (ne : i≠j) : (a i).start r ≠ (a j).start r := by
  intro e
  exact h.distinct _ _ ne (inv_injective (add_left_cancel e))

end Independent

end Path
end
end ECDLP.Tate
