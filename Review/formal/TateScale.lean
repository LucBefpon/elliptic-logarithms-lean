import Review.formal.TateSpecialize
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring

/-!
# Quadratic normalizations and Laurent monomials on a lattice

The units for the diagonal and pair terms are independent. Their products
provide the exact change of normalization, without taking square roots.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {R G I : Type} [CommRing R] [AddCommGroup G]

namespace Char
def powers (c : Rˣ) : Char R where
  val n := (c^n : Rˣ)
  zero := by simp
  add i j := by simp [zpow_add]

theorem powers_one (c : Rˣ) : powers c 1=(c:R) := by simp [powers]

theorem unit (x : Char R) (n : Int) : IsUnit (x n) :=
  ⟨⟨x n,x (-n),x.inv n,by rw [_root_.mul_comm,x.inv]⟩,rfl⟩
end Char

namespace Quadratic

theorem pair (x : Char R) (f g : G →+ Int) :
    Quadratic (fun p => x (f p*g p)) := by
  constructor
  · simp [x.zero]
  · intro p
    simp
  · intro p
    simp only [map_add,x.natPow]
    congr 1
    ring
  · intro p q
    simp only [map_add,map_sub,x.natPow,←x.add]
    congr 1
    ring
  · intro p q r
    simp only [map_add,map_sub,←x.add]
    congr 1
    ring
  · intro p q r
    simp only [map_add,←x.add]
    congr 1
    ring

theorem mul {L M : G → R} (h : Quadratic L) (k : Quadratic M) :
    Quadratic (fun v => L v*M v) where
  origin := by rw [h.origin,k.origin,one_mul]
  even v := by rw [h.even,k.even]
  double v := by rw [h.double,k.double,mul_pow]
  add p q := by
    rw [mul_pow,mul_pow]
    calc
      _ = (L (p+q)*L (p-q))*(M (p+q)*M (p-q)) := by ring
      _ = _ := by rw [h.add,k.add]; ring
  left p q r := by
    calc
      _ = (L (p+q+r)*L p*L (q-r))*(M (p+q+r)*M p*M (q-r)) := by ring
      _ = _ := by rw [h.left,k.left]; ring
  right p q r := by
    calc
      _ = (L (p+q+r)*L q*L p*L r)*(M (p+q+r)*M q*M p*M r) := by ring
      _ = _ := by rw [h.right,k.right]; ring

theorem product (s : Finset I) (L : I → G → R) (h : ∀ i, Quadratic (L i)) :
    Quadratic (fun v => ∏ i ∈ s, L i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; constructor <;> intros <;> simp
  | @insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih

end Quadratic

namespace Lattice
variable [Fintype I]

def monomial (U : I → Char R) (v : I → Int) : Char R where
  val k := ∏ i, U i (v i*k)
  zero := by simp [Char.zero]
  add i j := by simp only [mul_add,Char.add,Finset.prod_mul_distrib]

theorem monomial_laws (U : I → Char R) : UnitsAt (monomial U) := by
  constructor
  · apply Char.ext
    intro i
    simp [monomial,trivialChar,Char.zero]
  · intro p
    apply Char.ext
    intro i
    simp [monomial,Char.rev]
  · intro p q
    apply Char.ext
    intro i
    simp [monomial,add_mul,Char.add,Char.mul_val,Finset.prod_mul_distrib]
  · intro p q
    apply Char.ext
    intro i
    simp [monomial,sub_eq_add_neg,add_mul,Char.add,Char.mul_val,Char.rev_val,
      Finset.prod_mul_distrib]

def bilinear (X : I → I → Char R) (u v : I → Int) :=
  ∏ i, ∏ j, X i j (u i*v j)

def diagonal (X : I → I → Char R) (v : I → Int) := bilinear X v v

theorem diagonal_laws (X : I → I → Char R) : Quadratic (diagonal X) := by
  unfold diagonal bilinear
  apply Quadratic.product
  intro i
  apply Quadratic.product
  intro j
  exact Quadratic.pair (X i j) (Pi.evalAddMonoidHom (fun _ : I => Int) i)
    (Pi.evalAddMonoidHom (fun _ : I => Int) j)

theorem bilinear_unit (X : I → I → Char R) (u v : I → Int) :
    IsUnit (bilinear X u v) := by
  have h : bilinear X u v * bilinear X (-u) v = 1 := by
    simp only [bilinear,←Finset.prod_mul_distrib,Pi.neg_apply,neg_mul,Char.inv,Finset.prod_const_one]
  exact ⟨⟨_,_,h,by rw [mul_comm,h]⟩,rfl⟩

theorem bilinear_add_left (X : I → I → Char R) (u v w : I → Int) :
    bilinear X (u+v) w = bilinear X u w*bilinear X v w := by
  simp only [bilinear,Pi.add_apply,add_mul,Char.add,Finset.prod_mul_distrib]

theorem bilinear_add_right (X : I → I → Char R) (u v w : I → Int) :
    bilinear X u (v+w) = bilinear X u v*bilinear X u w := by
  simp only [bilinear,Pi.add_apply,mul_add,Char.add,Finset.prod_mul_distrib]

variable [DecidableEq I]

def basis (i : I) : I → Int := Pi.single i 1

omit [Fintype I] in
theorem basis_apply (i j : I) : basis i j=if j=i then 1 else 0 := Pi.single_apply _ _ _

theorem monomial_basis (U : I → Char R) (i : I) : monomial U (basis i)=U i := by
  apply Char.ext
  intro k
  dsimp only [monomial]
  rw [Finset.prod_eq_single i]
  · simp [basis_apply]
  · intro j _ h
    simp [basis_apply,h,Char.zero]
  · simp

theorem bilinear_basis (X : I → I → Char R) (i j : I) :
    bilinear X (basis i) (basis j) = X i j 1 := by
  unfold bilinear
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp [basis_apply]
    · intro k _ h
      simp [basis_apply,h,Char.zero]
    · simp
  · intro k _ h
    simp [basis_apply,h,Char.zero]
  · simp

theorem diagonal_basis (X : I → I → Char R) (i : I) :
    diagonal X (basis i) = X i i 1 := bilinear_basis _ _ _

theorem diagonal_pair (X : I → I → Char R) (i j : I) :
    diagonal X (basis i+basis j) = X i i 1*X i j 1*(X j i 1*X j j 1) := by
  simp only [diagonal,bilinear_add_left,bilinear_add_right,bilinear_basis]
  ring

end Lattice
end ECDLP.Tate
