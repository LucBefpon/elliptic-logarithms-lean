import Review.formal.TateSeeds

/-!
# Choosing the quadratic scale from the arithmetic seed weights
An injective numbering chooses one off-diagonal position for each unordered
pair. All inverses are supplied by the same arithmetic routine as the
recipe evaluator and are taken only at units.
-/
namespace ECDLP.Tate
set_option autoImplicit false
open WeierstrassCurve ECDLP.Tate.Lattice
variable {I R : Type} [CommRing R]

namespace Lattice
variable [DecidableEq I]

/-- A triangular array encoding the prescribed singleton and pair scales. -/
def factors (rank : I → Nat) (a : I → Rˣ) (b : I → I → Rˣ) (i j : I) : Char R :=
  if i=j then Char.powers (a i)
  else if rank i < rank j then Char.powers (b i j / (a i*a j)) else trivialChar

variable [Fintype I]

theorem factors_single (rank : I → Nat) (a : I → Rˣ) (b : I → I → Rˣ) (i : I) :
    diagonal (factors rank a b) (basis i)=(a i:R) := by
  simp only [diagonal_basis,factors,ite_true,Char.powers_one]

theorem factors_pair (rank : I → Nat) (inj : Function.Injective rank)
    (a : I → Rˣ) (b : I → I → Rˣ) (sym : ∀ i j, b i j=b j i)
    (i j : I) (ne : i≠j) : diagonal (factors rank a b) (basis i+basis j)=(b i j:R) := by
  have e (x y : I) (h : rank x<rank y) :
      diagonal (factors rank a b) (basis x+basis y)=(b x y:R) := by
    have n : x≠y := fun r => h.ne (congrArg rank r)
    rw [diagonal_pair]
    simp only [factors,ite_true,ite_eq_right n,ite_eq_right n.symm,ite_eq_left h,
      ite_eq_right (not_lt.mpr h.le),Char.powers_one,trivialChar,one_mul]
    rw [show (a x:R) * ↑(b x y / (a x*a y)) * ↑(a y) =
        ↑(b x y / (a x*a y)) * ↑(a x*a y) by rw [Units.val_mul]; ring,
      ←Units.val_mul,div_mul_cancel]
  rcases (inj.ne ne).lt_or_gt with h|h
  · exact e i j h
  rw [add_comm,e j i h,sym]

end Lattice

namespace Curve
variable [Fintype I] [DecidableEq I]
variable {t : Trunc R} {A : t.Anchors} {W : Affine R} {d : Data I R} {U : I → Char R}

/-- A chart on which the ordinates have the specified sign. The abscissas
are translated by z and scaled by s, while the ordinates are scaled by k.
The denominator variable is r=s⁻¹. -/
structure Alignment (A : t.Anchors) (W : Affine R) (d : Data I R) (U : I → Char R)
    (s r z k : R) : Prop where
  inv : s*r=1
  square : k^2=s^3
  four : IsUnit (4 : R)
  curve : cubic W=A.curve.change s z
  safe : d.Safe
  sym : ∀ i j, d.cp i j=d.cp j i
  signed : ∀ v, Lattice.Small v → IsUnit (t.E2 (monomial U v))
  x : ∀ i, A.h (U i)+z*r*t.E2 (U i)=d.X i*(r*t.E2 (U i))
  y : ∀ i, (2*d.Y i+W.a₁*d.X i+W.a₃)*t.E2 (U i)^2= -k*t.half (U i*U i)

namespace Alignment
variable {s r z k : R} (h : Alignment A W d U s r z k)
    (inv : R → R) (u : ∀ a, IsUnit a → a*inv a=1)
include h

theorem one (i : I) : IsUnit (t.E2 (U i)) := by
  simpa only [monomial_basis] using h.signed _ (small_basis i)

theorem two (i j : I) (ne : i≠j) : IsUnit (t.E2 (U i*U j)) := by
  simpa only [(monomial_laws U).add,monomial_basis] using h.signed _ (small_plus i j ne)

omit [DecidableEq I] in
theorem r_unit : IsUnit r := IsUnit.of_mul_eq_one _ (by rw [mul_comm,h.inv])

include u
omit [Fintype I] [DecidableEq I] h in
def unitOf (a : R) (ha : IsUnit a) : Rˣ := ⟨a,inv a,u _ ha,by rw [mul_comm,u _ ha]⟩

def singleFactor (i : I) : Rˣ :=
  unitOf inv u (d.c i * inv (r*t.E2 (U i))) ((h.safe.single i).mul
    (IsUnit.of_mul_eq_one (r*t.E2 (U i)) (by rw [mul_comm,u _ (h.r_unit.mul (h.one i))])))

def pairFactor (i j : I) : Rˣ :=
  if ne : i≠j then
    unitOf inv u (d.cp i j * inv (r*t.E2 (U i*U j))) ((h.safe.pair i j ne).mul
      (IsUnit.of_mul_eq_one (r*t.E2 (U i*U j)) (by rw [mul_comm,u _ (h.r_unit.mul (h.two i j ne))])))
  else 1

theorem factor_sym (i j : I) : h.pairFactor inv u i j = h.pairFactor inv u j i := by
  by_cases ne : i=j
  · rw [ne]
  apply Units.ext
  simp only [pairFactor,dite_eq_left ne,dite_eq_left (Ne.symm ne),unitOf,h.sym i j,Char.mul_comm (U i)]

def matrix (rank : I → Nat) := factors rank (h.singleFactor inv u) (h.pairFactor inv u)

theorem matrix_single (rank : I → Nat) (i : I) :
    diagonal (h.matrix inv u rank) (basis i)*(r*t.E2 (U i))=d.c i := by
  rw [matrix,factors_single]
  change d.c i * inv _ * _ = _
  rw [mul_assoc,mul_comm (inv _),u _ (h.r_unit.mul (h.one i)),mul_one]

theorem matrix_pair (rank : I → Nat) (inj : Function.Injective rank)
    (i j : I) (ne : i≠j) :
    diagonal (h.matrix inv u rank) (basis i+basis j)*(r*t.E2 (U i*U j))=d.cp i j := by
  rw [matrix,factors_pair _ inj _ _ (h.factor_sym inv u) i j ne,pairFactor,dite_eq_left ne]
  change d.cp i j * inv _ * _ = _
  rw [mul_assoc,mul_comm (inv _),u _ (h.r_unit.mul (h.two i j ne)),mul_one]
end Alignment
end Curve
end ECDLP.Tate
