import Review.formal.TateFactors

/-!
# Matching the chart to all arithmetic seed values

Cancelling four is restricted to the auxiliary chart. The finite-field
seed formulas themselves remain the general Weierstrass secants. Once
the seeds agree, every recipe agrees, even when its output lies at infinity.
-/
namespace ECDLP.Tate.Curve
set_option autoImplicit false
open WeierstrassCurve ECDLP.Tate.Lattice
variable {I R : Type} [CommRing R]

theorem sec_from_ordinates (W : Affine R) (x y a b c : R)
    (four : IsUnit (4:R))
    (h : (4*(x+a+c)-(cubic W).lam)*(a-x)^2 =
      ((2*b+W.a₁*a+W.a₃)-(2*y+W.a₁*x+W.a₃))^2) :
    c*(x-a)^2=sec W x y a b := by
  apply four.mul_left_cancel
  simp only [cubic,b₂] at h
  unfold sec
  linear_combination h

namespace Alignment
variable [Fintype I] [DecidableEq I]
  {t : Trunc R} {A : t.Anchors} {W : Affine R} {d : Data I R}
  {U : I → Char R} {s r z k : R} (h : Alignment A W d U s r z k)
  (inv : R → R) (u : ∀ a, IsUnit a → a*inv a=1)
include h u

theorem x_eq (i : I) : s*A.x (U i) (inv (t.E2 (U i)))+z=d.X i := by
  have e := u _ (h.one i)
  have f := h.inv
  apply (h.r_unit.mul (h.one i)).mul_right_cancel
  rw [←h.x]
  unfold Trunc.Anchors.x
  grobner

theorem y_eq (i : I) :
    k*t.Y (U i) (inv (t.E2 (U i)))=2*d.Y i+W.a₁*d.X i+W.a₃ := by
  have e := u _ (h.one i)
  apply ((h.one i).pow 2).mul_right_cancel
  rw [h.y]
  unfold Trunc.Y
  grobner

theorem sec (i j : I) (ne : i≠j) :
    s*A.x (U i*U j) (inv (t.E2 (U i*U j)))+z =
      Curve.sec W (d.X i) (d.Y i) (d.X j) (d.Y j) * inv ((d.X i-d.X j)^2) := by
  have v := A.secant (U i) (U j) (u _ (h.one i)) (u _ (h.one j)) (u _ (h.two i j ne))
  have p := A.curve.change_secant (t:=z) h.square v
  rw [h.x_eq inv u i,h.x_eq inv u j,h.y_eq inv u i,h.y_eq inv u j,←h.curve] at p
  have q := sec_from_ordinates _ _ _ _ _ _ h.four p
  rw [←q,mul_assoc,u _ ((h.safe.gap i j ne).pow 2),mul_one]

def net (rank : I → Nat) :=
  A.model (monomial U) (diagonal (h.matrix inv u rank)) r z

theorem family (rank : I → Nat) : Family (cubic W) (h.net inv u rank) := by
  rw [h.curve]
  exact A.model_family (monomial_laws _) (diagonal_laws _) h.inv z

theorem admissible (rank : I → Nat) : Admissible (h.net inv u rank) := by
  intro v hv
  exact (bilinear_unit _ _ _).mul (h.r_unit.mul (h.signed _ hv))

theorem x_model (rank : I → Nat) (v : I → Int) (b : Lattice.Small v) :
    (h.net inv u rank v).h =
      (s*A.x (monomial U v) (inv (t.E2 (monomial U v)))+z)*(h.net inv u rank v).e := by
  apply Coordinate.scale_affine
  apply Coordinate.change_affine _ _ h.inv
  have e := u _ (h.signed _ b)
  simp only [Trunc.Anchors.coord,Trunc.Anchors.x]
  grobner

theorem single_e (rank : I → Nat) (i : I) : (h.net inv u rank (basis i)).e=d.c i := by
  simp only [net,Trunc.Anchors.model,Coordinate.scale,Coordinate.change,Trunc.Anchors.coord,
    monomial_basis,h.matrix_single]

theorem pair_e (rank : I → Nat) (inj : Function.Injective rank) (i j : I) (ne : i≠j) :
    (h.net inv u rank (basis i+basis j)).e=d.cp i j := by
  simp only [net,Trunc.Anchors.model,Coordinate.scale,Coordinate.change,Trunc.Anchors.coord,
    (monomial_laws U).add,monomial_basis,h.matrix_pair _ _ _ inj _ _ ne]

theorem matching (rank : I → Nat) (inj : Function.Injective rank) :
    Matches (d.seeds W inv) (h.net inv u rank) := by
  constructor
  · intro i
    apply Coordinate.ext
    · exact (h.single_e inv u rank i).symm
    · rw [h.x_model inv u rank _ (small_basis i),h.single_e inv u,monomial_basis,h.x_eq inv u]
      exact mul_comm _ _
  · intro i j ne
    apply Coordinate.ext
    · exact (h.pair_e inv u rank inj i j ne).symm
    · rw [h.x_model inv u rank _ (small_plus i j ne),h.pair_e inv u rank inj i j ne,
        (monomial_laws U).add,monomial_basis,monomial_basis,h.sec inv u i j ne]
      simp only [Data.seeds]
      ring

theorem evaluate (rank : I → Nat) (inj : Function.Injective rank)
    {v : I → Int} (a : Recipe I v) :
    a.eval (cubic W) (d.seeds W inv) inv = h.net inv u rank v :=
  a.correct (h.family inv u rank) (h.admissible inv u rank) (h.matching inv u rank inj) u

end Alignment
end ECDLP.Tate.Curve
