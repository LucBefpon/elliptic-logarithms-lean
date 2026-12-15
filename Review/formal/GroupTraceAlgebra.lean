import Review.formal.GroupFrobenius

/-!
The finite algebra for one auxiliary modulus. No irreducibility or
squarefreeness assumption on the denominator or ordinate polynomial.
The explicit basis and dimension are recorded for linear arithmetic.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {K L : Type*} [Field K] [Field L]

def quadratic (W : Affine R) (x : R) : R[X] :=
  X^2 + (C (W.a₁*x+W.a₃)*X + C (-(x^3+W.a₂*x^2+W.a₄*x+W.a₆)))

lemma quadratic_monic (W : Affine R) (x : R) : (quadratic W x).Monic := by
  apply monic_X_pow_add
  exact degree_linear_le.trans_lt (by decide)

lemma quadratic_degree [Nontrivial R] (W : Affine R) (x : R) :
    (quadratic W x).natDegree = 2 := by
  unfold quadratic
  rw [← add_assoc, ← one_mul (X^2 : R[X]), ← C_1]
  exact natDegree_quadratic one_ne_zero

lemma quadratic_eval (W : Affine R) (x : R) {S : Type*} [CommRing S]
    (f : R →+* S) (y : S) :
    (quadratic W x).eval₂ f y = 0 ↔ (W.map f).Equation (f x) y := by
  rw [equation_iff']
  simp only [quadratic, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_neg, map_add,
    map_neg, map_mul, map_pow, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    add_mul, ← add_assoc, sub_eq_add_neg]

namespace Auxiliary
variable (W : Affine K) (l : ℕ)

abbrev D := Ladder.denominator W l
abbrev Base := AdjoinRoot (D W l)
abbrev Ypoly := quadratic (W⁄(Base W l)) (AdjoinRoot.root (D W l))
abbrev A := AdjoinRoot (Ypoly W l)

def T : A W l := AdjoinRoot.of (Ypoly W l) (AdjoinRoot.root (D W l))
def Y : A W l := AdjoinRoot.root (Ypoly W l)

lemma root : (D W l).eval₂ (algebraMap K (A W l)) (T W l) = 0 := by
  rw [AdjoinRoot.algebraMap_eq', ← eval₂_map, T, eval₂_hom, eval_map,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, map_zero]

lemma equation : (W⁄(A W l)).Equation (T W l) (Y W l) := by
  have e : (W⁄(Base W l)).map (AdjoinRoot.of (Ypoly W l)) = W⁄(A W l) := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      AdjoinRoot.algebraMap_eq']
  rw [← e]
  exact (quadratic_eval (W⁄(Base W l)) (AdjoinRoot.root (D W l))
    (AdjoinRoot.of (Ypoly W l)) (Y W l)).mp (AdjoinRoot.eval₂_root (Ypoly W l))

variable {W l}

lemma base_nontrivial (h : 0 < (D W l).natDegree) : Nontrivial (Base W l) :=
  AdjoinRoot.nontrivial _ (fun e => h.ne'
    (natDegree_eq_of_degree_eq_some (n:=0) (by simpa using e)))

lemma nontrivial (h : 0 < (D W l).natDegree) : Nontrivial (A W l) := by
  let : Nontrivial (Base W l) := base_nontrivial h
  have m : (Ypoly W l).Monic := quadratic_monic _ _
  apply (AdjoinRoot.nontrivial_iff_of_monic m).mpr
  rw [degree_eq_natDegree m.ne_zero, show (Ypoly W l).natDegree = 2 from quadratic_degree _ _]
  decide

abbrev Index (W : Affine K) (l : ℕ) := Fin (D W l).natDegree × Fin (Ypoly W l).natDegree

def basis (h : 0 < (D W l).natDegree) : Module.Basis (Index W l) K (A W l) :=
  (AdjoinRoot.powerBasisAux (show D W l ≠ 0 from fun e => by simp [e] at h)).smulTower
    (AdjoinRoot.powerBasisAux' (show (Ypoly W l).Monic from quadratic_monic _ _))

lemma finite (h : 0 < (D W l).natDegree) : Module.Finite K (A W l) :=
  Module.Finite.of_basis (basis h)

lemma dim (W : Affine K) (large : 1 < l) (nz : (l:K) ≠ 0) :
    Fintype.card (Index W l) = (l^2-1)*2 := by
  let : Nontrivial (Base W l) := base_nontrivial (Ladder.denominator_positive W large nz)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    show (Ypoly W l).natDegree = 2 from quadratic_degree _ _,
    show (D W l).natDegree = _ from Ladder.denominator_degree W (by omega) nz]

variable [Algebra K L] (φ : A W l →ₐ[K] L)

lemma root_image :
    (D W l).eval₂ (algebraMap K L) (φ (T W l)) = 0 := by
  have e : φ.toRingHom.comp (algebraMap K (A W l)) = algebraMap K L :=
    RingHom.ext (fun a => φ.commutes a)
  rw [← e, ← eval₂_map]
  change eval₂ φ.toRingHom (φ.toRingHom (T W l)) _ = 0
  rw [eval₂_hom, eval_map, root, map_zero]

lemma equation_image : (W⁄L).Equation (φ (T W l)) (φ (Y W l)) := by
  have e := congrArg φ (((W⁄(A W l)).equation_iff _ _).mp (equation W l))
  rw [equation_iff]
  simpa [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange] using e

variable [W.IsElliptic]

def point : (W⁄L).Point := Point.some (φ (T W l)) (φ (Y W l))
  (equation_iff_nonsingular.mp (equation_image φ))

lemma point_ne_zero : point φ ≠ 0 := Point.some_ne_zero _

lemma torsion [DecidableEq L] (pos : 0 < l) : l • point φ = 0 :=
  (root_iff (equation_iff_nonsingular.mp (equation_image φ)) pos).mp (root_image φ)

end Auxiliary
end ECDLP.GroupReduction.Trace
