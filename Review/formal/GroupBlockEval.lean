import Review.formal.GroupBlockRing
import Review.formal.GroupTraceDegree

/-!
Coefficient extraction in a truncated power basis, followed by a second
dense quotient with the actual denominator as defining relation.
-/
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve

namespace Block
variable {R : Type*} [CommRing R] {n : ℕ} {c : Vector R (n+1)}

lemma sum_coeff (P : R[X]) (j : Fin (n+1)) :
    (∑ i ∈ Finset.range (n+1), algebraMap R (Block c) (P.coeff i) * root c ^ i).get j =
      P.coeff j.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [← Algebra.smul_def, pow_lt, mul_ite]

lemma get_eval {P : R[X]} (lt : P.natDegree < n+1) (j : Fin (n+1)) :
    (P.eval₂ (algebraMap R (Block c)) (root c)).get j = P.coeff j.val := by
  rw [eval₂_eq_sum_range' _ lt]
  exact sum_coeff _ _

lemma tower {S : Type*} [CommRing S] [Algebra S R] (a : S) :
    algebraMap S (Block c) a = algebraMap R (Block c) (algebraMap S R a) := by
  rw [Algebra.algebraMap_eq_smul_one, lift_smul, Algebra.algebraMap_eq_smul_one (R:=R)]

lemma annihilation {K : Type*} [Field K] {r : Vector K (n+1)} {P : K[X]}
    (degree : P.natDegree = n+1)
    (rule : ∀ i : Fin (n+1), r[i.val] = -P.coeff i.val / P.coeff (n+1)) :
    P.eval₂ (algebraMap K (Block r)) (root r) = 0 := by
  have nz : P.coeff (n+1) ≠ 0 := by
    rw [← degree, coeff_natDegree, leadingCoeff_ne_zero]
    intro e
    simp [e] at degree
  rw [eval₂_eq_sum_range, degree, Finset.sum_range_succ, relation]
  ext i
  rw [get_add, sum_coeff, ← Algebra.smul_def, get_smul, get_make, rule,
    smul_eq_mul, mul_div_cancel₀ _ nz, add_neg_cancel, get_zero]

end Block

namespace Dense
variable {K : Type*} [Field K]

lemma evaluate (W : WeierstrassCurve K) {R : Type*} [CommRing R] (f : K →+* R)
    (l : ℕ) (x : R) :
    (Ladder.denominator W l).eval₂ f x = Ladder.pair (W.map f) x l 1 := by
  have h := Ladder.map_pair (eval₂RingHom f x) (W.map C) X l
  have e : (W.map C).map (eval₂RingHom f x) = W.map f := by ext <;> simp
  rw [e, show (eval₂RingHom f x) X = x from eval₂_X ..] at h
  exact congrFun h 1

variable (W : Affine K) (l : ℕ)

/-- A temporary quotient by X^(l²+1). -/
def truncation (K : Type*) [Field K] (l : ℕ) : Vector K (l^2+1) :=
  Vector.replicate _ 0

def packed : Block (truncation K l) :=
  Ladder.pair (W.map (algebraMap K (Block (truncation K l))))
    (Block.root (truncation K l)) l 1

lemma packed_get (pos : 0 < l) (i : Fin (l^2+1)) :
    (packed W l).get i = (Ladder.denominator W l).coeff i.val := by
  have h := (Ladder.pair_shape W l pos).e.bound
  unfold packed
  rw [← evaluate]
  exact Block.get_eval (show (Ladder.denominator W l).natDegree < l^2+1 from
    h.trans_lt (by omega)) _

/-- Normalize the defining polynomial by its top coefficient. -/
def relation : Vector K (l^2-2+1) :=
  let a := packed W l
  let t := (a.get ⟨l^2-1,by omega⟩)⁻¹
  Vector.ofFn fun i => -(a.get ⟨i.val,by omega⟩)*t

abbrev Base := Block (relation W l)
def x : Base W l := Block.root (relation W l)

lemma base_root (large : 1 < l) (nz : (l:K) ≠ 0) :
    (Ladder.denominator W l).eval₂ (algebraMap K (Base W l)) (x W l) = 0 := by
  have sq : 1 < l^2 := one_lt_pow₀ large (by decide : (2:ℕ) ≠ 0)
  have e : l^2-2+1 = l^2-1 := by omega
  apply Block.annihilation
  · rw [Ladder.denominator_degree W (by omega) nz, e]
  · intro i
    simp only [relation, Vector.getElem_ofFn, packed_get W l (by omega), div_eq_mul_inv, e]

end Dense
end ECDLP.GroupReduction.Trace
