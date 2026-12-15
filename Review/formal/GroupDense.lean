import Review.formal.GroupBlockEval
import Review.formal.GroupBlockFrame
import Review.formal.GroupFrobenius

/-!
An executable two-level coefficient representation of the auxiliary
algebra. The image of the two generators in any field specialization is
an honest nonzero torsion point for every admissible auxiliary prime.
-/
namespace ECDLP.GroupReduction.Trace.Dense
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {K L : Type*} [Field K] [Field L] {n l : ℕ}

def ordinateRule (W : Affine K) (c : Vector K (n+1)) : Vector (Block c) 2 :=
  let V := W⁄(Block c)
  let z := Block.root c
  #v[z^3 + V.a₂*z^2 + V.a₄*z + V.a₆, -(V.a₁*z + V.a₃)]

abbrev Extension (W : Affine K) (c : Vector K (n+1)) := Block (ordinateRule W c)
abbrev Index (n : ℕ) := Fin 2 × Fin (n+1)

def T (W : Affine K) (c : Vector K (n+1)) : Extension W c :=
  algebraMap (Block c) (Extension W c) (Block.root c)

def Y (W : Affine K) (c : Vector K (n+1)) : Extension W c :=
  Block.root (ordinateRule W c)

def frame (W : Affine K) (c : Vector K (n+1)) : Gauss.Frame (Index n) K (Extension W c) :=
  Block.nested (ordinateRule W c) (Block.frame c)

def indices (n : ℕ) : List (Index n) :=
  List.finRange 2 ×ˢ List.finRange (n+1)

lemma covers (n : ℕ) : ∀ i, i ∈ indices n :=
  fun _ => List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

lemma count (n : ℕ) : (indices n).length = 2*(n+1) := by
  rw [indices, List.length_product, List.length_finRange, List.length_finRange]

variable {W : Affine K} {c : Vector K (n+1)}

lemma relation_two {R : Type*} [CommRing R] (d : Vector R 2) :
    Block.root d ^ 2 = algebraMap R (Block d) d[0] + algebraMap R (Block d) d[1]*Block.root d := by
  have h := Block.relation_sum (c:=d)
  simpa [Fin.sum_univ_two] using h

lemma quadratic_equation {R : Type*} [CommRing R] (V : Affine R) (z : R) (d : Vector R 2)
    (h0 : d[0] = z^3+V.a₂*z^2+V.a₄*z+V.a₆) (h1 : d[1] = -(V.a₁*z+V.a₃)) :
    (V.map (algebraMap R (Block d))).Equation (algebraMap R (Block d) z) (Block.root d) := by
  rw [equation_iff, relation_two, h0, h1]
  simp only [map_add, map_mul, map_neg, map_pow, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  ring

lemma equation (W : Affine K) (c : Vector K (n+1)) :
    (W⁄(Extension W c)).Equation (T W c) (Y W c) := by
  let V := W⁄(Block c)
  let z := Block.root c
  let d := ordinateRule W c
  let f := algebraMap (Block c) (Block d)
  have e : (V.map f) = W⁄(Extension W c) := by
    ext <;> simp [V, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      f, ← Block.tower, d]
  rw [← e]
  exact quadratic_equation V z d rfl rfl

variable [Algebra K L] (φ : Extension W c →ₐ[K] L)

lemma equation_image : (W⁄L).Equation (φ (T W c)) (φ (Y W c)) := by
  have e := congrArg φ (((W⁄(Extension W c)).equation_iff _ _).mp (equation W c))
  rw [equation_iff]
  simpa [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange] using e

lemma root_image (large : 1 < l) (nz : (l:K) ≠ 0)
    (ψ : Extension W (relation W l) →ₐ[K] L) :
    (Ladder.denominator W l).eval₂ (algebraMap K L) (ψ (T W (relation W l))) = 0 := by
  let C := relation W l
  let f := ψ.toRingHom.comp (algebraMap (Block C) (Extension W C))
  have e : f.comp (algebraMap K (Block C)) = algebraMap K L := by
    ext a
    change ψ (algebraMap (Block C) (Extension W C) (algebraMap K (Block C) a)) =
      algebraMap K L a
    rw [← Block.tower]
    exact ψ.commutes a
  rw [← e, ← eval₂_map]
  change eval₂ f (f (x W l)) _ = 0
  rw [eval₂_hom, eval_map, base_root W l large nz, map_zero]

variable [W.IsElliptic]

def point : (W⁄L).Point := Point.some (φ (T W c)) (φ (Y W c))
  (equation_iff_nonsingular.mp (equation_image φ))

lemma point_ne_zero : point φ ≠ 0 := Point.some_ne_zero _

lemma torsion [DecidableEq L] (large : 1 < l) (nz : (l:K) ≠ 0)
    (ψ : Extension W (relation W l) →ₐ[K] L) : l • point ψ = 0 :=
  (root_iff (equation_iff_nonsingular.mp (equation_image ψ)) (by omega)).mp
    (root_image large nz ψ)

end ECDLP.GroupReduction.Trace.Dense
