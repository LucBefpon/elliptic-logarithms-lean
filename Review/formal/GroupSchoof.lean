import Review.formal.GroupTraceTrial
import Review.formal.GroupTraceAlgebra

/-!
A common annihilator over every finite field. The only algebra queried
by the trial procedure is a double polynomial quotient with a power
basis. Its elements and basis operations use Mathlib's abstract types,
so this file proves mathematical correctness and does not purport to
compile the ground arithmetic to a bit machine.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] {p l b : ℕ} {W : Affine K}

namespace Auxiliary

def indices (W : Affine K) (l : ℕ) : List (Index W l) :=
  (List.finRange (D W l).natDegree) ×ˢ (List.finRange (Ypoly W l).natDegree)

lemma covers (W : Affine K) (l : ℕ) : ∀ i, i ∈ indices W l :=
  fun _ => List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

lemma count (W : Affine K) (large : 1 < l) (nz : (l:K) ≠ 0) :
    (indices W l).length = (l^2-1)*2 := by
  rw [← dim W large nz, indices, List.length_product, List.length_finRange,
    List.length_finRange, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

def frame (h : 0 < (D W l).natDegree) : Gauss.Frame (Index W l) K (A W l) :=
  Gauss.Frame.ofBasis (basis h)

variable [Fintype K]

def query (W : Affine K) (l j : ℕ) : Program (A W l) Bool :=
  Raw.test (W⁄(A W l)) (Fintype.card K) j (.xy (T W l) (Y W l))

lemma query_depth (W : Affine K) (l j : ℕ) :
    (query W l j).depth (Raw.maxQueries (Fintype.card K) j) := Raw.test_depth ..

variable [DecidableEq K]

/-- The residue equality on a single path of proper algebra quotients. -/
def trial (W : Affine K) (l j : ℕ) : Bool :=
  if h : 0 < (D W l).natDegree then
    ((query W l j).run (Gauss.solve (frame h) (indices W l)) []).1
  else false

variable {L : Type*} [Field L] [Algebra K L] [DecidableEq L] [IsAlgClosed L]
  [W.IsElliptic]

theorem trial_correct (large : 1 < l) (nz : (l:K) ≠ 0) (j : ℕ) :
    ∃ R : (W⁄L).Point, R ≠ 0 ∧ l • R = 0 ∧
      (trial W l j = true ↔ frob W L (frob W L R) + Fintype.card K • R + j • frob W L R =
        (Fintype.card K+1) • frob W L R) := by
  have h : 0 < (D W l).natDegree := Ladder.denominator_positive W large nz
  let : Nontrivial (A W l) := nontrivial h
  let : Module.Finite K (A W l) := finite h
  let post (φ : A W l →ₐ[K] L) (answer : Bool) :=
    answer = true ↔ frob W L (frob W L (point φ)) + Fintype.card K • point φ +
      j • frob W L (point φ) = (Fintype.card K+1) • frob W L (point φ)
  have ok (φ : A W l →ₐ[K] L) : (query W l j).WP φ (post φ) := by
    have e : (W⁄(A W l)).map φ.toRingHom = W⁄L := by
      ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]
    exact Raw.test_correct e (P:=point φ) (p:=.xy (T W l) (Y W l)) ⟨rfl,rfl⟩ j
  obtain ⟨φ, result⟩ := Program.specialization (frame h) (covers W l) (query W l j) post ok
  rw [trial, dite_eq_left h]
  exact ⟨point φ, point_ne_zero φ, torsion φ (by omega), result⟩

theorem test_spec [CharP K p] :
    TestSpec (Fintype.card K) p b (frob W L) (trial W) := by
  intro r odd _ prime ne j _
  have nz := auxiliary_nonzero (K:=K) (characteristic_size K p).1 prime ne
  exact trial_correct (by omega) nz j

end Auxiliary

variable [Fintype K] [DecidableEq K]

/-- No geometric data are used as computational inputs. -/
def schoof (W : Affine K) (p b : ℕ) : ℕ :=
  recoverScalar b p (Auxiliary.trial W)

/-- Correctness of the preliminary deterministic annihilator procedure. -/
theorem schoof_correct (W : Affine K) [W.IsElliptic] [CharP K p]
    (room : 2*(Fintype.card K+1) ≤ 2^b) :
    0 < schoof W p b ∧ schoof W p b ≤ 2^b ∧ ∀ P : W.Point, schoof W p b • P = 0 := by
  classical
  exact preliminary (L:=AlgebraicClosure K) room Auxiliary.test_spec

end ECDLP.GroupReduction.Trace
