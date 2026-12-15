import Review.formal.GroupPolynomialField
import Review.formal.LiftBasis

/-!
Concrete input/output coordinates for the integer coefficient lift.
Reading coefficient i requires only a vector lookup. Casting an integer
into the target reduces modulo p before filling its constant coefficient.
-/
namespace ECDLP.GroupReduction.PolynomialField
open Trace Polynomial ECDLP.Clear Finset

variable {p n b : ℕ} [hp : Fact p.Prime] {c : Vector (ZMod p) (n+1)}

def entry (x : Block c) (i : ℕ) : ℤ :=
  if h : i<n+1 then ((x.get ⟨i,h⟩).val : ℤ) else 0

lemma entry_range (x : Block c) (i : ℕ) : 0 ≤ entry x i ∧ entry x i < p := by
  unfold entry
  split
  · exact ⟨by positivity, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
  · exact ⟨le_rfl,by exact_mod_cast hp.out.pos⟩

def cast (c : Vector (ZMod p) (n+1)) (z : ℤ) : Block c :=
  Block.single 0 (z : ZMod p)

lemma cast_eq (c : Vector (ZMod p) (n+1)) (z : ℤ) : cast c z = (z : Block c) := by
  rw [cast,← map_intCast (algebraMap (ZMod p) (Block c)), Algebra.algebraMap_eq_smul_one]
  ext i
  simp [Block.get_one,mul_ite]

lemma entry_cast (x : Block c) (i : Fin (n+1)) :
    (entry x i : Block c) = algebraMap (ZMod p) (Block c) (x.get i) := by
  have e := congrArg (algebraMap (ZMod p) (Block c)) (ZMod.natCast_zmod_val (x.get i))
  rw [map_natCast] at e
  rw [entry,dite_eq_left i.isLt,Int.cast_natCast]
  exact e

noncomputable def write (x : Block c) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (entry x i)*X^i

omit hp in
lemma write_coeff (x : Block c) (i : ℕ) : (write x).coeff i = entry x i := by
  rw [write,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    rw [entry,dite_eq_right h]

lemma write_slim (small : p ≤ 2^b) (len : n+1 ≤ b) (x : Block c) :
    Slim b (write x) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [write_coeff,entry,dite_eq_right (by omega)]
  · intro i
    obtain ⟨lo,hi⟩ := entry_range x i
    rw [write_coeff, abs_of_nonneg lo]
    exact hi.le.trans (by exact_mod_cast small)

lemma write_exact (x : Block c) :
    eval₂RingHom (Int.castRingHom (Block c)) (Block.root c) (write x) = x := by
  change Polynomial.eval₂ _ _ _ = _
  rw [write,eval₂_finsetSum,← Fin.sum_univ_eq_sum_range]
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Int.coe_castRingHom,entry_cast,
    ← Algebra.smul_def,Block.pow_lt]
  ext j
  simp [mul_ite]

noncomputable def lift (c : Vector (ZMod p) (n+1)) (small : p ≤ 2^b) (len : n+1 ≤ b) :
    BasisLift (Block c) b where
  alpha := Block.root c
  write := write
  slim := write_slim small len
  exact := write_exact

end ECDLP.GroupReduction.PolynomialField
