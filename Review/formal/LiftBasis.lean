import Review.formal.LiftTransfer

/-!
# Lifting canonical field representatives without any field isomorphism

The field may be presented by a monic polynomial over the prime field.
The only extra indeterminate is the basis generator. Integer reduction
in the target is performed after the signed CRT, so no factor of the
target characteristic needs to be excluded by that argument.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Polynomial Finset
noncomputable section

structure BasisLift (R : Type) [CommRing R] (b : ℕ) where
  alpha : R
  write : R → ℤ[X]
  slim : ∀ x, Slim b (write x)
  exact : ∀ x, eval₂RingHom (Int.castRingHom R) alpha (write x) = x

namespace BasisLift
variable {p b : ℕ} [Fact p.Prime]

def prime (size : p ≤ 2^b) : BasisLift (ZMod p) b where
  alpha := 0
  write x := C x.val
  slim := by
    intro x
    constructor
    · rw [natDegree_C]; omega
    · intro i
      rw [coeff_C]
      split
      · rw [abs_of_nonneg (by positivity)]
        exact_mod_cast x.val_lt.le.trans size
      · simp
  exact := by
    intro x
    change Polynomial.eval₂ _ _ (C _) = _
    simp only [eval₂_C,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val]

variable {f : (ZMod p)[X]} (h : f.Monic)

def canonical (x : AdjoinRoot f) : (ZMod p)[X] := AdjoinRoot.modByMonicHom h x

theorem canonical_small (x : AdjoinRoot f) : (canonical h x).natDegree ≤ f.natDegree := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [canonical,AdjoinRoot.modByMonicHom_mk]
  exact natDegree_le_natDegree (degree_modByMonic_lt _ h).le

def encode (b : ℕ) (g : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ range (b+1), C ((g.coeff i).val : ℤ) * X^i

theorem encode_coeff (g : (ZMod p)[X]) (n : ℕ) :
    (encode b g).coeff n = if n ≤ b then ((g.coeff n).val:ℤ) else 0 := by
  simp only [encode,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,Nat.lt_succ_iff]

theorem encode_slim (size : p ≤ 2^b) (g : (ZMod p)[X]) : Slim b (encode b g) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [encode_coeff,ite_eq_right (by omega)]
  · intro n
    rw [encode_coeff]
    split
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (g.coeff n).val_lt.le.trans size
    · simp

theorem encode_exact (x : AdjoinRoot f) (length : f.natDegree ≤ b) :
    eval₂RingHom (Int.castRingHom _) (AdjoinRoot.root f) (encode b (canonical h x)) = x := by
  let g := canonical h x
  have orig : AdjoinRoot.mk f g = x := AdjoinRoot.mk_leftInverse h x
  have deg : g.natDegree < b+1 := Nat.lt_succ_of_le ((canonical_small h x).trans length)
  have e : (AdjoinRoot.mk f) (∑ i ∈ range (b+1), C (g.coeff i)*X^i) = x := by
    rw [←g.as_sum_range_C_mul_X_pow' deg,orig]
  refine Eq.trans ?_ e
  change Polynomial.eval₂ _ _ (encode b g) = _
  rw [encode,eval₂_finsetSum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
  have a := congrArg (AdjoinRoot.of f) (ZMod.natCast_zmod_val (g.coeff j))
  rw [map_natCast] at a
  simp only [Int.coe_castRingHom,Int.cast_natCast,a]

def polynomial (size : p ≤ 2^b) (length : f.natDegree ≤ b) :
    BasisLift (AdjoinRoot f) b where
  alpha := AdjoinRoot.root f
  write x := encode b (canonical h x)
  slim _ := encode_slim size _
  exact x := encode_exact h x length

end BasisLift
end
end ECDLP.Clear
