import Review.formal.RationalMoves

/-!
# Reindexing the final rational packet
For a unimodular matrix U, its inverse equals det(U) times its adjugate.
Both are computed by rational elimination and stored before use.
-/
namespace ECDLP.Gauss.QPacket
set_option autoImplicit false
open ECDLP.Numerics DLog.RationalInput DLog.Exponentials
open Matrix Complex ECDLP.Gauss.Metric
open DLog.FastMatrix (tabulate tabulate_eq integerAdjugate integerAdjugate_eq integerDet integerDet_eq)
open scoped Matrix

variable {d : ℕ} (U : ZMat d)

def inverse : ZMat d := tabulate (integerDet U • integerAdjugate U)

theorem inverse_eq (h : IsUnit U.det) : inverse U = U⁻¹ := by
  rw [inverse,tabulate_eq,integerAdjugate_eq,integerDet_eq]
  symm
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul,mul_adjugate,smul_smul]
  rcases Int.isUnit_eq_one_or h with e|e <;> simp [e]

theorem value_sum {ι : Type} [Fintype ι] (a : ι → Pair) :
    value (∑ i, a i) = ∑ i, value (a i) := by
  let f : Pair →+ ℂ := {toFun := value, map_zero' := value_zero, map_add' := value_add}
  exact map_sum f _ _

def zscale (n : ℤ) (x : Pair) := ((n:ℚ)*x.1,(n:ℚ)*x.2)

theorem value_scaled (n : ℤ) (x : Pair) : value (zscale n x) = n*value x := by
  apply Complex.ext <;> simp [zscale,value]

abbrev Pmat (d : ℕ) := Matrix (Fin d) (Fin d) Pair

def right (M : Pmat d) : Pmat d :=
  tabulate (Matrix.of fun i j => ∑ k, zscale (U k j) (M i k))

def left (M : Pmat d) : Pmat d :=
  tabulate (Matrix.of fun i j => ∑ k, zscale (U i k) (M k j))

theorem right_eq (M : Pmat d) : (right U M).map value = M.map value * asC U := by
  ext i j
  simp only [right,tabulate_eq,map_apply,of_apply,value_sum,value_scaled,
    Matrix.mul_apply,asC,RingHom.mapMatrix_apply,Int.coe_castRingHom]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem left_eq (M : Pmat d) : (left U M).map value = asC U * M.map value := by
  ext i j
  simp only [left,tabulate_eq,map_apply,of_apply,value_sum,value_scaled,
    Matrix.mul_apply,asC,RingHom.mapMatrix_apply,Int.coe_castRingHom]

variable (p : QPacket (Fin d))

def changeBasis (p : QPacket (Fin d)) (U : ZMat d) : QPacket (Fin d) :=
  let V := inverse U
  cache ⟨left Vᵀ (right V p.H),rational U *ᵥ p.a,(rational V)ᵀ *ᵥ p.b,p.c⟩

theorem val_basis (h : IsUnit U.det) : (p.changeBasis U).val = p.val.basis U := by
  rw [changeBasis,cache_eq,inverse_eq U h,val,Packet.basis]
  simp only [left_eq,right_eq,val,Matrix.mul_assoc]
  congr 1
  · funext i
    simp [rational,asR,mulVec,dotProduct]
  · funext i
    simp [rational,asR,mulVec,dotProduct]

end ECDLP.Gauss.QPacket
