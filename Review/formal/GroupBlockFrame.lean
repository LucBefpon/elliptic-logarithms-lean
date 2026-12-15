import Review.formal.GroupBlockRing
import Review.formal.GroupQuotient

/-!
Computable frames for dense single and nested polynomial quotients.
No basis selection or linear-system oracle is used.
-/
namespace ECDLP.GroupReduction.Trace
open Gauss
variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype ι] {n : ℕ}

theorem Gauss.Frame.finite (F : Frame ι K R) : Module.Finite K R := by
  apply Module.Finite.of_injective (LinearMap.pi F.row)
  intro x y e
  have h (i : ι) : F.row i x = F.row i y := congrFun e i
  exact (F.reconstruct x).symm.trans ((Finset.sum_congr rfl
    (fun i _ => congrArg (· • F.vec i) (h i))).trans (F.reconstruct y))

namespace Block

def row (K : Type*) [Field K] [Algebra K R] (c : Vector R (n+1)) (i : Fin (n+1)) :
    Block c →ₗ[K] R where
  toFun x := x.get i
  map_add' _ _ := get_add _ _ _
  map_smul' _ _ := get_smul _ _ _

def frame (c : Vector K (n+1)) : Frame (Fin (n+1)) K (Block c) where
  vec i := single i 1
  row := row K c
  reconstruct x := by
    ext j
    simp [row, mul_ite]

def nested (c : Vector R (n+1)) (F : Frame ι K R) :
    Frame (Fin (n+1) × ι) K (Block c) where
  vec j := single j.1 (F.vec j.2)
  row j := (F.row j.2).comp (row K c j.1)
  reconstruct x := by
    rw [Fintype.sum_prod_type]
    ext j
    simp [row, smul_ite, Finset.sum_ite_irrel, F.reconstruct]

end Block
end ECDLP.GroupReduction.Trace
