import Review.formal.GroupWorkMatrix
import Review.formal.GroupDenseSchoof

/-!
A dense frame has linear-time coordinate vectors and scalar actions and
quadratic-time multiplication. The only primitive coordinate reads are
from the input field vectors.
-/
namespace ECDLP.GroupReduction.Work.Matrix
open Trace Gauss WeierstrassCurve

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
  {F : Frame ι K A} {M : Matrix F} {a m n : ℕ}

def standard (c : Vector K (n+1)) : Matrix (Block.frame c) where
  ring := (Engine.ground K).block c
  vec i := Engine.form fun j => .atom (if i=j then 1 else 0) 2
  row i x := .atom (x.get i) 1
  smul k x := Engine.form fun j => .atom (k*x.get j) 1

lemma standard_prices (c : Vector K (n+1)) :
    MatrixPrices (standard c) (16*(n+1)*1) (64*(n+1)^2*1) := by
  refine ⟨Engine.block_prices (Engine.ground_prices K) c,?_,?_,?_⟩
  · intro i
    refine Within.weaken (Engine.form_bound (t:=2) ?_) (by omega)
    intro j
    change Within (Bill.atom _ 2) ((Block.single i 1 : Block c).get j) 2
    rw [Block.get_single]
    exact Within.atom ..
  · intro i x
    exact (Within.atom ..).weaken (by omega)
  · intro k x
    refine Within.weaken (Engine.form_bound (t:=1) ?_) (by omega)
    intro j
    rw [Block.get_smul,smul_eq_mul]
    exact Within.atom ..

def extend (M : Matrix F) (c : Vector A (n+1)) : Matrix (Block.nested c F) where
  ring := M.ring.block c
  vec i := Engine.form fun j => if i.1=j then M.vec i.2 else M.ring.zero
  row i x := (M.row i.2 (x.get i.1)).pay 2
  smul k x := Engine.form fun j => M.smul k (x.get j)

lemma extend_prices (h : MatrixPrices M a m) (c : Vector A (n+1)) :
    MatrixPrices (M.extend c) (16*(n+1)*a) (64*(n+1)^2*m) := by
  have pos := h.arithmetic.pos
  have short : (n+1)*(a+4) ≤ 16*(n+1)*a := by
    rw [Nat.mul_comm 16,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨Engine.block_prices h.arithmetic c,?_,?_,?_⟩
  · intro i
    refine Within.weaken (Engine.form_bound ?_) short
    intro j
    change Within (if i.1=j then M.vec i.2 else M.ring.zero)
      ((Block.single i.1 (F.vec i.2) : Block c).get j) a
    rw [Block.get_single]
    split
    · exact h.vec _
    · exact h.arithmetic.zero
  · intro i x
    exact ((h.row i.2 (x.get i.1)).pay 2).weaken
      ((show 2+a ≤ (n+1)*(a+4) by nlinarith).trans short)
  · intro k x
    refine Within.weaken (Engine.form_bound ?_) short
    intro j
    rw [Block.get_smul]
    exact h.smul ..

def dense (W : Affine K) (c : Vector K (n+1)) : Matrix (Dense.frame W c) :=
  (standard c).extend (Dense.ordinateRule W c)

def linear (n : ℕ) := 16*2*(16*(n+1)*1)
def quadratic (n : ℕ) := 64*2^2*(64*(n+1)^2*1)

lemma dense_prices (W : Affine K) (c : Vector K (n+1)) :
    MatrixPrices (dense W c) (linear n) (quadratic n) :=
  extend_prices (standard_prices c) _

lemma linear_le {r : ℕ} (h : n+1 ≤ r) : linear n ≤ 512*r := by
  unfold linear
  omega

lemma quadratic_le {r : ℕ} (h : n+1 ≤ r) : quadratic n ≤ 16384*r^2 := by
  unfold quadratic
  have le := Nat.pow_le_pow_left h 2
  omega

lemma dense_solve_bound [DecidableEq K] (W : Affine K) (c : Vector K (n+1))
    {r j : ℕ} (size : 2*(n+1) ≤ r)
    (h : Dense.Extension W c) (J : List (Dense.Extension W c)) (small : J.length ≤ j) :
    Within ((dense W c).solve (Dense.indices n) h J)
      (Gauss.solve (Dense.frame W c) (Dense.indices n) h J) (2^18*(j+1)*r^3) := by
  apply (solve_bound (dense_prices W c) _ _ _).weaken
  rw [Dense.count]
  exact solveTime_bound (by omega) size small (linear_le (by omega)) (quadratic_le (by omega))

end ECDLP.GroupReduction.Work.Matrix
