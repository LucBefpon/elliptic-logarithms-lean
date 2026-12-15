import Review.formal.GaussKernel
import Review.formal.GaussTables
import Review.formal.GaussWordCharge

/-!
# Priced rectangular integer products, pairing congruences and unit inverses
-/


namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}

open DLog.GramMatrix (change onPrefix)
open DLog.Kannan (Step reduce save onTail project tailStep improve finish save_matrix)
open DLog.ReductionSpec (cost loopWork lastWork shorten)
open DLog.RationalLLL (lll gauss)
open DLog.GramShortest (first search vector)

variable {A B D E R P L c j l : ℕ}

open ECDLP.Gauss.Quotient.Table (Block)
namespace Block
abbrev save {n m : ℕ} := @ECDLP.Gauss.Quotient.Table.save n m
abbrev get {n m : ℕ} := @ECDLP.Gauss.Quotient.Table.read n m
theorem get_save {n m : ℕ} (X : Columns n m) : get (save X) = X :=
  ECDLP.Gauss.Quotient.Table.read_save X
end Block


def recover (T : Table n m) : Block n m := Block.save ((read T).map Rat.num)

theorem recover_spec {X : Columns n m} {M : Table n m} (h : read M = liftQ X) :
    Block.get (recover M) = X := by
  rw [recover,Block.get_save,h]
  ext i j
  simp [liftQ]

def zMatrix (N k : ℕ) (X : Columns n m) (Y : Columns m p) : Charge (Block n p) :=
  let t := matrix k (liftQ X) (liftQ Y)
  ⟨recover t,columns t+bookkeeping N k⟩

theorem z_matrix {X : Columns n m} {Y : Columns m p}
    (h : ZLimit X (2^a)) (g : ZLimit Y (2^b)) (hn : n ≤ N) (hm : m ≤ N) (hp : p ≤ N)
    (v : dotWidth N a 0 b 0 ≤ k) :
    Block.get (zMatrix N k X Y).out = X*Y ∧ (zMatrix N k X Y).columns ≤ zCap N k := by
  obtain ⟨x,c⟩ := matrix_spec (Fields.integer h) (Fields.integer g) hn hm hp v
  rw [← liftQ_mul] at x
  exact ⟨recover_spec x,Nat.add_le_add_right c _⟩

def zTurn (N k : ℕ) (J M : ZMat n) : Charge (Block n n) :=
  let t := turn k (liftQ J) M
  ⟨recover t.1,t.2+bookkeeping N k⟩

def zTurnCap (N k : ℕ) := turnCap N k+bookkeeping N k

theorem z_turn {J M : ZMat n} (h : ZLimit J (2^a)) (g : ZLimit M (2^b))
    (r : n ≤ N) (v : turnWidth N a 0 b ≤ k) :
    Block.get (zTurn N k J M).out = Mᵀ*J*M ∧ (zTurn N k J M).columns ≤ zTurnCap N k := by
  obtain ⟨x,c⟩ := turn_spec (h.as_range r) g v
  refine ⟨recover_spec (x.trans ?_),Nat.add_le_add_right c _⟩
  rw [liftQ_mul,liftQ_mul]
  simp only [change,tabulate_eq]
  rfl

def zInverse (N k : ℕ) (X : ZMat n) : Charge (Block n n) :=
  let t := inverse k n (liftQ X)
  ⟨recover t.1,t.2+bookkeeping N k⟩

def zInvCap (N k : ℕ) := invCap N k+bookkeeping N k

theorem z_inverse {X : ZMat n} (h : ZLimit X (2^a)) (g : IsUnit X)
    (r : n ≤ N) (v : elimWidth N a 0 ≤ k) :
    Block.get (zInverse N k X).out = X⁻¹ ∧ (zInverse N k X).columns ≤ zInvCap N k := by
  obtain ⟨x,c⟩ := inverse_spec (h.as_range r) v
  exact ⟨recover_spec (x.trans (liftQ_unit_inv g)),Nat.add_le_add_right c _⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
