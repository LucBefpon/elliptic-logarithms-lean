import Review.formal.GaussIntegralElim

/-!
# Signed division for the shear correction

The chosen nearest-integer convention uses Euclidean division
by the signed denominator. In particular changing the sign of a
halfway tie can change the result. Preserve the reference convention
for either sign and at a singular input.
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
variable {t : State n}

variable {F : Frame (Fin d)} {l r : List (Move (Fin d))} {S : ℕ} {u₀ : ℕ}

open DLog.FastMatrix (integerDet integerDet_eq)


def signedDiv (k : ℕ) (x d : ℤ) : Charge ℤ :=
  if d = 0 then ⟨0,frameCap k⟩ else
    let y := ediv k x d.natAbs
    ⟨if d < 0 then -y.out else y.out,y.columns+frameCap k⟩

def signedDivCap (k : ℕ) := scanCap k+frameCap k+frameCap k

theorem signed_div {x z : ℤ} (h : Fits x.natAbs k) (g : Fits z.natAbs k) :
    (signedDiv k x z).out = x/z ∧ (signedDiv k x z).columns ≤ signedDivCap k := by
  by_cases e : z = 0
  · rw [e,signedDiv,ite_eq_left rfl,Int.ediv_zero]
    exact ⟨rfl,Nat.le_add_left _ _⟩
  obtain ⟨q,t⟩ := ediv_bound h g (Int.natAbs_pos.mpr e)
  rw [signedDiv,ite_eq_right e]
  refine ⟨?_,Nat.add_le_add_right t _⟩
  simp only [q,Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h,Int.ediv_neg,neg_neg]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]

def nearestWidth (a b : ℕ) := (1+a)+b+1
def nearestCap (k : ℕ) := signedDivCap k+2*frameCap k

def nearest (k : ℕ) (x z : ℤ) : Charge ℤ :=
  let y := signedDiv k (2*x+|z|) (2*z)
  ⟨y.out,y.columns+2*frameCap k⟩

theorem nearest_spec {x z : ℤ} (h : Fits x.natAbs a) (g : Fits z.natAbs b)
    (p : nearestWidth a b ≤ k) :
    (nearest k x z).out = Frame.nearest x z ∧ (nearest k x z).columns ≤ nearestCap k := by
  have t : Fits (2*x+|z|).natAbs k := by
    apply (((Fits.two.mul h).add g).up p).down
    simpa only [Int.natAbs_mul,Int.natAbs_abs, show (2:ℤ).natAbs = 2 from rfl] using Int.natAbs_add_le (2*x) |z|
  have w : Fits (2*z).natAbs k := by
    rw [Int.natAbs_mul]
    exact (Fits.two.mul g).up (by unfold nearestWidth at p; omega)
  obtain ⟨q,c⟩ := signed_div t w
  exact ⟨q,Nat.add_le_add_right c _⟩

def roundTable (k : ℕ) (M : ZMat d) (z : ℤ) : Charge (Block d d) :=
  let x := Vector.ofFn fun i => Vector.ofFn fun j => nearest k (M i j) z
  let T := Matrix.of fun i j => ((x.get i).get j).out
  ⟨Block.save T,∑ i, ∑ j, ((x.get i).get j).columns⟩

theorem round_table (h : F.Bounded (2^a))
    (p : nearestWidth (shearBits d a) (detBits d a) ≤ k) :
    Block.get (roundTable k F.num F.q.det).out = F.correction ∧
    (roundTable k F.num F.q.det).columns ≤ d*(d*nearestCap k) := by
  have t := fun i j => nearest_spec (ratio_height h i j) (determinant_height h) p
  simp only [roundTable,Block.get_save,DLog.FastMatrix.get_ofFn,fun i j => (t i j).1]
  exact ⟨rfl,sum_le le_rfl (fun i => sum_le le_rfl (fun j => (t i j).2))⟩

def correctionWidth (d a : ℕ) :=
  max (elimWidth d a 0)
    (max (dotWidth d a 0 (cofactorBits d a) 0) (nearestWidth (shearBits d a) (detBits d a)))

def correctionCap (d k : ℕ) :=
  determinantCap d k+d*(d*adjCap d k)+zCap d k+d*(d*nearestCap k)+bookkeeping d k

def correction (k : ℕ) (F : Frame (Fin d)) : Charge (Block d d) :=
  let q := zDet k F.q
  let a := zAdj k d F.q
  let r := zMatrix d k F.p (Block.get a.out)
  let w := roundTable k (Block.get r.out) q.out
  ⟨w.out,q.columns+a.columns+r.columns+w.columns+bookkeeping d k⟩

theorem correction_exact (h : F.Bounded (2^a)) (p : correctionWidth d a ≤ k) :
    Block.get (correction k F).out = F.fastCorrection ∧
    (correction k F).columns ≤ correctionCap d k := by
  have hp : ZLimit F.p (2^a) := fun i j => (h i j).1
  have hq : ZLimit F.q (2^a) := fun i j => (h i j).2
  have e := (le_max_left _ _).trans p
  have u := (le_max_right _ _).trans p
  obtain ⟨q,c⟩ := z_det hq le_rfl e
  rw [integerDet_eq] at q
  obtain ⟨w,t⟩ := z_adj hq le_rfl e
  obtain ⟨r,l⟩ := z_matrix hp (adj_limit hq le_rfl) le_rfl le_rfl le_rfl ((le_max_left _ _).trans u)
  obtain ⟨x,z⟩ := round_table h ((le_max_right _ _).trans u)
  simp only [Frame.num] at x z
  simp only [correction,q,w,r,x,Frame.fastCorrection_eq,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c t) l) z) _

end ECDLP.Gauss.Quotient.Recursion.Binary
