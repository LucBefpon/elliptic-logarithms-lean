import Review.formal.GroupWorkEliminate

/-! Build the full matrix and execute the decision over the ground field. -/
namespace ECDLP.GroupReduction.Work.Matrix
open Trace Gauss

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
  {F : Frame ι K A} {M : Matrix F} {a m : ℕ}

def column (M : Matrix F) (h : A) (track : Bool) (i : ι) : Bill (A × A) :=
  ((M.vec i).next fun v =>
    (M.ring.mul h v).next fun x =>
    (if track then M.ring.neg v else M.ring.zero).map (Prod.mk x)).pay 4

lemma column_bound (cost : MatrixPrices M a m) (h : A) (track : Bool) (i : ι) :
    Within (M.column h track i) (h*F.vec i, if track then -F.vec i else 0) (m+2*a+4) := by
  unfold column
  refine Within.weaken (Within.pay (Within.next (cost.vec i)
    (Within.next (cost.arithmetic.mul ..) (s:=a) ?_)) 4) (by omega)
  split
  · exact (cost.arithmetic.neg _).map _
  · exact cost.arithmetic.zero.map _

def columns (M : Matrix F) (is : List ι) (h : A) (J : List A) : Bill (List (A × A)) :=
  ((Bill.mapList (M.column h true) is).next fun first =>
    (Bill.concatMap (fun g => Bill.mapList (M.column g false) is) J).map (first ++ ·)).pay
    (4*is.length+8)

def columnsTime (r j a m : ℕ) :=
  4*r+8 + (r*(m+2*a+4+4)+1 + (j*(r*(m+2*a+4+4)+1+4*r+8)+1))

lemma columns_bound (cost : MatrixPrices M a m) (is : List ι) (h : A) (J : List A) :
    Within (M.columns is h J) (Gauss.columns F is h J) (columnsTime is.length J.length a m) := by
  have first := mapList_bound is (column_bound cost h true)
  have tail := concatMap_bound J (fun g => mapList_bound is (column_bound cost g false))
    (n:=is.length) (fun g => by rw [List.length_map])
  exact (Within.next first (tail.map _)).pay _

variable [DecidableEq K]

def solve (M : Matrix F) (is : List ι) (h : A) (J : List A) : Bill (Option A) :=
  ((M.columns is h J).next fun V =>
    M.ring.one.next fun x =>
    M.ring.zero.next fun y =>
    (M.sweep is V (x,y)).next fun out =>
    (M.isZero out.1 is).map fun pass => if pass then some out.2 else none).pay 12

def solveTime (r j a m : ℕ) :=
  12 + (columnsTime r j a m + (a+(a+(sweepTime r ((j+1)*r) a + (r*(a+6)+1)))))

lemma solve_bound (cost : MatrixPrices M a m) (is : List ι) (h : A) (J : List A) :
    Within (M.solve is h J) (Gauss.solve F is h J) (solveTime is.length J.length a m) := by
  have sweep := sweep_bound cost is (Gauss.columns F is h J) (1,0)
  rw [column_count] at sweep
  simp only [solve,Gauss.solve]
  exact (Within.next (columns_bound cost is h J)
    (Within.next cost.arithmetic.one (Within.next cost.arithmetic.zero
    (Within.next sweep ((isZero_bound cost _ is).map _))))).pay 12

lemma solveTime_bound {r R j J : ℕ} (positive : 0<R) (rows : r ≤ R) (gens : j ≤ J)
    (linear : a ≤ 512*R) (quad : m ≤ 16384*R^2) :
    solveTime r j a m ≤ 2^18*(J+1)*R^3 := by
  have le : solveTime r j a m ≤ solveTime R J (512*R) (16384*R^2) := by
    unfold solveTime columnsTime sweepTime
    gcongr
  apply le.trans
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  unfold solveTime columnsTime sweepTime
  nlinarith only [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3),
    Nat.zero_le J,Nat.zero_le (J*d),Nat.zero_le (J*d^2),Nat.zero_le (J*d^3)]

end ECDLP.GroupReduction.Work.Matrix
