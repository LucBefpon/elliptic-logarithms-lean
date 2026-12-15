import Review.formal.GroupWorkBlock
import Review.formal.GroupQuotient

/-!
Arithmetic implementation of one Gaussian sweep. A basis comes with
charged routines for constructing a unit vector, reading a coordinate
and multiplying by a scalar of the ground field. These are realized by
coefficient vectors in GroupWorkDense.
-/
namespace ECDLP.GroupReduction.Work
open Trace Gauss

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]

structure Matrix (F : Frame ι K A) where
  ring : Engine A
  vec : ι → Bill A
  row : ι → A → Bill K
  smul : K → A → Bill A

variable {F : Frame ι K A}

structure MatrixPrices (M : Matrix F) (a m : ℕ) : Prop where
  arithmetic : Prices M.ring a m
  vec : ∀ i, Within (M.vec i) (F.vec i) a
  row : ∀ i x, Within (M.row i x) (F.row i x) a
  smul : ∀ k x, Within (M.smul k x) (k • x) a

namespace Matrix
variable {M : Matrix F} {a m : ℕ}

def update (M : Matrix F) (i : ι) (p q : A × A) : Bill (A × A) :=
  ((M.row i q.1).next fun u =>
    (M.row i p.1).next fun v =>
    let k := u/v
    (M.smul k p.1).next fun x =>
    (M.smul k p.2).next fun y =>
    (M.ring.sub q.1 x).next fun r =>
    (M.ring.sub q.2 y).map (Prod.mk r)).pay 12

lemma update_bound (h : MatrixPrices M a m) (i : ι) (p q : A × A) :
    Within (M.update i p q) (step (F.row i) p q) (6*a+12) := by
  simp only [update]
  refine Within.weaken (Within.pay (Within.next (h.row i q.1)
    (Within.next (h.row i p.1) (Within.next (h.smul _ p.1)
    (Within.next (h.smul _ p.2) (Within.next (h.arithmetic.sub q.1 _)
    ((h.arithmetic.sub q.2 _).map _)))))) 12) (by omega)

variable [DecidableEq K]

def find (M : Matrix F) (i : ι) : List (A × A) → Bill (Option (A × A))
  | [] => .atom none 1
  | p::V =>
    ((M.row i p.1).next fun x => if x≠0 then .atom (some p) 1 else M.find i V).pay 6

lemma find_bound (h : MatrixPrices M a m) (i : ι) (V : List (A × A)) :
    Within (M.find i V) (pivot (F.row i) V) (V.length*(a+6)+1) := by
  unfold pivot
  induction V with
  | nil =>
    simp only [find,List.find?_nil,List.length_nil,zero_mul,zero_add]
    exact Within.atom ..
  | cons p V ih =>
    rw [find,List.length_cons,Nat.succ_mul V.length,List.find?_cons]
    refine Within.weaken (Within.pay (Within.next (h.row ..) (s:=V.length*(a+6)+1) ?_) 6)
      (by omega)
    by_cases e : F.row i p.1 = 0
    · simpa [e] using ih
    · simp [e]
      exact (Within.atom ..).weaken (by omega)

def sweep (M : Matrix F) : List ι → List (A × A) → A × A → Bill (A × A)
  | [], _, x => .atom x 1
  | i::is, V, x =>
    ((M.find i V).next fun p =>
      match p with
      | none => M.sweep is V x
      | some p =>
        (Bill.mapList (M.update i p) V).next fun U =>
        (M.update i p x).next fun y =>
        M.sweep is U y).pay 8

def sweepTime (r c a : ℕ) := r*((c+1)*(8*a+40))+1

lemma sweep_bound (h : MatrixPrices M a m) (is : List ι) (V : List (A × A)) (x : A × A) :
    Within (M.sweep is V x) (Gauss.sweep (is.map F.row) V x) (sweepTime is.length V.length a) := by
  induction is generalizing V x with
  | nil =>
    simp only [sweep,Gauss.sweep,List.map_nil,List.length_nil,sweepTime,zero_mul,zero_add]
    exact Within.atom ..
  | cons i is ih =>
    rw [sweep,List.map_cons,Gauss.sweep,List.length_cons]
    refine Within.weaken (Within.pay (Within.next (find_bound h i V)
      (s:=V.length*(6*a+12+4)+1+(6*a+12+sweepTime is.length V.length a)) ?_) 8) ?_
    · cases pivot (F.row i) V with
      | none => exact (ih V x).weaken (by omega)
      | some p =>
        refine Within.next (mapList_bound V (update_bound h i p))
          (Within.next (update_bound h i p x) ?_)
        have tail := ih (V.map (step (F.row i) p)) (step (F.row i) p x)
        rwa [List.length_map] at tail
    · unfold sweepTime
      rw [Nat.succ_mul is.length]
      nlinarith [Nat.zero_le V.length,Nat.zero_le (V.length*a)]

def isZero (M : Matrix F) (x : A) : List ι → Bill Bool
  | [] => .atom true 1
  | i::is =>
    ((M.row i x).next fun v =>
      if v=0 then M.isZero x is else .atom false 1).pay 6

lemma isZero_bound (h : MatrixPrices M a m) (x : A) (is : List ι) :
    Within (M.isZero x is) ((is.map F.row).all fun r => decide (r x = 0))
      (is.length*(a+6)+1) := by
  induction is with
  | nil =>
    simp only [isZero,List.map_nil,List.all_nil,List.length_nil,zero_mul,zero_add]
    exact Within.atom ..
  | cons i is ih =>
    rw [isZero,List.length_cons,Nat.succ_mul is.length,List.map_cons,List.all_cons]
    refine Within.weaken (Within.pay (Within.next (h.row ..) (s:=is.length*(a+6)+1) ?_) 6)
      (by omega)
    by_cases e : F.row i x=0
    · simpa [e] using ih
    · simp only [e,ite_false,decide_false,Bool.false_and]
      exact (Within.atom ..).weaken (by omega)

end Matrix
end ECDLP.GroupReduction.Work
