import Review.formal.GaussCall

/-!
# Every recursive Gram argument actually passed by Kannan.reduce

The audit predicates follow the same tests, projections and loop states
as DLog.ReductionSpec.loopWork and lastWork. They include the input,
output, both sides of every comparison, and the extra projected call
after enumeration. Only one branch of each test is required.
-/

namespace ECDLP.Gauss.Quotient.Recursion
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {k m D L : ℕ}

variable {N P A B : ℕ}

open DLog.Triangular (Mat Positive Z)
open DLog.Segment (ProjectedShortest)
open DLog.SizeReduction (SizeReduced)
open DLog.GramShortest (normSq first normSq_first search)
open DLog.ReductionSpec (Reduced Tail change_mul project_valid)
open DLog.Kannan (Step reduce save tailStep improve)
variable {G : QMat n}

open DLog.RationalLLL (lll lll_isUnit)
open DLog.ReductionSpec (reduce_correct shorten)
open DLog.Kannan (save_matrix)


abbrev Check := (n : ℕ) → QMat n → Prop

def checkLoop (here : QMat (n+3) → Prop) (child : QMat (n+2) → Prop)
    (G : QMat (n+3)) : ℕ → Step (n+3) → Prop
  | 0, x => here (change G x.matrix)
  | f+1,x =>
    let y := tailStep (reduce (n+2)) G x
    let H := change G y.matrix
    here (change G x.matrix) ∧ child (project (change G x.matrix)) ∧ here H ∧
      if 3*H 0 0 ≤ 4*H 1 1 then True else checkLoop here child G f (shorten G y)

def checkLast (here : QMat (n+3) → Prop) (child : QMat (n+2) → Prop)
    (G : QMat (n+3)) (x : Step (n+3)) : Prop :=
  let H := change G x.matrix
  let z := search H
  if z = first (n+3) then True else
    let M := tabulate (x.matrix * DLog.PrimitiveColumn.extend z)
    let L := lll (change G M)
    here (change G (M*L)) ∧ child (project (change G (M*L)))

def checkTree (P : Check) : (n : ℕ) → QMat n → Prop
  | 0,G => P 0 G ∧ P 0 (change G (SVP.basis G))
  | 1,G => P 1 G ∧ P 1 (change G (SVP.basis G))
  | 2,G => P 2 G ∧ P 2 (change G (SVP.basis G))
  | n+3,G =>
    let x := save (lll G) true
    let f := 4*(n+3)+4
    let y := improve (reduce (n+2)) G f x
    P (n+3) G ∧ P (n+3) (change G (SVP.basis G)) ∧
    checkLoop (P (n+3)) (checkTree P (n+2)) G f x ∧
    checkLast (P (n+3)) (checkTree P (n+2)) G y

section Three
variable {G : QMat (n+3)} {x : Step (n+3)}
variable {here : QMat (n+3) → Prop} {child : QMat (n+2) → Prop}

set_option maxHeartbeats 600000 in
theorem check_loop (h : Call G N B D) (hx : Running G N B x)
    (p : ∀ H, Call H N B D → here H) (q : ∀ H, Call H N B D → child H) (f : ℕ) :
    checkLoop here child G f x ∧ IsUnit (improve (reduce (n+2)) G f x).matrix := by
  induction f generalizing x with
  | zero =>
    rw [checkLoop,improve]
    exact ⟨p _ (h.turn hx.unit hx.gram),hx.unit⟩
  | succ f ih =>
    let y := tailStep (reduce (n+2)) G x
    let H := change G y.matrix
    have hy : Running G N B y := (hx.tail h).1
    have xp := p _ (h.turn hx.unit hx.gram)
    have yp := p _ (h.turn hy.unit hy.gram)
    have c := q _ (hx.child h)
    rw [checkLoop,improve]
    by_cases ok : 3*H 0 0 ≤ 4*H 1 1
    · rw [ite_eq_left ok,ite_eq_left ok]
      exact ⟨⟨xp,c,yp,trivial⟩,hy.unit⟩
    · rw [ite_eq_right ok,ite_eq_right ok]
      have t := ih (hx.shorten h)
      exact ⟨⟨xp,c,yp,t.1⟩,t.2⟩

set_option maxHeartbeats 600000 in
theorem check_last (h : Call G N B D) (hx : IsUnit x.matrix)
    (p : ∀ H, Call H N B D → here H) (q : ∀ H, Call H N B D → child H) :
    checkLast here child G x := by
  rw [checkLast]
  split
  · trivial
  · let z := search (change G x.matrix)
    let M := tabulate (x.matrix * DLog.PrimitiveColumn.extend z)
    have hu : IsUnit M := by
      unfold M
      rw [tabulate_eq]
      exact hx.mul (DLog.PrimitiveColumn.extend_unit _)
    have h₀ := h.restart hu
    have unit := h₀.unit
    have gram := h₀.gram
    rw [save_matrix] at unit gram
    have e := h.turn unit gram
    exact ⟨p _ e,q _ e.projected⟩

end Three

set_option maxHeartbeats 600000 in
theorem Call.tree {P : Check} (h : Call G N B D)
    (p : ∀ {m} (H : QMat m), Call H N B D → P m H) : checkTree P n G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have a := p _ h
    have b := p _ (h.turn (SVP.basis_unit h.valid) h.output)
    match n with
    | 0 => exact ⟨a,b⟩
    | 1 => exact ⟨a,b⟩
    | 2 => exact ⟨a,b⟩
    | n+3 =>
      let q := fun (H : QMat (n+2)) (g : Call H N B D) => ih (n+2) (by omega) g
      obtain ⟨loop,unit⟩ := check_loop h h.initial (p (m:=n+3)) q (4*(n+3)+4)
      exact ⟨a,b,loop,check_last h unit (p (m:=n+3)) q⟩

end ECDLP.Gauss.Quotient.Recursion
