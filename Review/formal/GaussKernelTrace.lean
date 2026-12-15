import Review.formal.GaussKernelStack

/-!
# Exact control of the improvement loop with suspended rank calls
-/

namespace ECDLP.Gauss.Quotient.Recursion.KernelStack
open ECDLP.Gauss.Stack
open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.GramMatrix (change)
open DLog.GramShortest (first search)
open DLog.Kannan (Step save reduce project onTail tailStep improve save_matrix)
open DLog.RationalLLL (lll gauss sizeReduce)
open DLog.ReductionSpec (shorten loopWork lastWork cost)
open scoped Matrix
variable {n N a e k B D f u : ℕ}

variable {G : QMat (n+3)} {x : Step (n+3)} {y : Reply}


theorem loop_call (s : ready N B D k (n+2)) (h : Call G N B D) (r : Held G N B x)
    (z : f+1 ≤ rounds N)
    (v : Within program (guard N B D k) (.test n G f (tailStep (reduce (n+2)) G x))
      y u (n+3)) :
    Within program (guard N B D k) (.loop n G (f+1) x) y
      (cost (n+2) (child G x)*jobs N+u+2) (n+3) := by
  have j := s (child G x) (r.changed h).projected
  have g : Stored N B D ⟨n,G,x,some f⟩ := ⟨h,r,Nat.le_of_succ_le z⟩
  rw [←resume_call] at v
  have t := Within.call (p:=program) (g:=guard N B D k) (a:=.loop n G (f+1) x)
    ⟨h,r,z⟩ rfl g j v
  exact t.up le_rfl (max_le le_rfl le_rfl)

theorem loop_run (s : ready N B D k (n+2)) (h : Call G N B D) (r : Running G N B x)
    (z : f ≤ rounds N)
    (v : Within program (guard N B D k) (.last n G (improve (reduce (n+2)) G f x))
      y u (n+3)) :
    Within program (guard N B D k) (.loop n G f x) y
      (loopWork (reduce (n+2)) (cost (n+2)) G f x * jobs N + (3*f+1) + u) (n+3) := by
  induction f generalizing x with
  | zero =>
    rw [improve] at v
    rw [loopWork]
    have t := Within.jump (p:=program) (g:=guard N B D k) (a:=.loop n G 0 x) ⟨h,r.held,z⟩ rfl v
    exact t.up (by omega) le_rfl
  | succ f ih =>
    let b := tailStep (reduce (n+2)) G x
    have a : Running G N B b := (r.tail h).1
    have p : (guard N B D k).active (.test n G f b) := ⟨h,a.held,Nat.le_of_succ_le z⟩
    rw [improve] at v
    rw [loopWork]
    by_cases ok : 3*change G b.matrix 0 0 ≤ 4*change G b.matrix 1 1
    · rw [ite_eq_left ok] at v
      rw [ite_eq_left ok]
      have e : program.enter (.test n G f b) = .jump (.last n G b) := by
        simp only [program,enter,ite_eq_left ok]
      have t := loop_call s h r.held z (Within.jump p e v)
      unfold child at t
      exact t.up (by simp only [Nat.add_zero]; omega) le_rfl
    · rw [ite_eq_right ok] at v
      rw [ite_eq_right ok,Nat.add_mul]
      have e : program.enter (.test n G f b) = .jump (.loop n G f (shorten G b)) := by
        simp only [program,enter,ite_eq_right ok]
      have i := ih (r.shorten h) (Nat.le_of_succ_le z) v
      have t := loop_call s h r.held z (Within.jump p e i)
      unfold child at t
      exact t.up (by omega) le_rfl

theorem last_call (s : ready N B D k (n+2)) (h : Call G N B D) (r : Held G N B x)
    (z : DLog.QuasiNodes.nodes (change G x.matrix) ≤ quota N)
    (b : GoodReply N k ⟨n+3,DLog.Kannan.finish (reduce (n+2)) G x⟩) :
    Within program (guard N B D k) (.last n G x)
      ⟨n+3,DLog.Kannan.finish (reduce (n+2)) G x⟩
      (lastWork (cost (n+2)) G x * jobs N+3) (n+3) := by
  let H := change G x.matrix
  have p : (guard N B D k).active (.last n G x) := ⟨h,r,z⟩
  rw [DLog.Kannan.finish] at b
  rw [DLog.Kannan.finish,lastWork]
  by_cases ok : search H = first (n+3)
  · rw [ite_eq_left ok] at b
    rw [ite_eq_left ok,ite_eq_left ok]
    have e : program.enter (.last n G x) = .done ⟨n+3,x⟩ := by
      simp only [program,enter]
      rw [ite_eq_left ok]
    exact (Within.done p e b).up (by omega) (Nat.zero_le _)
  · rw [ite_eq_right ok] at b
    rw [ite_eq_right ok,ite_eq_right ok]
    let u := restart G x (search H)
    have e : program.enter (.last n G x) = .call (.begin (n+2) (child G u)) ⟨n,G,u,none⟩ := by
      simp only [program,enter]
      rw [ite_eq_right ok]
      rfl
    have m : IsUnit (completed G x.matrix) := by
      rw [completed,tabulate_eq]
      exact r.unit.mul (DLog.PrimitiveColumn.extend_unit _)
    have y : Held G N B u := Held.restart h m x.finished
    have d : Stored N B D ⟨n,G,u,none⟩ := ⟨h,y,Nat.zero_le _⟩
    have c := s (child G u) (y.changed h).projected
    let out : Reply := ⟨n+3,tailStep (reduce (n+2)) G u⟩
    have t : Within program (guard N B D k) (.answer out) out 1 0 := Within.done b rfl b
    have t₀ : Within program (guard N B D k)
        (program.resume ⟨n,G,u,none⟩ (answer (child G u))) out 1 0 := by
      rw [resume_last]
      exact t
    have q := Within.call p e d c t₀
    unfold child u restart H at q
    simp only [save_matrix] at q
    exact q.up le_rfl (max_le le_rfl (Nat.zero_le _))

end ECDLP.Gauss.Quotient.Recursion.KernelStack
