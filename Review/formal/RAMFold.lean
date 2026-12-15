import Review.formal.RAMNat
import Review.formal.RAMOver

/-!
# Uniform iteration without a materialized stream

A single step body runs over all legal prefix states. Its degree and
exponent are uniform over this larger family. Only the current state is
kept between iterations. The input and the bound stay live.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}

theorem Run.go_budget (a : Data) (s : Data → Run) (seed : Run) (x : ℕ → Data)
    (n time live : ℕ) (start : seed.out=x 0)
    (step : ∀ k, k<n →
      let r := s (.pair a (.pair (.n k) (x k)))
      r.out=x (k+1) ∧ r.ticks≤time ∧ r.peak≤live) :
    ∀ j, j≤n →
      let r := Run.go a s seed j
      r.out=x j ∧ r.ticks≤seed.ticks+j*(time+1) ∧ r.peak≤max seed.peak live := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨start,by simp [Run.go],le_max_left _ _⟩
  | succ j ih =>
    intro l
    obtain ⟨u,v,w⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨p,q,t⟩ := step j l
    simp only [Run.go,u,Run.next,Nat.succ_mul]
    exact ⟨p,by omega,max_le w (t.trans (le_max_right _ _))⟩

abbrev Rows (n : ι → ℕ) := Σ i, Fin (n i)

def row {n : ι → ℕ} (j : Rows n) : ι := j.1
def col {n : ι → ℕ} (j : Rows n) : ℕ := j.2.val

variable {n : ι → ℕ}

theorem col_lt (j : Rows n) : col j < n (row j) := j.2.isLt

theorem col_bits (h : NatE e n) : Poly (scaleAt e.s (row (n:=n))) (fun j => bits (col j)) :=
  (poly_pull h.width row).down (fun j => bits_monotone (col_lt j).le)

abbrev ShortStates (e : Env ι) (n : ι → ℕ) (x : ι → ℕ → Data) :=
  Poly (scaleAt e.s (row (n:=n))) (fun j => (x (row j) (col j)).size)

variable {x : ι → ℕ → Data}
def visit (h : NatE e n) (room : ShortStates e n x) : Env (Rows n) :=
  (e.pull row).push (fun j => .pair (.n (col j)) (x (row j) (col j)))
    ((((col_bits h).add (Bound.lit _ 1)).add room).add (Bound.lit _ 1))

theorem visit_over (h : NatE e n) (room : ShortStates e n x) : Over e (visit h room) row :=
  ⟨rfl,(Build.arg (visit h room)).fst⟩

theorem visit_index (h : NatE e n) (room : ShortStates e n x) :
    NatE (visit h room) col := (Build.arg (visit h room)).snd.fst

theorem visit_state (h : NatE e n) (room : ShortStates e n x) :
    Build (visit h room) (fun j => x (row j) (col j)) := (Build.arg (visit h room)).snd.snd

theorem Build.fold (h : NatE e n) (budget : Subexp e.s n) (x : ι → ℕ → Data)
    (seed : Build e (fun i => x i 0)) (room : ShortStates e n x)
    (step : Build (visit h room) (fun j => x (row j) (col j+1))) :
    Build e (fun i => x i (n i)) := by
  obtain ⟨s,so,⟨kt,st⟩,⟨kp,sp⟩⟩ := step
  obtain ⟨a,ao,atime,ap⟩ := seed
  obtain ⟨c,co,ct,cp⟩ := h
  let time := fun i => (e.s.exp.size i)^kt
  let live := fun i => (e.s.poly.size i)^kp
  have T : Subexp e.s time := ⟨kt,fun _ => le_rfl⟩
  have P : Poly e.s live := ⟨kp,fun _ => le_rfl⟩
  have g (i : ι) := Run.go_budget (e.arg i) s.eval (a.eval (e.arg i)) (x i)
    (n i) (time i) (live i) (ao i) (fun j hj =>
      ⟨so ⟨i,j,hj⟩,st ⟨i,j,hj⟩,sp ⟨i,j,hj⟩⟩) (n i) le_rfl
  refine ⟨.fold c a s,?_,((ct.add (atime.add (budget.mul (T.add (Bound.lit _ 1))))).add
    (Bound.lit _ 1)).down ?_,((cp.add (ap.max P)).add (Bound.lit _ 1)).down ?_⟩
  · intro i
    simp only [Cmd.eval,Run.thenDo,co,Data.num_n]
    exact (g i).1
  · intro i
    simp only [Cmd.eval,Run.thenDo,co,Data.num_n]
    exact Nat.add_le_add_right (Nat.add_le_add_left (g i).2.1 _) _
  · intro i
    simp only [Cmd.eval,Run.thenDo,co,Data.num_n]
    exact Nat.add_le_add_right (Nat.add_le_add_left (g i).2.2 _) _

def current (room : ShortStates e n x) : Env (Rows n) :=
  (e.pull row).push (fun j => x (row j) (col j)) room

theorem current_over (room : ShortStates e n x) : Over e (current room) row :=
  ⟨rfl,(Build.arg (current room)).fst⟩

theorem current_state (room : ShortStates e n x) :
    Build (current room) (fun j => x (row j) (col j)) := (Build.arg (current room)).snd

theorem Build.loop (h : NatE e n) (budget : Subexp e.s n) (x : ι → ℕ → Data)
    (seed : Build e (fun i => x i 0)) (room : ShortStates e n x)
    (step : Build (current room) (fun j => x (row j) (col j+1))) :
    Build e (fun i => x i (n i)) :=
  Build.fold h budget x seed room
    (((visit_over h room).arg.pair (visit_state h room)).comp step)

theorem NatE.fold (h : NatE e n) (budget : Subexp e.s n) (y : ι → ℕ → ℕ)
    (seed : NatE e (fun i => y i 0))
    (room : Poly (scaleAt e.s (row (n:=n))) (fun j => bits (y (row j) (col j))))
    (step : NatE (visit h (x:=fun i j => .n (y i j)) (room.add (Bound.lit _ 1)))
      (fun j => y (row j) (col j+1))) :
    NatE e (fun i => y i (n i)) :=
  Build.fold h budget (fun i j => .n (y i j)) seed (room.add (Bound.lit _ 1)) step

theorem NatE.pow (a : NatE e u) (h : NatE e n) (p : Poly e.s n) :
    NatE e (fun i => (u i)^(n i)) := by
  have r : ShortStates e n (fun i j => .n ((u i)^j)) := by
    refine (((poly_pull (a.width.mul p) row).add (Bound.lit _ 1)).add
      (Bound.lit _ 1)).down ?_
    intro j
    apply Nat.succ_le_succ
    apply bits_upper
    rw [pow_mul]
    have l : u (row j) ≤ 2^bits (u (row j)) :=
      (Nat.le_succ _).trans (Parameters.floor _)
    exact (Nat.pow_le_pow_left l _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (col_lt j).le)
  apply Build.fold h p.time (fun i j => .n ((u i)^j)) _ r
  · have w : NatE (visit h r) (fun j => (u (row j))^(col j)) := visit_state h r
    exact (w.mul (a.lift (visit_over h r))).congr fun j => (pow_succ _ _).symm
  · exact (lit e 1).congr fun _ => (pow_zero _).symm

end ECDLP.RAM

