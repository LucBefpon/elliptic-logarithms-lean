import Review.formal.PostOrdinalTable
import Review.formal.PostOrdinalTrace

/-!
# Direct bounded tape interpreter

A complete configuration fits in a state index, a head index and a
vector of S+1 letters. Each step uses the fixed rectangular table and
either updates one symbol or moves the head by one cell. An attempted
exit from this array is rejected. A successful computation must end at
an actual halt entry of the table.
-/
namespace ECDLP.Post.Ordinal
set_option autoImplicit false
open Turing

structure Snapshot (m n S : ℕ) where
  state : State n
  head : Fin (S+1)
  tape : Vector (Letter m) (S+1)

variable {m n S : ℕ}

/-- Reject a move beyond the represented interval. -/
def position (S : ℕ) (p : ℤ) : Option (Fin (S+1)) :=
  if h : 0 ≤ p ∧ p ≤ S then some ⟨p.toNat,by omega⟩ else none

def read (A : Table m n) (c : Snapshot m n S) : Entry m n :=
  A[c.state.val][c.tape[c.head.val].val]

def advance (A : Table m n) (c : Snapshot m n S) : Option (Snapshot m n S) :=
  match read A c with
  | none => none
  | some (q,.move .left) =>
    (position S ((c.head.val:ℤ)-1)).map fun i => ⟨q,i,c.tape⟩
  | some (q,.move .right) =>
    (position S ((c.head.val:ℤ)+1)).map fun i => ⟨q,i,c.tape⟩
  | some (q,.write a) => some ⟨q,c.head,c.tape.set c.head.val a⟩

def display (S : ℕ) (x : List (Letter m)) : Vector (Letter m) (S+1) :=
  Vector.ofFn fun i => x.getD i.val 0

def initial (n S : ℕ) (x : List (Letter m)) : Snapshot m n S :=
  ⟨0,0,display S x⟩

def simulate (A : Table m n) (x : List (Letter m)) (t S : ℕ) : Option (Snapshot m n S) :=
  (fun c : Option (Snapshot m n S) => c.bind (advance A))^[t] (some (initial n S x))

private def cursor (S : ℕ) (p : ℤ) : Fin (S+1) := ⟨min p.toNat S,by omega⟩

private theorem cursor_val {p : ℤ} (u : 0 ≤ p) (v : p ≤ S) :
    ((cursor S p).val : ℤ) = p := by
  unfold cursor
  simp only
  omega

private theorem position_eq {p : ℤ} (u : 0 ≤ p) (v : p ≤ S) :
    position S p = some (cursor S p) := by
  rw [position,dite_eq_left ⟨u,v⟩]
  exact congrArg some (Fin.ext (show p.toNat = min p.toNat S by omega))

private def line (S : ℕ) (T : Tape (Letter m)) (p : ℤ) :=
  Vector.ofFn fun i : Fin (S+1) => T.nth (i.val-p)

private theorem head_eq {p : ℤ} (T : Tape (Letter m)) (u : 0 ≤ p) (v : p ≤ S) :
    (line S T p)[(cursor S p).val] = T.head := by
  simp only [line,Vector.getElem_ofFn,cursor_val u v,sub_self]
  rfl

private theorem line_left (S : ℕ) (T : Tape (Letter m)) (p : ℤ) :
    line S (T.move .left) (p + -1) = line S T p := by
  apply Vector.ext
  intro i h
  simp only [line,Vector.getElem_ofFn,Tape.move_left_nth]
  exact congrArg T.nth (by omega)

private theorem line_right (S : ℕ) (T : Tape (Letter m)) (p : ℤ) :
    line S (T.move .right) (p+1) = line S T p := by
  apply Vector.ext
  intro i h
  simp only [line,Vector.getElem_ofFn,Tape.move_right_nth]
  exact congrArg T.nth (by omega)

private theorem line_write {p : ℤ} (T : Tape (Letter m)) (a : Letter m)
    (u : 0 ≤ p) (v : p ≤ S) :
    line S (T.write a) p = (line S T p).set (cursor S p).val a := by
  apply Vector.ext
  intro i h
  have e := cursor_val u v
  simp only [line,Vector.getElem_set,Vector.getElem_ofFn,Tape.write_nth]
  split <;> split <;> first | rfl | omega

private theorem line_init (S : ℕ) (x : List (Letter m)) :
    line S (Tape.mk₁ x) 0 = display S x := by
  apply Vector.ext
  intro i h
  simp only [line,display,Vector.getElem_ofFn,sub_zero,Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,
    ListBlank.nth_mk,←List.getD_default_eq_getI]
  rfl

private def snapshot (S : ℕ) (x : TM0.Cfg (Letter m) (State n)) (p : ℤ) : Snapshot m n S :=
  ⟨x.q,cursor S p,line S x.Tape p⟩

private theorem read_eq (A : Table m n) (x : TM0.Cfg (Letter m) (State n)) {p : ℤ}
    (u : 0 ≤ p) (v : p ≤ S) :
    read A (snapshot S x p) = machine A x.q x.Tape.head := by
  change machine A x.q ((line S x.Tape p)[(cursor S p).val]) = _
  rw [head_eq _ u v]

private theorem advance_eq {A : Table m n} {x y : TM0.Cfg (Letter m) (State n)}
    {p p' : ℤ} (u : 0 ≤ p) (v : p ≤ S) (u' : 0 ≤ p') (v' : p' ≤ S)
    (step : TM0.step (machine A) x = some y) (move : p' = p + shift (machine A) x) :
    advance A (snapshot S x p) = some (snapshot S y p') := by
  rcases x with ⟨q,T⟩
  rw [advance,read_eq A _ u v]
  cases e : machine A q T.head with
  | none => simp only [TM0.step,e,Option.map_none] at step; contradiction
  | some w =>
    rcases w with ⟨r,(_ | a)⟩
    · rename_i d
      cases d
      · simp only [TM0.step,e,Option.map_some,Option.some.injEq] at step
        simp only [shift,e] at move
        subst y p'
        simp only [snapshot,cursor_val u v,sub_eq_add_neg,position_eq u' v',Option.map_some,
          line_left]
      · simp only [TM0.step,e,Option.map_some,Option.some.injEq] at step
        simp only [shift,e] at move
        subst y p'
        simp only [snapshot,cursor_val u v,position_eq u' v',Option.map_some,line_right]
    · simp only [TM0.step,e,Option.map_some,Option.some.injEq] at step
      simp only [shift,e,add_zero] at move
      subst y p'
      simp only [snapshot,line_write _ _ u v]

private theorem halt_entry {A : Table m n} {x : TM0.Cfg (Letter m) (State n)}
    (h : TM0.step (machine A) x = none) : machine A x.q x.Tape.head = none := by
  rcases x with ⟨q,T⟩
  cases e : machine A q T.head with
  | none => rfl
  | some _ => simp only [TM0.step,e,Option.map_some] at h; contradiction

theorem on_array {A : Table m n} {x y : List (Letter m)} {t : ℕ}
    (h : Trajectory (machine A) x y t S) :
    ∃ c, simulate A x t S = some c ∧ c.head = 0 ∧ c.tape = display S y ∧ read A c = none := by
  obtain ⟨_,_,_,c,p,start,zero,step,inside,last,out,halt⟩ := h
  have cursor_zero : cursor S 0 = 0 := by
    apply Fin.ext
    simp [cursor]
  have agrees (i : ℕ) (hi : i ≤ t) :
      simulate A x i S = some (snapshot S (c i) (p i)) := by
    induction i with
    | zero =>
      rw [start,zero]
      change some (initial n S x) = _
      simp only [initial,snapshot,TM0.init,cursor_zero,line_init]
      rfl
    | succ i ih =>
      have lt : i < t := hi
      have src := inside i lt.le
      have tgt := inside (i+1) hi
      have back := ih lt.le
      unfold simulate at back ⊢
      rw [Function.iterate_succ_apply',back,Option.bind_some]
      exact advance_eq src.1 src.2.1 tgt.1 tgt.2.1 (step i lt).1 (step i lt).2
  have atEnd := inside t le_rfl
  refine ⟨_,agrees t le_rfl,?_,?_,?_⟩
  · rw [last]
    exact cursor_zero
  · change line S (c t).Tape (p t) = _
    rw [last,out,line_init]
  · rw [read_eq A _ atEnd.1 atEnd.2.1]
    exact halt_entry halt

#print axioms on_array

end ECDLP.Post.Ordinal
