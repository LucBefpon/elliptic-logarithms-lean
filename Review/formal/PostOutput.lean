import Review.formal.PostAction

/-!
# Returning the unique answer to the starting track
The output pass handles coincident input and output tracks as well.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {A : Machine} {q r : A.Q} {v : File A.k}


theorem one_body (a : Fin k) (s : Strip) (i : ℕ) :
    body (single a s) i = Function.update vacant a s.reverse[i]? := by
  funext j
  by_cases h : j=a <;> simp [body,single,h,vacant]

theorem read_body (a : Fin k) (s : Strip) (i : ℕ) :
    body (single a s) i a=s.reverse[i]? := by rw [one_body,Function.update_self]

def stageOut (A : Machine) (q : A.Q) (s : Strip) (n : ℕ) : Grid A.k :=
  fun j => if j<n then body (single A.input s) j else body (single (A.output q) s) j

theorem stage_zero (q : A.Q) (s : Strip) :
    stageOut A q s 0 = body (single (A.output q) s) := by
  funext i
  simp [stageOut]

theorem stage_end (q : A.Q) (s : Strip) :
    stageOut A q s s.length = body (single A.input s) := by
  funext i
  rw [stageOut]
  split
  · rfl
  · have h : s.reverse[i]? = none := List.getElem?_eq_none (by rw [List.length_reverse];omega)
    rw [one_body,one_body,h]
    exact (Function.update_eq_self (A.output q) vacant).trans
      (Function.update_eq_self A.input vacant).symm

theorem emit (q : A.Q) (s : Strip) (sn : s.length ≤ N) (p : i < s.length) :
    Walk A (N+1) (stageOut A q s i) (i+1) ⟨.emit,q⟩
      (stageOut A q s (i+1)) (i+1) ⟨.advance,q⟩ 1 := by
  apply Travel.put (by omega)
  · have t : i<s.reverse.length := by rwa [List.length_reverse]
    rw [table]
    simp only [stageOut,lt_self_iff_false,ite_false,lt_add_one,ite_true,
      one_body,List.getElem?_eq_getElem t,Function.update_self]
    rfl
  intro j d
  by_cases y : j < i
  · simp only [stageOut,ite_eq_left y,ite_eq_left (show j < i+1 by omega)]
  simp only [stageOut,ite_eq_right y,ite_eq_right (show ¬ j < i+1 by omega)]

theorem copy (q : A.Q) (s : Strip) (sn : s.length ≤ N) (p : i ≤ s.length) :
    Walk A (N+1) (body (single (A.output q) s)) 1 ⟨.emit,q⟩
      (stageOut A q s i) (i+1) ⟨.emit,q⟩ (2*i) := by
  induction i with
  | zero =>
    rw [stage_zero,Nat.mul_zero]
    exact Travel.nil (by omega)
  | succ i ih =>
    have w := (ih (by omega)).thenDo (emit q s sn p)
    exact (w.thenDo (Travel.right (by omega) rfl)).grow (by omega)

def finalCost (N : ℕ) := 3*N+5

theorem finish (q : A.Q) (s : Strip) (sn : s.length ≤ N) (e : A.cmd q=.halt) :
    Walk A (N+1) (body (single (A.output q) s)) 0 ⟨.ready,q⟩
      (body (single A.input s)) 0 ⟨.done,q⟩ (finalCost N) := by
  have u := copy q s sn le_rfl
  rw [stage_end] at u
  have a : Walk A (N+1) (body (single (A.output q) s)) 0 ⟨.ready,q⟩
      (body (single (A.output q) s)) 1 ⟨.emit,q⟩ 1 := by
    apply Travel.right (by omega)
    rw [table,first,e]
  have b : Walk A (N+1) (body (single A.input s)) (s.length+1) ⟨.emit,q⟩
      (body (single A.input s)) s.length ⟨.rewind,q⟩ 1 := by
    apply Travel.left (by omega)
    change table A _ (false,body (single A.input s) s.length) = _
    have h : body (single A.input s) s.length=vacant := by
      rw [one_body,List.getElem?_eq_none List.length_reverse.le]
      exact Function.update_eq_self A.input vacant
    rw [h]
    rfl
  exact (((a.thenDo u).thenDo b).thenDo (rewind q _ (by omega))).grow
    (by unfold finalCost;omega)


end ECDLP.Post

