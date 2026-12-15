import Review.formal.PostMachine

/-!
# Simulating one physical stack instruction
The cost is at most two track scans and a constant. Popping an empty
stack leaves both the data and the distinguished boundary mark intact.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {A : Machine} {q r : A.Q} {v : File A.k}

def cost (N : ℕ) := 2*N+6

theorem seek_from (q : A.Q) (v : File A.k) (a : Fin A.k) (p : cells v ≤ N)
    (h : target A q = a) (e : first A q mark = (⟨.seek,q⟩,.move .right)) :
    Walk A (N+1) (body v) 0 ⟨.ready,q⟩ (body v) ((v a).length+1) ⟨.seek,q⟩
      (1+(v a).length) := by
  refine Travel.thenDo (n:=1) ?_ (seek q v a h p le_rfl)
  apply Travel.right (by omega)
  exact congrArg some e

theorem return_top (q : A.Q) (v : File A.k) (a : Fin A.k) (p : cells v ≤ N)
    (h : target A q = a) (e : first A q mark = (⟨.seek,q⟩,.move .right))
    (d : ∀ x, found A q x = (⟨.top,q⟩,.move .left)) :
    Walk A (N+1) (body v) 0 ⟨.ready,q⟩ (body v) (v a).length ⟨.top,q⟩
      (1+(v a).length+1) := by
  have r := length_le v a
  refine (seek_from q v a p h e).thenDo (Travel.left (by omega) ?_)
  change table A _ (false,body v (v a).length) = _
  simp only [table,h,at_end,Option.isSome_none,Bool.false_eq_true,ite_false,d]

theorem action_put (q r : A.Q) (v : File A.k) (a : Fin A.k) (b : Symbol)
    (p : cells v ≤ N) (e : A.cmd q = .put a b r) :
    Walk A (N+1) (body v) 0 ⟨.ready,q⟩ (body (putFile v a b)) 0 ⟨.ready,r⟩ (cost N) := by
  have h := length_le v a
  have y := seek_from q v a p (by rw [target,e]) (by rw [first,e])
  have w : Walk A (N+1) (body v) ((v a).length+1) ⟨.seek,q⟩
      (body (putFile v a b)) ((v a).length+1) ⟨.back,r⟩ 1 := by
    apply Travel.put (by omega) _ (put_away a b v)
    rw [table,target,e,put_here]
    simp only [at_end,Option.isSome_none,Bool.false_eq_true,ite_false,found,e]
  exact ((y.thenDo w).thenDo (back r _ (by omega))).grow (by unfold cost;omega)

theorem action_read (q : A.Q) (v : File A.k) (a : Fin A.k) (f : Option Symbol → A.Q)
    (p : cells v ≤ N) (e : A.cmd q = .inspect a f) :
    Walk A (N+1) (body v) 0 ⟨.ready,q⟩ (body v) 0 ⟨.ready,f (v a).head?⟩ (cost N) := by
  have h := length_le v a
  have y := return_top q v a p (by rw [target,e]) (by rw [first,e]) (by intro;rw [found,e])
  have w : Walk A (N+1) (body v) (v a).length ⟨.top,q⟩
      (body v) (v a).length ⟨.back,f (v a).head?⟩ 1 := by
    apply Travel.same (by omega)
    rw [table,inspect,e]
    simp only [last_eq]
  exact ((y.thenDo w).thenDo (back _ _ (by omega))).grow (by unfold cost;omega)

theorem pop_write (q r : A.Q) (v : File A.k) (a : Fin A.k) (p : cells v ≤ N)
    (e : A.cmd q = .pop a r) :
    Walk A (N+1) (body v) (v a).length ⟨.top,q⟩
      (body (popFile v a)) (v a).length ⟨.back,r⟩ 1 := by
  have h := length_le v a
  by_cases z : v a=[]
  · have k : popFile v a=v := by
      rw [popFile,show (v a).tail=v a by rw [z]; rfl,Function.update_eq_self]
    rw [k,z,List.length_nil]
    apply Travel.same (Nat.zero_le _)
    change table A _ mark = _
    have b : Function.update (vacant (k:=A.k)) a none = vacant :=
      Function.update_eq_self a vacant
    simp only [table,inspect,e,mark,b]
    rfl
  have l : (v a).length=(v a).tail.length+1 := by
    rw [List.length_tail]
    have := List.length_pos_iff.mpr z
    omega
  rw [l]
  apply Travel.put (by omega) _ (pop_away a v)
  rw [table,inspect,e,pop_here]

theorem action_pop (q r : A.Q) (v : File A.k) (a : Fin A.k)
    (p : cells v ≤ N) (e : A.cmd q = .pop a r) :
    Walk A (N+1) (body v) 0 ⟨.ready,q⟩ (body (popFile v a)) 0 ⟨.ready,r⟩ (cost N) := by
  have h := length_le v a
  have y := return_top q v a p (by rw [target,e]) (by rw [first,e]) (by intro;rw [found,e])
  exact ((y.thenDo (pop_write q r v a p e)).thenDo (back r _ (by omega))).grow (by unfold cost;omega)

theorem action (A : Machine) (x : A.Config) (p : cells x.2 ≤ N) :
    Walk A (N+1) (body x.2) 0 ⟨.ready,x.1⟩
      (body (A.step x).2) 0 ⟨.ready,(A.step x).1⟩ (cost N) := by
  rcases x with ⟨q,v⟩
  change cells v ≤ N at p
  simp only [Machine.step]
  cases e : A.cmd q with
  | halt => exact (Travel.nil (Nat.zero_le _)).grow (Nat.zero_le _)
  | jump r =>
    change Walk A (N+1) (body v) 0 ⟨.ready,q⟩ (body v) 0 ⟨.ready,r⟩ _
    apply Travel.grow _ (show 1 ≤ cost N by unfold cost;omega)
    apply Travel.same (Nat.zero_le _)
    rw [table,first,e]
  | inspect a f => exact action_read q v a f p e
  | put a b r => exact action_put q r v a b p e
  | pop a r => exact action_pop q r v a p e

end ECDLP.Post

