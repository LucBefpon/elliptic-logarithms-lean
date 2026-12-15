import Review.formal.BitFiniteNames

/-!
# Local instructions and one-transition simulation

A transition can only read the single named head, push a symbol there,
pop one symbol, or make a pure finite-control move. The apparent list
operations in routing take place on the finite set of directories in
the control table. They never traverse a stack's contents.
-/
namespace ECDLP.BitStacks.FiniteControl
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine (Reg)
variable {A B : Type} {p q : Prog} {s t u : Pile} {x y : Strip}
    {i j k l m n : ℕ}

inductive Op (k : ℕ) (Q : Type) where
  | halt
  | jump (next : Q)
  | inspect (j : Fin k) (next : Option Symbol → Q)
  | put (j : Fin k) (a : Symbol) (next : Q)
  | pop (j : Fin k) (next : Q)

def Op.step (old : A) (v : File k) : Op k A → A × File k
  | .halt => (old,v)
  | .jump q => (q,v)
  | .inspect j g => (g (v j).head?,v)
  | .put j a q => (q,Function.update v j (a::v j))
  | .pop j q => (q,Function.update v j (v j).tail)

variable [NeZero k] {L : Layout k} {v : File k}

def top (l : List (Fin k)) := l.head?.getD 0

def route (L : Layout k) : Inst A → Op k (A × Layout k)
  | .jump q => .jump (q,L)
  | .start d q =>
    .jump (q,rename (L.val.take d ++ fresh L.val :: L.val.drop d))
  | .finish d q =>
    .jump (q,rename (L.val.take d ++ (L.val.drop d).tail))
  | .swap d q =>
    let l := L.val.drop d
    .jump (q,rename (L.val.take d ++ top l.tail :: top l :: l.tail.tail))
  | .put d a q => .put (top (L.val.drop d)) a (q,L)
  | .pop d q => .pop (top (L.val.drop d)) (q,L)
  | .inspect d g => .inspect (top (L.val.drop d)) fun z => (g z,L)

theorem routed {a : Inst A} {q : A} (h : Does a s q t) (old : A × Layout k)
    (active : Matches L v s) (room : t.length ≤ k) :
    ∃ L' v', (route L a).step old v = ((q,L'),v') ∧ Matches L' v' t := by
  cases h with
  | jump => exact ⟨L,v,rfl,active⟩
  | start =>
    obtain ⟨b,c,e,rfl,rfl⟩ := List.map_eq_append_iff.mp active.view
    have nd : b.length+c.length < k := by
      simp only [List.length_append,List.length_map,List.length_cons] at room
      omega
    refine ⟨_,_,?_,active.add b c e nd⟩
    simp only [route,List.length_map,e,List.take_left,List.drop_left,Op.step]
  | finish =>
    obtain ⟨b,c,e,rfl,u⟩ := List.map_eq_append_iff.mp active.view
    obtain ⟨j,c,rfl,hj,rfl⟩ := List.map_eq_cons_iff.mp u
    refine ⟨_,_,?_,active.remove b c j e hj⟩
    simp only [route,List.length_map,e,List.take_left,List.drop_left,List.tail_cons,Op.step]
  | swap =>
    obtain ⟨b,c,e,rfl,u⟩ := List.map_eq_append_iff.mp active.view
    obtain ⟨j,c,rfl,rfl,u'⟩ := List.map_eq_cons_iff.mp u
    obtain ⟨l,c,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp u'
    refine ⟨_,_,?_,active.swap b c j l e⟩
    simp only [route,List.length_map,e,List.take_left,List.drop_left,List.tail_cons,Op.step]
    rfl
  | put _ _ _ a =>
    obtain ⟨b,c,e,rfl,u⟩ := List.map_eq_append_iff.mp active.view
    obtain ⟨j,c,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp u
    refine ⟨_,_,?_,active.update b c j e (a::v j)⟩
    simp only [route,List.length_map,e,List.drop_left,Op.step]
    rfl
  | pop _ x =>
    obtain ⟨b,c,e,rfl,u⟩ := List.map_eq_append_iff.mp active.view
    obtain ⟨j,c,rfl,hj,rfl⟩ := List.map_eq_cons_iff.mp u
    refine ⟨_,_,?_,active.update b c j e x⟩
    simp only [route,List.length_map,e,List.drop_left,Op.step,
      show top (j::c) = j from rfl,hj,List.tail_cons]
  | inspect =>
    obtain ⟨b,c,e,rfl,u⟩ := List.map_eq_append_iff.mp active.view
    obtain ⟨j,c,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp u
    refine ⟨L,v,?_,active⟩
    simp only [route,List.length_map,e,List.drop_left,Op.step]
    rfl

end ECDLP.BitStacks.FiniteControl
