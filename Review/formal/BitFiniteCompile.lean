import Review.formal.BitFiniteGraph

/-!
# Local control flow and a compile-time bound on temporary stacks

The saved first stack of an under-block is represented by increasing
all literal offsets in its control graph. In a loop the exits of the
body unconditionally return to the head test. The length requirement
on a successful body is what keeps the number of slots bounded.
-/
namespace ECDLP.BitStacks.FiniteControl
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine (Reg)
variable {A B : Type} {p q : Prog} {s t u : Pile} {x y : Strip}
    {i j k l m n : ℕ}

attribute [local instance] registers

namespace Graph

def atom (v : Inst (Option Unit)) : Graph :=
  ⟨Unit,inferInstance,(),fun _ => v,1⟩

def shift (a : Graph) : Graph :=
  {a with code := fun q => (a.code q).shift}

def into (a b : Graph) : Option a.Q → Option (a.Q ⊕ b.Q)
  | none => some (.inr b.entry)
  | some k => some (.inl k)

def seq (a b : Graph) : Graph where
  Q := a.Q ⊕ b.Q
  finite := inferInstance
  entry := .inl a.entry
  code := fun
    | .inl q => (a.code q).map (into a b)
    | .inr q => (b.code q).map (Option.map Sum.inr)
  extra := a.extra + b.extra

def peek (h : Option Symbol → Graph) : Graph where
  Q := Option (Σ z, (h z).Q)
  finite := inferInstance
  entry := none
  code := fun
    | none => .inspect 0 fun z => some (some ⟨z,(h z).entry⟩)
    | some ⟨z,q⟩ => ((h z).code q).map (Option.map fun k => some ⟨z,k⟩)
  extra := ∑ z, (h z).extra

def loop (test : Option Symbol → Bool) (a : Graph) : Graph where
  Q := Option a.Q
  finite := inferInstance
  entry := none
  code := fun
    | none => .inspect 0 fun z => if test z then some (some a.entry) else none
    | some k => (a.code k).map some
  extra := a.extra

abbrev Complete (a : Graph) (s t : Pile) (i m : ℕ) :=
  Walk a (s.length+a.extra) m (some a.entry) s none t i

theorem single {v : Inst (Option Unit)} (h : Does v s none t)
    (len : t.length ≤ s.length+1) (h₁ : mass s ≤ m) (h₂ : mass t ≤ m) :
    (atom v).Complete s t 1 m :=
  .step (Nat.le_succ _) h₁ h (.done len h₂)

theorem protect {a : Graph} (h : a.Complete s t i m) (x : Strip) :
    a.shift.Complete (x::s) (x::t) (i+1) (x.length+1+m) :=
  (h.protect x).grow (by simp only [List.length_cons,shift]; omega) le_rfl (Nat.le_succ _)

theorem chain {a b : Graph} (h : a.Complete s t i m) (w : b.Complete t u j n) :
    (seq a b).Complete s u (i+j+1) (max m n) := by
  have q := h.rewire (seq a b) (into a b) Sum.inl (fun _ => rfl) (fun _ => rfl)
  have z := w.rewire (seq a b) (Option.map Sum.inr) Sum.inr (fun _ => rfl) (fun _ => rfl)
  have d := h.last.1
  have y := q.grow (Nat.le_add_right (s.length+a.extra) b.extra) (le_max_left m n) le_rfl
  have r := z.grow (Nat.add_le_add_right d b.extra) (le_max_right m n) le_rfl
  exact (y.append r).grow (by rw [Nat.add_assoc];exact le_rfl) le_rfl (Nat.le_succ _)

theorem component [Fintype A] (f : A → ℕ) (a : A) :
    f a ≤ ∑ i, f i := Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

theorem branch {h : Option Symbol → Graph}
    (a : (h x.head?).Complete (x::s) t i m) :
    (peek h).Complete (x::s) t (i+1) m := by
  have z := a.rewire (peek h) (Option.map fun q => some ⟨x.head?,q⟩)
    (fun q => some ⟨x.head?,q⟩) (fun _ => rfl) (fun _ => rfl)
  have bound : (h x.head?).extra ≤ (peek h).extra :=
    component (fun v => (h v).extra) x.head?
  exact .step (Nat.le_add_right _ _) a.initial.2
    (Does.inspect (A:=Option (peek h).Q) [] x s fun v => some (some ⟨v,(h v).entry⟩))
    (z.grow (Nat.add_le_add_left bound _) le_rfl le_rfl)

variable {test : Option Symbol → Bool}

theorem stop (a : Graph) (h : test x.head? = false) :
    (loop test a).Complete (x::s) (x::s) 1 (mass (x::s)) := by
  have v : Does ((loop test a).code (loop test a).entry) (x::s) none (x::s) := by
    have l := Does.inspect [] x s (fun z => if test z then some (some a.entry) else none)
    rw [h,ite_eq_right (by decide)] at l
    exact l
  exact .step (Nat.le_add_right _ _) le_rfl v (.done (Nat.le_add_right _ _) le_rfl)

theorem iterate {a : Graph} (h : test x.head? = true) (v : a.Complete (x::s) t i m)
    (same : t.length = s.length+1) (w : (loop test a).Complete t u j n) :
    (loop test a).Complete (x::s) u (i+j+1) (max m n) := by
  have z := v.rewire (loop test a) some some (fun _ => rfl) (fun _ => rfl)
  have first : Does ((loop test a).code (loop test a).entry)
      (x::s) (some (some a.entry)) (x::s) := by
    have l := Does.inspect [] x s (fun z => if test z then some (some a.entry) else none)
    rw [h,ite_eq_left rfl] at l
    exact l
  refine .step (Nat.le_add_right _ _) (v.initial.2.trans (le_max_left _ _)) first ?_
  exact (z.grow le_rfl (le_max_left m n) le_rfl).append
    (w.grow (by rw [same]; exact le_rfl) (le_max_right _ _) le_rfl)

end Graph

def compile : Prog → Graph
  | .skip => .atom (.jump none)
  | .start => .atom (.start 0 none)
  | .finish => .atom (.finish 0 none)
  | .put a => .atom (.put 0 a none)
  | .pop => .atom (.pop 0 none)
  | .swap => .atom (.swap 0 none)
  | .under p => (compile p).shift
  | .seq p q => .seq (compile p) (compile q)
  | .peek h => .peek (fun z => compile (h z))
  | .loop g p => .loop g (compile p)

theorem compiled (h : Trace p s t i m) : (compile p).Complete s t i m := by
  induction h with
  | skip => exact Graph.single (.jump none _) (Nat.le_succ _) le_rfl le_rfl
  | start => exact Graph.single (.start [] _ _) le_rfl (by simp) le_rfl
  | finish => exact Graph.single (.finish [] _ _) (by simp; omega) le_rfl (by simp)
  | put => exact Graph.single (.put [] _ _ _ _) (Nat.le_succ _) (by simp) le_rfl
  | pop => exact Graph.single (.pop [] _ _ _ _) (Nat.le_succ _) le_rfl (by simp)
  | swap => exact Graph.single (.swap [] _ _ _ _) (Nat.le_succ _) le_rfl (by simp; omega)
  | under x _ h => exact Graph.protect h x
  | seq _ _ h w => exact Graph.chain h w
  | peek _ h => exact Graph.branch h
  | stop h => exact Graph.stop _ h
  | more h _ e _ v w => exact Graph.iterate h v e w

end ECDLP.BitStacks.FiniteControl
