import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Basic

/-!
# First-order stack semantics for bounded depth-first computations

A jump is a tail call. A call pushes a single continuation. Returning
to that continuation takes one step, independently of the number of
siblings left to process. A terminal return on the empty stack is a
fixed point. The guard describes legal active, suspended and returned
records and can include numerical bounds on every field.

The relation Run uses exact time and height. Within admits upper
bounds without requiring the executable algorithm to compute its
actual running time. No continuations of function type are generated.
-/

namespace ECDLP.Gauss.Stack

variable {A K R : Type}


inductive Action (A K R : Type) where
  | done (result : R)
  | jump (a : A)
  | call (a : A) (k : K)

structure Program (A K R : Type) where
  enter : A → Action A K R
  resume : K → R → A

structure State (A K R : Type) where
  focus : A ⊕ R
  stack : List K

structure Guard (A K R : Type) where
  active : A → Prop
  stored : K → Prop
  result : R → Prop

def start (a : A) : State A K R := ⟨.inl a,[]⟩
def finish (r : R) : State A K R := ⟨.inr r,[]⟩

def Program.step (p : Program A K R) : State A K R → State A K R
  | ⟨.inl a,ks⟩ =>
    match p.enter a with
    | .done r => ⟨.inr r,ks⟩
    | .jump b => ⟨.inl b,ks⟩
    | .call b k => ⟨.inl b,k::ks⟩
  | ⟨.inr r,[]⟩ => finish r
  | ⟨.inr r,k::ks⟩ => ⟨.inl (p.resume k r),ks⟩

def Program.execute (p : Program A K R) (fuel : ℕ) (a : A) : State A K R :=
  p.step^[fuel] (start a)

structure Valid (g : Guard A K R) (x : State A K R) : Prop where
  focus : Sum.elim g.active g.result x.focus
  stored : ∀ k ∈ x.stack, g.stored k

structure Live (g : Guard A K R) (h : ℕ) (x : State A K R) : Prop extends Valid g x where
  height : x.stack.length ≤ h

inductive Run (p : Program A K R) (g : Guard A K R) : A → R → ℕ → ℕ → Prop where
  | done {a r} (valid : g.active a) (next : p.enter a = .done r) (ok : g.result r) :
    Run p g a r 1 0
  | jump {a b r t h} (valid : g.active a) (next : p.enter a = .jump b)
      (rest : Run p g b r t h) : Run p g a r (t+1) h
  | call {a b k s r t h u l} (valid : g.active a) (next : p.enter a = .call b k)
      (hold : g.stored k) (child : Run p g b s t h) (rest : Run p g (p.resume k s) r u l) :
    Run p g a r (t+u+2) (max (h+1) l)

/-- A finite segment carries a safety certificate at all instants
strictly before its endpoint. The next segment checks that endpoint. -/
structure Segment (p : Program A K R) (g : Guard A K R) (h : ℕ)
    (x y : State A K R) (t : ℕ) : Prop where
  out : p.step^[t] x = y
  live : ∀ i < t, Live g h (p.step^[i] x)

variable {p : Program A K R} {g : Guard A K R}
variable {a b : A} {k : K} {r s : R} {h i j l t u v w : ℕ}
variable {x y z : State A K R} {ks : List K}


theorem Segment.one (d : Live g h x) (e : p.step x = y) : Segment p g h x y 1 := by
  refine ⟨e,fun i hi => ?_⟩
  have : i = 0 := by omega
  subst i
  exact d

theorem Segment.link (d : Segment p g h x y t) (e : Segment p g h y z u) :
    Segment p g h x z (t+u) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,d.out,e.out]
  · intro i hi
    by_cases f : i < t
    · exact d.live _ f
    · have r : i = i-t+t := by omega
      rw [r,Function.iterate_add_apply,d.out]
      exact e.live _ (by omega)

theorem Segment.up (d : Segment p g h x y t) (e : h ≤ l) : Segment p g l x y t := by
  refine ⟨d.out,fun i hi => ?_⟩
  have a := d.live i hi
  exact ⟨a.toValid,Nat.le_trans a.height e⟩

theorem Run.active (d : Run p g a r t h) : g.active a := by cases d <;> assumption

theorem Run.result (d : Run p g a r t h) : g.result r := by induction d <;> assumption

theorem Run.positive (d : Run p g a r t h) : 0 < t := by cases d <;> omega

theorem Run.segment (d : Run p g a r t h) (ks : List K) (v : ∀ k ∈ ks, g.stored k) :
    Segment p g (ks.length+h) ⟨.inl a,ks⟩ ⟨.inr r,ks⟩ t := by
  induction d generalizing ks with
  | done valid next ok =>
    exact Segment.one ⟨⟨valid,v⟩,le_rfl⟩ (by simp [Program.step,next])
  | @jump a b r t h valid next rest ih =>
    have f : Segment p g (ks.length+h) ⟨.inl a,ks⟩ ⟨.inl b,ks⟩ 1 :=
      Segment.one ⟨⟨valid,v⟩,Nat.le_add_right _ _⟩ (by simp [Program.step,next])
    rw [Nat.add_comm t]
    exact f.link (ih ks v)
  | @call a b k s r t h u l valid next hold child rest ih jh =>
    let m := ks.length + max (h+1) l
    have w : ∀ x ∈ k::ks, g.stored x := List.forall_mem_cons.mpr ⟨hold,v⟩
    have f : Segment p g m ⟨.inl a,ks⟩ ⟨.inl b,k::ks⟩ 1 :=
      Segment.one ⟨⟨valid,v⟩,Nat.le_add_right _ _⟩ (by simp [Program.step,next])
    have y : Segment p g m ⟨.inr s,k::ks⟩ ⟨.inl (p.resume k s),ks⟩ 1 :=
      Segment.one ⟨⟨child.result,w⟩,by exact Nat.add_le_add_left (by omega) _⟩ rfl
    have g₀ : (k::ks).length+h ≤ m := by simp only [List.length_cons,m]; omega
    have g₁ : ks.length+l ≤ m := Nat.add_le_add_left (le_max_right _ _) _
    rw [show t+u+2 = 1+t+1+u by omega]
    exact ((f.link ((ih _ w).up g₀)).link y).link ((jh _ v).up g₁)

theorem Run.terminal (d : Run p g a r t h) (q : t ≤ i) : p.execute i a = finish r := by
  have e := (d.segment [] (by simp)).out
  unfold Program.execute start finish
  rw [show i = i-t+t by omega,Function.iterate_add_apply,e]
  exact Function.iterate_fixed (f:=p.step) rfl _

theorem Run.live (d : Run p g a r t h) (i : ℕ) : Live g h (p.execute i a) := by
  by_cases f : i < t
  · have z := (d.segment [] (by simp)).live i f
    simp only [List.length_nil,Nat.zero_add] at z
    exact z
  · rw [d.terminal (Nat.le_of_not_lt f)]
    exact ⟨⟨d.result,by simp [finish]⟩,Nat.zero_le _⟩

theorem Run.unique (d : Run p g a r t h) {g' : Guard A K R} (v : Run p g' a s u l) : r = s := by
  have e := (d.terminal (le_max_left t u)).symm.trans (v.terminal (le_max_right t u))
  exact Sum.inr.inj (congrArg State.focus e)

def Within (p : Program A K R) (g : Guard A K R) (a : A) (r : R) (t h : ℕ) : Prop :=
  ∃ u l, Run p g a r u l ∧ u ≤ t ∧ l ≤ h

theorem Run.within (d : Run p g a r t h) (q : t ≤ u) (y : h ≤ l) : Within p g a r u l :=
  ⟨t,h,d,q,y⟩

theorem Within.terminal (d : Within p g a r t h) (q : t ≤ i) : p.execute i a = finish r := by
  obtain ⟨_,_,z,y,_⟩ := d
  exact z.terminal (Nat.le_trans y q)

theorem Within.live (d : Within p g a r t h) (i : ℕ) : Live g h (p.execute i a) := by
  obtain ⟨_,_,z,_,w⟩ := d
  have q := z.live i
  exact ⟨q.toValid,Nat.le_trans q.height w⟩

theorem Within.up (d : Within p g a r t h) (q : t ≤ u) (y : h ≤ l) :
    Within p g a r u l := by
  obtain ⟨_,_,z,c,w⟩ := d
  exact z.within (Nat.le_trans c q) (Nat.le_trans w y)

theorem Within.done (x : g.active a) (y : p.enter a = .done r) (w : g.result r) :
    Within p g a r 1 0 := (Run.done x y w).within le_rfl le_rfl

theorem Within.jump (x : g.active a) (y : p.enter a = .jump b) (d : Within p g b r t h) :
    Within p g a r (t+1) h := by
  obtain ⟨_,_,z,c,w⟩ := d
  exact (Run.jump x y z).within (Nat.succ_le_succ c) w

theorem Within.call (x : g.active a) (y : p.enter a = .call b k) (w : g.stored k)
    (d : Within p g b s t h) (e : Within p g (p.resume k s) r u l) :
    Within p g a r (t+u+2) (max (h+1) l) := by
  obtain ⟨_,_,z,c,v⟩ := d
  obtain ⟨_,_,z',c',v'⟩ := e
  exact (Run.call x y w z z').within (Nat.add_le_add_right (Nat.add_le_add c c') _)
    (by omega)

theorem Within.active (d : Within p g a r t h) : g.active a := by
  obtain ⟨_,_,y,_⟩ := d
  exact y.active

theorem Within.result (d : Within p g a r t h) : g.result r := by
  obtain ⟨_,_,y,_⟩ := d
  exact y.result

theorem Within.unique (d : Within p g a r t h) {g' : Guard A K R}
    (v : Within p g' a s u l) : r = s := by
  obtain ⟨_,_,y,_⟩ := d
  obtain ⟨_,_,z,_⟩ := v
  exact y.unique z

theorem Program.execute_zero (p : Program A K R) (a : A) :
    p.execute 0 a = start a := rfl

theorem Program.execute_succ (p : Program A K R) (i : ℕ) (a : A) :
    p.execute (i+1) a = p.step (p.execute i a) :=
  Function.iterate_succ_apply' p.step i (start a)

end ECDLP.Gauss.Stack
