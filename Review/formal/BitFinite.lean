import Review.formal.BitFiniteCompile
import Review.formal.BitFiniteLocal

/-!
# Fixed-stack, finite-state realization at one transition per trace tick

The alphabet has 32 symbols. The controller can inspect, pop or push
one stack head, make a pure state change, or halt. Halting is stable.
The total number of allocated stack bottoms is constant over all inputs
of a compiled program. The space assertion holds at every prefix of the
run, including the initial and all halted configurations.
-/
namespace ECDLP.BitStacks.FiniteControl
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine (Reg)
variable {A B : Type} {p q : Prog} {s t u : Pile} {x y : Strip}
    {i j k l m n : ℕ}

def single (j : Fin k) (x : Strip) : File k := fun i => if i=j then x else []

structure Machine where
  k : ℕ
  Q : Type
  finite : Finite Q
  start : Q
  input : Fin k
  output : Q → Fin k
  cmd : Q → Op k Q

attribute [instance] Machine.finite

namespace Machine
variable (M : Machine)

abbrev Config := M.Q × File M.k

def step (c : M.Config) := (M.cmd c.1).step c.1 c.2

def run (x : Strip) (n : ℕ) := M.step^[n] (M.start,single M.input x)

def Halted (c : M.Config) (y : Strip) : Prop :=
  M.cmd c.1 = .halt ∧ c.2 = single (M.output c.1) y

def Realizes (x y : Strip) (t m : ℕ) : Prop :=
  (∀ i, t ≤ i → M.Halted (M.run x i) y) ∧
  ∀ i, cells (M.run x i).2 ≤ m

theorem Realizes.atTime {M : Machine} (h : M.Realizes x y i m) :
    M.Halted (M.run x i) y := h.1 i le_rfl

theorem Realizes.grow {M : Machine} (h : M.Realizes x y i m) (time : i ≤ j) (space : m ≤ n) :
    M.Realizes x y j n :=
  ⟨fun l a => h.1 l (time.trans a),fun l => (h.2 l).trans space⟩

end Machine

variable [NeZero k]

def initial (k : ℕ) [NeZero k] : Layout k := ⟨[0],by simp⟩

theorem start_matches (x : Strip) : Matches (initial k) (single 0 x) [x] where
  view := by simp [initial,single]
  unused j h := by simp [initial] at h; simp [single,h]

theorem end_matches {L : Layout k} {v : File k} (h : Matches L v [y]) :
    v = single (top L.val) y := by
  obtain ⟨i,b,e,hj,hb⟩ := List.map_eq_cons_iff.mp h.view
  have z : b = [] := List.map_eq_nil_iff.mp hb
  rw [z] at e
  have idx : top L.val = i := by rw [e];rfl
  rw [idx]
  funext l
  by_cases hh : l=i
  · subst l
    simpa [single] using hj
  · simpa [single,hh] using h.unused l (by simp [e,hh])

def implement (g : Graph) (k : ℕ) [NeZero k] : Machine where
  k := k
  Q := Option g.Q × Layout k
  finite := inferInstance
  start := (some g.entry,initial k)
  input := 0
  output q := top q.2.val
  cmd
    | (none,_) => .halt
    | (some q,L) => route L (g.code q)

theorem implemented {g : Graph} {q z : Option g.Q} (h : Walk g k m q s z t i)
    (exit : z = none) {L : Layout k} {v : File k} (entry : Matches L v s) :
    (∀ j, i ≤ j → ∃ L' v',
        (implement g k).step^[j] ((q,L),v) = ((none,L'),v') ∧ Matches L' v' t) ∧
    ∀ j, cells ((implement g k).step^[j] ((q,L),v)).2 ≤ m+k := by
  induction h generalizing L v with
  | done _ room =>
    subst exit
    have h : (implement g k).step ((none,L),v) = ((none,L),v) := rfl
    exact ⟨fun j _ => ⟨L,v,Function.iterate_fixed h j,entry⟩,
      fun j => by rw [Function.iterate_fixed h]; exact entry.bound room⟩
  | @step q s r u z t i _ room head rest ih =>
    obtain ⟨L',v',one,next⟩ := routed head (some q,L) entry rest.initial.1
    have a : (implement g k).step ((some q,L),v) = ((r,L'),v') := one
    obtain ⟨halt,bound⟩ := ih exit next
    constructor
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [Function.iterate_succ_apply,a]
        exact halt j (by omega)
    · intro j
      cases j with
      | zero => exact entry.bound room
      | succ j =>
        rw [Function.iterate_succ_apply,a]
        exact bound j

def machine (p : Prog) : Machine :=
  implement (compile p) ((compile p).extra+1)

theorem realizes (h : Runs p [x] [y] i m) :
    (machine p).Realizes x y i (m+(machine p).k) := by
  obtain ⟨a,b,t,time,room⟩ := h
  have walk : Walk (compile p) ((compile p).extra+1) m
      (some (compile p).entry) [x] none [y] i :=
    (compiled t).grow (by rw [List.length_singleton,Nat.add_comm]) room time
  obtain ⟨done,bound⟩ := implemented walk rfl (start_matches x)
  refine ⟨?_,bound⟩
  intro j hj
  obtain ⟨L,v,eq,res⟩ := done j hj
  change (machine p).run x j = ((none,L),v) at eq
  rw [eq]
  exact ⟨rfl,end_matches (k:=(compile p).extra+1) res⟩

end ECDLP.BitStacks.FiniteControl
