import Review.formal.BitModel
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# From structured stack programs to finite control graphs

Here a depth is a literal in an instruction. The number of stacks
is still allowed to vary in this intermediate language. A later
finite-control construction will keep all physical heads fixed.
-/
namespace ECDLP.BitStacks.FiniteControl
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine (Reg)
variable {A B : Type} {p q : Prog} {s t u : Pile} {x y : Strip}
    {i j k l m n : ℕ}

@[instance_reducible] def registers : Fintype Reg :=
  ⟨{.a,.b,.c,.d,.t},fun x => by cases x <;> simp⟩

attribute [local instance] registers

theorem alphabet : Fintype.card Symbol = 32 := by
  rw [Fintype.card_fun,Fintype.card_bool]
  decide

inductive Inst (A : Type) where
  | jump (next : A)
  | start (d : ℕ) (next : A)
  | finish (d : ℕ) (next : A)
  | put (d : ℕ) (a : Symbol) (next : A)
  | pop (d : ℕ) (next : A)
  | swap (d : ℕ) (next : A)
  | inspect (d : ℕ) (next : Option Symbol → A)

def Inst.map (f : A → B) : Inst A → Inst B
  | .jump q => .jump (f q)
  | .start d q => .start d (f q)
  | .finish d q => .finish d (f q)
  | .put d a q => .put d a (f q)
  | .pop d q => .pop d (f q)
  | .swap d q => .swap d (f q)
  | .inspect d g => .inspect d (f ∘ g)

def Inst.shift : Inst A → Inst A
  | .jump q => .jump q
  | .start d q => .start (d+1) q
  | .finish d q => .finish (d+1) q
  | .put d a q => .put (d+1) a q
  | .pop d q => .pop (d+1) q
  | .swap d q => .swap (d+1) q
  | .inspect d g => .inspect (d+1) g

inductive Does : Inst A → Pile → A → Pile → Prop where
  | jump (q : A) (s : Pile) : Does (.jump q) s q s
  | start (v s : Pile) (q : A) : Does (.start v.length q) (v++s) q (v++[]::s)
  | finish (v s : Pile) (q : A) : Does (.finish v.length q) (v++[]::s) q (v++s)
  | put (v : Pile) (x : Strip) (s : Pile) (a : Symbol) (q : A) : Does (.put v.length a q) (v++x::s) q (v++(a::x)::s)
  | pop (v : Pile) (x : Strip) (s : Pile) (a : Symbol) (q : A) : Does (.pop v.length q) (v++(a::x)::s) q (v++x::s)
  | swap (v : Pile) (x y : Strip) (s : Pile) (q : A) : Does (.swap v.length q) (v++x::y::s) q (v++y::x::s)
  | inspect (v : Pile) (x : Strip) (s : Pile) (f : Option Symbol → A) : Does (.inspect v.length f) (v++x::s) (f x.head?) (v++x::s)

theorem Does.map {a : Inst A} {z : A} (h : Does a s z t) (f : A → B) :
    Does (a.map f) s (f z) t := by
  cases h <;> constructor

theorem Does.shift {a : Inst A} {z : A} (h : Does a s z t) (x : Strip) :
    Does a.shift (x::s) z (x::t) := by
  cases h with
  | jump => exact .jump _ _
  | start v => exact .start (x::v) _ _
  | finish v => exact .finish (x::v) _ _
  | put v => exact .put (x::v) _ _ _ _
  | pop v => exact .pop (x::v) _ _ _ _
  | swap v => exact .swap (x::v) _ _ _ _
  | inspect v => exact .inspect (x::v) _ _ _

structure Graph where
  Q : Type
  finite : Finite Q
  entry : Q
  code : Q → Inst (Option Q)
  extra : ℕ

attribute [instance] Graph.finite

inductive Walk (g : Graph) (k m : ℕ) :
    Option g.Q → Pile → Option g.Q → Pile → ℕ → Prop where
  | done {q : Option g.Q} {s : Pile} {i : ℕ} (len : s.length ≤ k) (room : mass s ≤ m) : Walk g k m q s q s i
  | step {q : g.Q} {s : Pile} {r : Option g.Q} {t : Pile} {z : Option g.Q} {u : Pile} {i : ℕ} (len : s.length ≤ k) (room : mass s ≤ m)
      (head : Does (g.code q) s r t) (rest : Walk g k m r t z u i) :
      Walk g k m (.some q) s z u (i+1)

namespace Walk
variable {g : Graph} {a b c : Option g.Q} (h : Walk g k m a s b t i)
include h

theorem initial : s.length ≤ k ∧ mass s ≤ m := by cases h <;> exact ⟨by assumption,by assumption⟩

theorem last : t.length ≤ k ∧ mass t ≤ m := by
  induction h with
  | done v w => exact ⟨v,w⟩
  | step _ _ _ _ r => exact r

theorem grow (len : k ≤ l) (room : m ≤ n) (time : i ≤ j) :
    Walk g l n a s b t j := by
  induction h generalizing j with
  | done v w => exact .done (v.trans len) (w.trans room)
  | step v w e _ rec =>
    cases j with
    | zero => omega
    | succ j => exact .step (v.trans len) (w.trans room) e (rec (by omega))

theorem append (v : Walk g k m b t c u j) : Walk g k m a s c u (i+j) := by
  induction h with
  | done => exact v.grow le_rfl le_rfl (by omega)
  | step h l e _ rec =>
    rw [Nat.succ_add]
    exact .step h l e (rec v)

theorem rewire (g' : Graph) (next : Option g.Q → Option g'.Q)
    (ι : g.Q → g'.Q) (active : ∀ q, next (some q) = some (ι q))
    (code : ∀ q, g'.code (ι q) = (g.code q).map next) :
    Walk g' k m (next a) s (next b) t i := by
  induction h with
  | done v w => exact .done v w
  | step v w e _ rec =>
    rw [active]
    exact .step v w (by rw [code]; exact e.map next) rec

theorem protect (x : Strip) :
    Walk {g with code := fun q => (g.code q).shift} (k+1) (x.length+1+m)
      a (x::s) b (x::t) i := by
  induction h with
  | done v w => exact .done (Nat.succ_le_succ v) (Nat.add_le_add_left w _)
  | step v w e _ rec =>
    exact .step (Nat.succ_le_succ v) (Nat.add_le_add_left w _) (e.shift x) rec

end Walk
end ECDLP.BitStacks.FiniteControl
