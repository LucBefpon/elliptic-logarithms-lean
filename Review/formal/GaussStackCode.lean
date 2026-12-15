import Review.formal.GaussStack
import Review.formal.RAMOver
import Review.formal.RAMNat

/-!
# Encoding a bounded first-order stack computation

The tag of an active payload is zero, that of a returned payload
is one. A call additionally carries one explicitly encoded suspended
record. An action and a full machine state are different encodings.
-/

namespace ECDLP.Gauss.Stack
open ECDLP.RAM ECDLP.Gauss.Growth

structure Encoders (A K R : Type) where
  active : A → Data
  stored : K → Data
  result : R → Data

variable {A K R : Type} {w : Encoders A K R} {g : Guard A K R}
variable {p : Program A K R} {x : State A K R} {h t L : ℕ}

def Encoders.focus (w : Encoders A K R) : A ⊕ R → Data
  | .inl a => .pair (.n 0) (w.active a)
  | .inr r => .pair (.n 1) (w.result r)

def Encoders.action (w : Encoders A K R) : Action A K R → Data
  | .done r => .pair (w.focus (.inr r)) (.n 0)
  | .jump a => .pair (w.focus (.inl a)) (.n 0)
  | .call a k => .pair (w.focus (.inl a)) (.pair (w.stored k) (.n 0))

def Encoders.stack (w : Encoders A K R) (ks : List K) := pack (ks.map w.stored)

def Encoders.state (w : Encoders A K R) (x : State A K R) :=
  Data.pair (w.focus x.focus) (w.stack x.stack)

structure Sizes (g : Guard A K R) (w : Encoders A K R) (L : ℕ) : Prop where
  active : ∀ a, g.active a → (w.active a).size ≤ L
  stored : ∀ k, g.stored k → (w.stored k).size ≤ L
  result : ∀ r, g.result r → (w.result r).size ≤ L

theorem Sizes.stack (d : Sizes g w L) (ks : List K) (v : ∀ k ∈ ks, g.stored k) :
    (w.stack ks).size ≤ ks.length*(L+1)+2 := by
  induction ks with
  | nil => rw [List.length_nil,Nat.zero_mul,Nat.zero_add]; exact le_rfl
  | cons k ks ih =>
    obtain ⟨h,y⟩ := List.forall_mem_cons.mp v
    have a := d.stored k h
    have b := ih y
    change (w.stored k).size+(w.stack ks).size+1 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem Sizes.focus (d : Sizes g w L) {x : A ⊕ R} (v : Sum.elim g.active g.result x) :
    (w.focus x).size ≤ 2+L+1 := by
  cases x with
  | inl a => exact Nat.add_le_add_right (Nat.add_le_add_left (d.active a v) 2) _
  | inr r => exact Nat.add_le_add_right (Nat.add_le_add_left (d.result r v) 2) _

def stackBits (h L : ℕ) := 2+L+1+(h*(L+1)+2)+1

theorem Sizes.state (d : Sizes g w L) (u : Live g h x) : (w.state x).size ≤ stackBits h L :=
  Nat.add_le_add_right (Nat.add_le_add (d.focus u.focus) ((d.stack _ u.stored).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ u.height) _))) _

theorem stack_poly {ι : Type} {s : Scale ι} {f v : ι → ℕ} (a : Poly s f) (b : Poly s v) :
    Poly s (fun i => stackBits (f i) (v i)) := by
  have one := Bound.lit s.poly 1
  have two := Bound.lit s.poly 2
  exact (((two.add b).add one).add ((a.mul (b.add one)).add two)).add one

end ECDLP.Gauss.Stack

namespace ECDLP.Gauss.Stack
open ECDLP.RAM ECDLP.Gauss.Growth
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {A K R : ι → Type}
variable {p : ∀ i, Program (A i) (K i) (R i)}
variable {g : ∀ i, Guard (A i) (K i) (R i)}
variable {w : ∀ i, Encoders (A i) (K i) (R i)}


/-- Uniform local handlers with polynomially bounded live records.
The parameters may vary with the instance. No serialized program
or callback appears in a suspended record. -/
structure Handlers (e : Env ι) (p : ∀ i, Program (A i) (K i) (R i))
    (g : ∀ i, Guard (A i) (K i) (R i)) (w : ∀ i, Encoders (A i) (K i) (R i)) : Prop where
  enter : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
    ∀ a : ∀ j, A (ρ j), (∀ j, (g (ρ j)).active (a j)) →
    Build f (fun j => (w (ρ j)).active (a j)) →
      Build f (fun j => (w (ρ j)).action ((p (ρ j)).enter (a j)))
  resume : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
    ∀ (k : ∀ j, K (ρ j)) (r : ∀ j, R (ρ j)),
    (∀ j, (g (ρ j)).stored (k j)) → (∀ j, (g (ρ j)).result (r j)) →
    Build f (fun j => (w (ρ j)).stored (k j)) → Build f (fun j => (w (ρ j)).result (r j)) →
      Build f (fun j => (w (ρ j)).active ((p (ρ j)).resume (k j) (r j)))

end ECDLP.Gauss.Stack
