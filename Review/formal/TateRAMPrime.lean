import Review.formal.RAMOver
import Review.formal.RAMNat
import Review.formal.TateExecLoop

/-!
# First-order arithmetic in variable auxiliary prime fields

The input scale is independent of the auxiliary prime. We require its
value to be bounded by a fixed subexponential function so a complete
field scan is available. Elements are represented by canonical residues.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}

structure Prime where
  q : ℕ
  prime : q.Prime

namespace Prime
variable (p : Prime)
instance : Fact p.q.Prime := ⟨p.prime⟩
abbrev K := ZMod p.q

theorem neg (x : p.K) : (-x).val = (p.q - x.val) % p.q := by
  by_cases hx : x=0
  · simp [hx]
  let : NeZero x := ⟨hx⟩
  have v := (ZMod.val_ne_zero x).mpr hx
  rw [ZMod.val_neg_of_ne_zero, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

theorem inverse (x : p.K) : x⁻¹ = if x=0 then 0 else x^(p.q-2) := by
  by_cases h : x=0
  · simp [h]
  rw [ite_eq_right h]
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel₀ h,←pow_succ',show p.q-2+1=p.q-1 by have := p.prime.two_le; omega]
  exact (ZMod.pow_card_sub_one_eq_one h).symm
end Prime

structure PrimeE (e : Env ι) (p : ι → Prime) : Prop where
  q : NatE e (fun i => (p i).q)
  time : Subexp e.s (fun i => (p i).q)

structure Elem (e : Env ι) {p : ι → Prime} (x : ∀ i, (p i).K) : Prop extends PrimeE e p where
  val : NatE e (fun i => (x i).val)

variable {p : ι → Prime} {x y : ∀ i, (p i).K} {n : ι → ℕ}

theorem PrimeE.lift (a : PrimeE e p) (w : Over e f r) :
    PrimeE f (fun j => p (r j)) := ⟨a.q.lift w,w.subexp a.time⟩

theorem PrimeE.nat (a : PrimeE e p) (h : NatE e n) : Elem e (fun i => (n i : (p i).K)) :=
  ⟨a,(h.mod a.q).congr (fun _ => (ZMod.val_natCast _ _).symm)⟩

theorem PrimeE.lit (a : PrimeE e p) (n : ℕ) : Elem e (fun i => (n : (p i).K)) :=
  a.nat (NatE.lit e n)

theorem PrimeE.zero (a : PrimeE e p) : Elem e (fun i => (0 : (p i).K)) :=
  ⟨a,(NatE.lit e 0).congr (fun _ => ZMod.val_zero.symm)⟩

theorem PrimeE.one (a : PrimeE e p) : Elem e (fun i => (1 : (p i).K)) := by
  simpa only [Nat.cast_one] using a.lit 1

namespace Elem
theorem congr (a : Elem e x) (h : ∀ i, x i=y i) : Elem e y := funext h ▸ a

theorem lift (a : Elem e x) (w : Over e f r) :
    Elem f (fun j => x (r j)) := ⟨a.toPrimeE.lift w,a.val.lift w⟩

theorem add (a : Elem e x) (b : Elem e y) :
    Elem e (fun i => x i + y i) :=
  ⟨a.toPrimeE,((a.val.add b.val).mod a.q).congr (fun _ => (ZMod.val_add _ _).symm)⟩

theorem neg (a : Elem e x) : Elem e (fun i => -x i) :=
  ⟨a.toPrimeE,((a.q.sub a.val).mod a.q).congr (fun i => ((p i).neg _).symm)⟩

theorem sub (a : Elem e x) (b : Elem e y) : Elem e (fun i => x i - y i) :=
  (a.add b.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem mul (a : Elem e x) (b : Elem e y) :
    Elem e (fun i => x i * y i) :=
  ⟨a.toPrimeE,((a.val.mul b.val).mod a.q).congr (fun _ => (ZMod.val_mul _ _).symm)⟩

theorem eq (a : Elem e x) (b : Elem e y) : BoolE e (fun i => decide (x i=y i)) :=
  (a.val.eq b.val).congr fun i => by simp only [(ZMod.val_injective _).eq_iff]

theorem ite (c : ι → Prop) [DecidablePred c] (h : BoolE e (fun i => decide (c i)))
    (a : Elem e x) (b : Elem e y) : Elem e (fun i => if c i then x i else y i) :=
  ⟨a.toPrimeE, (NatE.ite c h a.val b.val).congr (fun i => by split <;> rfl)⟩

theorem branch (d : PrimeE e p) (c : ι → Prop) [DecidablePred c]
    (h : BoolE e (fun i => decide (c i)))
    (a : Elem (e.pull (Subtype.val : {i // c i} → ι)) (fun i => x i.val))
    (b : Elem (e.pull (Subtype.val : {i // ¬c i} → ι)) (fun i => x i.val)) :
    Elem e x := ⟨d,Build.branch c h a.val b.val⟩
end Elem
end ECDLP.Tate.Uniform
