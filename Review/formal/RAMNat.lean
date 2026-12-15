import Review.formal.RAMBuild

/-!
# Uniform arithmetic on binary natural numbers
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}

theorem bits_upper {a b : ℕ} (h : a ≤ 2^b) : bits a ≤ b+1 := by
  by_cases z : a = 0
  · rw [z]
    exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr
    (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem bits_monotone {x y : ℕ} (h : x ≤ y) : bits x ≤ bits y := by
  apply Nat.succ_le_succ
  by_cases z : x = 0
  · rw [z]
    exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (h.trans_lt Nat.lt_log2_self))

theorem Op.bound (o : Op) (x y : ℕ) :
    o.run x y ≤ (x+1)*(y+1) := by
  have h : x+y+1 ≤ (x+1)*(y+1) := by rw [Nat.add_mul,Nat.mul_add]; omega
  have leone : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have gcdle : x.gcd y ≤ x+y := by
    by_cases z : x=0
    · simp [z]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero z) (Nat.gcd_dvd_left x y)).trans (Nat.le_add_right _ _)
  cases o with
  | mul => exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  | _ =>
    simp only [Op.run]
    apply le_trans _ h
    first
    | exact (leone _).trans (Nat.succ_pos _)
    |
      have := Nat.div_le_self x y
      have := Nat.mod_le x y
      have := Nat.sqrt_le_self x
      have := Nat.log2_le_self x
      omega

theorem Op.word (o : Op) (x y : ℕ) :
    bits (o.run x y) ≤ bits x+bits y+1 := by
  apply bits_upper
  rw [pow_add]
  exact (o.bound x y).trans (Nat.mul_le_mul (Parameters.floor x) (Parameters.floor y))

theorem poly_bits {s : Scale ι} (h : Poly s u) : Poly s (fun i => bits (u i)) :=
  h.log.add (Bound.lit _ 1)

theorem subexp_bits {s : Scale ι} (h : Subexp s u) : Poly s (fun i => bits (u i)) := by
  obtain ⟨k,q⟩ := h.explicit
  have w := s.clockPoly
  exact (((Bound.lit s.poly k).mul w).add (Bound.lit _ 1)).down (fun i => bits_upper (q i))

namespace NatE

theorem lit (e : Env ι) (k : ℕ) : NatE e (fun _ => k) :=
  Build.atom (.lit k) (fun _ => rfl) (Bound.lit _ _)

theorem width (h : NatE e u) : Poly e.s (fun i => bits (u i)) :=
  h.size.down (fun _ => Nat.le_succ _)

theorem congr (h : NatE e u) (q : ∀ i, u i = v i) : NatE e v := funext q ▸ h

theorem op (h : NatE e u) (g : NatE e v) (o : Op) :
    NatE e (fun i => o.run (u i) (v i)) :=
  (h.pair g).comp (Build.atom (.op o) (fun _ => rfl)
    (((h.width.add g.width).add (Bound.lit _ 1)).add (Bound.lit _ 1) |>.down
      fun i => Nat.succ_le_succ (o.word (u i) (v i))))

theorem add (h : NatE e u) (g : NatE e v) : NatE e (fun i => u i+v i) :=
  h.op g .add

theorem sub (h : NatE e u) (g : NatE e v) : NatE e (fun i => u i-v i) :=
  h.op g .sub

theorem mul (h : NatE e u) (g : NatE e v) : NatE e (fun i => u i*v i) :=
  h.op g .mul

theorem div (h : NatE e u) (g : NatE e v) : NatE e (fun i => u i/v i) :=
  h.op g .div

theorem mod (h : NatE e u) (g : NatE e v) : NatE e (fun i => u i%v i) :=
  h.op g .mod

theorem gcd (h : NatE e u) (g : NatE e v) : NatE e (fun i => (u i).gcd (v i)) :=
  h.op g .gcd

theorem lt (h : NatE e u) (g : NatE e v) : BoolE e (fun i => decide (u i < v i)) :=
  h.op g .lt

theorem le (h : NatE e u) (g : NatE e v) : BoolE e (fun i => decide (u i ≤ v i)) :=
  h.op g .le

theorem eq (h : NatE e u) (g : NatE e v) : BoolE e (fun i => decide (u i = v i)) :=
  h.op g .eq


theorem sqrt (h : NatE e u) : NatE e (fun i => (u i).sqrt) :=
  h.op (lit e 0) .sqrt

theorem log2 (h : NatE e u) : NatE e (fun i => (u i).log2) :=
  h.op (lit e 0) .log2

theorem bitLength (h : NatE e u) : NatE e (fun i => bits (u i)) := h.log2.add (lit e 1)

theorem max (h : NatE e u) (g : NatE e v) : NatE e (fun i => Max.max (u i) (v i)) :=
  (h.add (g.sub h)).congr fun _ => by omega

theorem min (h : NatE e u) (g : NatE e v) : NatE e (fun i => Min.min (u i) (v i)) :=
  (h.sub (h.sub g)).congr fun _ => by omega

theorem ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (yes : NatE e u) (no : NatE e v) : NatE e (fun i => if p i then u i else v i) :=
  (Build.ite p h yes no).congr fun i => by by_cases t : p i <;> simp [t]

end NatE

end ECDLP.RAM

