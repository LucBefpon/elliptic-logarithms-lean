import Review.formal.RAMInt

/-!
# Uniform execution of exact rational operations
All rational data use the reduced numerator and positive denominator.
A fraction of zero denominator is interpreted according to the field
operation in Lean. The arithmetic syntax contains no rational primitives.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}

namespace RatE

theorem congr (a : RatE e p) (h : ∀ i, p i = q i) : RatE e q := funext h ▸ a

theorem lit (e : Env ι) (k : ℚ) : RatE e (fun _ => k) :=
  (IntE.lit e k.num).pair (NatE.lit e k.den)

theorem num (a : RatE e p) : IntE e (fun i => (p i).num) := a.fst

theorem den (a : RatE e p) : NatE e (fun i => (p i).den) := a.snd

theorem parts (a : IntE e (fun i => (p i).num)) (b : NatE e (fun i => (p i).den)) :
    RatE e p := a.pair b

theorem intCast (a : IntE e x) : RatE e (fun i => (x i:ℚ)) := by
  apply parts
  · simp only [Rat.num_intCast]
    exact a
  · simp only [Rat.den_intCast]
    exact NatE.lit e 1

theorem natCast (a : NatE e u) : RatE e (fun i => (u i:ℚ)) :=
  (intCast (IntE.natCast a)).congr fun i => by simp

theorem normalize (a : IntE e x) (b : NatE e u) (h : ∀ i, u i ≠ 0) :
    RatE e (fun i => Rat.normalize (x i) (u i) (h i)) := by
  have g := a.natAbs.gcd b
  apply parts
  · simp only [Rat.normalize_eq]
    exact a.divNat g
  · simp only [Rat.normalize_eq]
    exact b.div g

theorem add (a : RatE e p) (b : RatE e q) : RatE e (fun i => p i+q i) :=
  (normalize ((a.num.mul (IntE.natCast b.den)).add (b.num.mul (IntE.natCast a.den)))
    (a.den.mul b.den) (fun i => Nat.mul_ne_zero (p i).den_nz (q i).den_nz)).congr
      fun _ => (Rat.add_def _ _).symm

theorem mul (a : RatE e p) (b : RatE e q) : RatE e (fun i => p i*q i) :=
  (normalize (a.num.mul b.num) (a.den.mul b.den)
    (fun i => Nat.mul_ne_zero (p i).den_nz (q i).den_nz)).congr
      fun _ => (Rat.mul_def _ _).symm

theorem neg (a : RatE e p) : RatE e (fun i => -p i) :=
  ((lit e (-1)).mul a).congr fun _ => neg_one_mul _

theorem sub (a : RatE e p) (b : RatE e q) : RatE e (fun i => p i-q i) :=
  (a.add b.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem inv (a : RatE e p) : RatE e (fun i => (p i)⁻¹) := by
  apply parts
  · simp only [Rat.num_inv]
    exact a.num.sign.mul (IntE.natCast a.den)
  · simp only [Rat.den_inv]
    exact NatE.ite _ (a.num.eq (IntE.lit e 0)) (NatE.lit e 1) a.num.natAbs

theorem div (a : RatE e p) (b : RatE e q) : RatE e (fun i => p i/q i) :=
  (a.mul b.inv).congr fun _ => (div_eq_mul_inv _ _).symm

theorem divInt (a : IntE e x) (b : IntE e y) : RatE e (fun i => Rat.divInt (x i) (y i)) :=
  ((intCast a).div (intCast b)).congr fun _ => (Rat.divInt_eq_div _ _).symm

theorem le (a : RatE e p) (b : RatE e q) : BoolE e (fun i => decide (p i≤q i)) :=
  BoolE.congr ((a.num.mul (IntE.natCast b.den)).le (b.num.mul (IntE.natCast a.den)))
    fun i => by simp only [Rat.le_iff]

theorem lt (a : RatE e p) (b : RatE e q) : BoolE e (fun i => decide (p i<q i)) :=
  BoolE.congr ((a.num.mul (IntE.natCast b.den)).lt (b.num.mul (IntE.natCast a.den)))
    fun i => by simp only [Rat.lt_iff]

theorem eq (a : RatE e p) (b : RatE e q) : BoolE e (fun i => decide (p i=q i)) :=
  BoolE.congr ((a.le b).and (b.le a)) fun i => by
    rcases lt_trichotomy (p i) (q i) with l|l|l
    · simp [l.ne,l.le,not_le.mpr l]
    · simp [l]
    · simp [l.ne',l.le,not_le.mpr l]

theorem floor (a : RatE e p) : IntE e (fun i => ⌊p i⌋) :=
  (a.num.divNat a.den).congr fun _ => Rat.floor_def'.symm

theorem floorNat (a : RatE e p) : NatE e (fun i => ⌊p i⌋₊) :=
  a.floor.toNat.congr fun _ => Int.floor_toNat _

theorem ceil (a : RatE e p) : IntE e (fun i => ⌈p i⌉) :=
  a.neg.floor.neg.congr fun _ => by rw [Int.floor_neg,neg_neg]

theorem ite (r : ι → Prop) [DecidablePred r] (h : BoolE e (fun i => decide (r i)))
    (yes : RatE e p) (no : RatE e q) : RatE e (fun i => if r i then p i else q i) :=
  (Build.ite r h yes no).congr fun i => by by_cases z : r i <;> simp [z]

theorem max (a : RatE e p) (b : RatE e q) : RatE e (fun i => Max.max (p i) (q i)) :=
  (ite _ (a.le b) b a).congr fun i => by simp only [max_def]

theorem min (a : RatE e p) (b : RatE e q) : RatE e (fun i => Min.min (p i) (q i)) :=
  (ite _ (a.le b) a b).congr fun i => by simp only [min_def]

theorem abs (a : RatE e p) : RatE e (fun i => |p i|) :=
  (a.max a.neg).congr fun _ => rfl

end RatE

end ECDLP.RAM

