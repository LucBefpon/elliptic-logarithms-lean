import Review.formal.GroupWorkIntegers
import Review.formal.GroupWorkBlock

/-!
Canonical natural-number registers for the ground residue operations.
The theorems compare concrete formulas on ℕ and ℤ with the values of
the ring operations, also for positive composite moduli.
-/
namespace ECDLP.GroupReduction.Work.Residue

variable {p b : ℕ}

def ring (p : ℕ) : Engine ℕ where
  zero := .atom 0 1
  one := .atom (1%p) 2
  neg x := .atom ((p-x)%p) 3
  add x y := .atom ((x+y)%p) 3
  sub x y := .atom ((x+p-y)%p) 4
  mul x y := .atom ((x*y)%p) 3

def intCast (p : ℕ) (x : ℤ) : Bill ℕ := .atom ((x%p).toNat) 3
def equal (x y : ℕ) : Bill Bool := .atom (decide (x=y)) 1

structure Represents [NeZero p] (E : Engine ℕ) (t : ℕ) : Prop where
  zero : Within E.zero (0 : ZMod p).val t
  one : Within E.one (1 : ZMod p).val t
  neg : ∀ x : ZMod p, Within (E.neg x.val) (-x).val t
  add : ∀ x y : ZMod p, Within (E.add x.val y.val) (x+y).val t
  sub : ∀ x y : ZMod p, Within (E.sub x.val y.val) (x-y).val t
  mul : ∀ x y : ZMod p, Within (E.mul x.val y.val) (x*y).val t

variable [NeZero p]

theorem ring_bound (p : ℕ) [NeZero p] : Represents (p:=p) (ring p) 4 := by
  constructor
  · exact ⟨ZMod.val_zero.symm,show 1 ≤ 4 by decide⟩
  · refine ⟨?_,by simp [ring,Bill.atom]⟩
    change 1%p = _
    rw [← ZMod.val_natCast,Nat.cast_one]
  · intro x
    refine ⟨?_,by simp [ring,Bill.atom]⟩
    change (p-x.val)%p = _
    rw [← ZMod.val_natCast,Nat.cast_sub (ZMod.val_lt x).le,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_sub]
  · exact fun x y => ⟨(ZMod.val_add x y).symm,show 3 ≤ 4 by decide⟩
  · intro x y
    refine ⟨?_,le_rfl⟩
    change (x.val+p-y.val)%p = _
    rw [← ZMod.val_natCast,Nat.cast_sub ((ZMod.val_lt y).le.trans (Nat.le_add_left ..)),
      Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  · exact fun x y => ⟨(ZMod.val_mul x y).symm,show 3 ≤ 4 by decide⟩

lemma equal_bound (x y : ZMod p) :
    Within (equal x.val y.val) (decide (x=y)) 1 := by
  refine ⟨?_,le_rfl⟩
  change decide (x.val = y.val) = _
  simp only [(ZMod.val_injective p).eq_iff]

lemma intCast_bound (x : ℤ) : Within (intCast p x) (x : ZMod p).val 3 := by
  refine ⟨?_,le_rfl⟩
  change (x%p).toNat = _
  rw [← ZMod.val_intCast,Int.toNat_natCast]

lemma inverse_bound (x : ZMod p) (small : p ≤ 2^b) :
    Fits (Euclid.modularInverse b x.val p) x⁻¹.val (48*b+60) 16 := by
  refine (Euclid.modularInverse_bound x.val (NeZero.pos p) small).result ?_
  rw [inverse,ZMod.natCast_zmod_val]

/-- The inputs and every unreduced natural-number arithmetic result
fit in registers of at most 2b+2 bits. -/
lemma widths (x y : ZMod p) (small : p ≤ 2^b) :
    x.val < p ∧ y.val < p ∧
    p-x.val ≤ 2^b ∧ x.val+p ≤ 2^(b+1) ∧ x.val+p-y.val ≤ 2^(b+1) ∧
    x.val+y.val ≤ 2^(b+1) ∧ x.val*y.val ≤ 2^(b+b) := by
  have u := ZMod.val_lt x
  have v := ZMod.val_lt y
  rw [pow_succ,pow_add]
  exact ⟨u,v,by omega,by omega,by omega,by omega,Nat.mul_le_mul (u.le.trans small) (v.le.trans small)⟩

end ECDLP.GroupReduction.Work.Residue

