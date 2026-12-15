import Review.formal.GroupWorkBill
import Review.formal.GroupBlockRing

/-!
Materialized arithmetic on a quotient by an arbitrary monic polynomial.
The bound distinguishes vector operations from multiplication, to avoid
charging a quadratic operation for every elimination update.
-/
namespace ECDLP.GroupReduction.Work
open Trace

structure Engine (R : Type*) where
  zero : Bill R
  one : Bill R
  neg : R → Bill R
  add : R → R → Bill R
  sub : R → R → Bill R
  mul : R → R → Bill R

structure Prices {R : Type*} [CommRing R] (E : Engine R) (a m : ℕ) : Prop where
  pos : 0<a
  le : a ≤ m
  zero : Within E.zero 0 a
  one : Within E.one 1 a
  neg : ∀ x, Within (E.neg x) (-x) a
  add : ∀ x y, Within (E.add x y) (x+y) a
  sub : ∀ x y, Within (E.sub x y) (x-y) a
  mul : ∀ x y, Within (E.mul x y) (x*y) m

namespace Engine
variable {R : Type*} [CommRing R] {n a m : ℕ} {c : Vector R (n+1)} {E : Engine R}

def ground (R : Type*) [CommRing R] : Engine R where
  zero := .atom 0 1
  one := .atom 1 1
  neg x := .atom (-x) 1
  add x y := .atom (x+y) 1
  sub x y := .atom (x-y) 1
  mul x y := .atom (x*y) 1

lemma ground_prices (R : Type*) [CommRing R] : Prices (ground R) 1 1 :=
  ⟨Nat.zero_lt_one,le_rfl,Within.atom ..,Within.atom ..,fun _ => Within.atom ..,
    fun _ _ => Within.atom ..,fun _ _ => Within.atom ..,fun _ _ => Within.atom ..⟩

def form (f : Fin (n+1) → Bill R) : Bill (Block c) :=
  (Bill.tabulate _ f).map Block.mk

omit [CommRing R] in
lemma form_bound {f : Fin (n+1) → Bill R} {x : Block c} {t : ℕ}
    (budget : ∀ i, Within (f i) (x.get i) t) :
    Within (form f) x ((n+1)*(t+4)) := by
  refine ((tabulate_bound budget).map Block.mk).result ?_
  exact Block.ext (fun i => Block.get_make x.get i)

def previous (E : Engine R) (z : Block c) (i : Fin (n+1)) : Bill R :=
  Fin.cases E.zero (fun j => Bill.atom (z.get j.castSucc) 1) i

lemma previous_bound (h : Prices E a m) (z : Block c) (i : Fin (n+1)) :
    Within (E.previous z i) (Fin.cases 0 (fun j => z.get j.castSucc) i) a := by
  cases i using Fin.cases with
  | zero => exact h.zero
  | succ j => exact (Within.atom ..).weaken h.pos

def hornerStep (E : Engine R) (d : R) (y z : Block c) : Bill (Block c) :=
  form fun i =>
    ((E.previous z i).next fun u =>
      (E.mul (z.get (Fin.last n)) c[i.val]).next fun v =>
      (E.add u v).next fun r =>
      (E.mul d (y.get i)).next fun w =>
      E.add w r).pay 4

lemma hornerStep_bound (h : Prices E a m) (d : R) (y z : Block c) :
    Within (E.hornerStep d y z) (d • y + Block.shift z) (16*(n+1)*m) := by
  refine Within.weaken (form_bound (t:=4+(a+(m+(a+(m+a))))) ?_) ?_
  · intro i
    rw [Block.get_add, Block.get_smul, smul_eq_mul,Block.shift,Block.get_make]
    exact (Within.next (previous_bound h z i) (Within.next (h.mul ..)
      (Within.next (h.add ..) (Within.next (f:=fun w => E.add w _) (h.mul d _) (h.add ..))))).pay 4
  · rw [Nat.mul_comm 16,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := h.le; have := h.pos; omega)

def horner (E : Engine R) (x y : Block c) : List (Fin (n+1)) → Bill (Block c)
  | [] => form fun _ => E.zero
  | i::is => ((horner E x y is).next (E.hornerStep (x.get i) y)).pay 6

lemma horner_bound (h : Prices E a m) (x y : Block c) (is : List (Fin (n+1))) :
    Within (E.horner x y is) (is.foldr (fun i z => x.get i • y + Block.shift z) 0)
      (is.length*(16*(n+1)*m+6)+(n+1)*(a+4)) := by
  induction is with
  | nil =>
    simp only [horner,List.foldr_nil,List.length_nil,zero_mul,zero_add]
    exact form_bound (fun i => h.zero.result (Block.get_zero i).symm)
  | cons i is ih =>
    rw [horner,List.foldr_cons,List.length_cons,Nat.succ_mul is.length]
    exact ((Within.next ih (hornerStep_bound h ..)).pay 6).weaken (by omega)

def block (E : Engine R) (c : Vector R (n+1)) : Engine (Block c) where
  zero := form fun _ => E.zero
  one := form fun i => if 0=i then E.one else E.zero
  neg x := form fun i => E.neg (x.get i)
  add x y := form fun i => E.add (x.get i) (y.get i)
  sub x y := form fun i => E.sub (x.get i) (y.get i)
  mul x y := (E.horner x y (List.finRange (n+1))).pay (8*(n+1))

lemma block_prices (h : Prices E a m) (c : Vector R (n+1)) :
    Prices (E.block c) (16*(n+1)*a) (64*(n+1)^2*m) := by
  have pos := h.pos
  have le := h.le
  have pm : 0<m := pos.trans_le le
  have short : (n+1)*(a+4) ≤ 16*(n+1)*a := by
    rw [Nat.mul_comm 16, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have baseline : n+1 ≤ (n+1)*m := Nat.le_mul_of_pos_right _ pm
  have raise : (n+1)*m ≤ (n+1)^2*m :=
    Nat.mul_le_mul_right m (Nat.le_self_pow (by decide) _)
  have both := Nat.mul_le_mul_left (n+1) le
  refine ⟨by positivity, by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (form_bound (fun i => h.zero.result (Block.get_zero i).symm)).weaken short
  · refine Within.weaken (form_bound ?_) short
    intro i
    rw [Block.get_one]
    split
    · exact h.one
    · exact h.zero
  · intro x
    exact (form_bound (fun i => (h.neg (x.get i)).result (Block.get_neg _ i).symm)).weaken short
  · intro x y
    exact (form_bound (fun i => (h.add (x.get i) (y.get i)).result (Block.get_add _ _ i).symm)).weaken short
  · intro x y
    exact (form_bound (fun i => (h.sub (x.get i) (y.get i)).result (Block.get_sub _ _ i).symm)).weaken short
  · intro x y
    have bound := horner_bound h x y (List.finRange (n+1))
    rw [List.length_finRange] at bound
    exact (bound.pay (8*(n+1))).weaken (by nlinarith)

end Engine
end ECDLP.GroupReduction.Work
