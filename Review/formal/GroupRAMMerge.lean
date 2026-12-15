import Review.formal.GroupRAMEuclid
import Review.formal.GroupWorkAnswer

/-! Canonical merge of two answers, including unsuccessful searches. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters

variable {ι : Type} {e : Env ι} {m n x y b : ι → ℕ} {a c : ι → Answer}

theorem NatE.coprime (u : NatE e m) (v : NatE e n) :
    BoolE e (fun i => decide ((m i).Coprime (n i))) :=
  ((u.gcd v).eq (NatE.lit _ 1)).congr fun i => by simp [Nat.coprime_iff_gcd_eq_one]

theorem NatE.divides (u : NatE e m) (v : NatE e n) :
    BoolE e (fun i => decide (m i ∣ n i)) :=
  ((v.mod u).eq (NatE.lit _ 0)).congr fun i => by simp [Nat.dvd_iff_mod_eq_zero]

def joint (m n x y : ℕ) : ℕ :=
  if m=0 then x else if n=0 then y else
    (((m:ℤ)*Nat.gcdA m n*y+(n:ℤ)*Nat.gcdB m n*x) % ((m:ℤ)*n)).toNat

theorem joint_is_crt {m n : ℕ} (co : m.Coprime n) (x y : ℕ) :
    joint m n x y = (Nat.chineseRemainder co x y).val := by
  unfold joint Nat.chineseRemainder Nat.chineseRemainder'
  split_ifs <;> try rfl
  rw [Subtype.coe_mk,Nat.xgcd_val,
    co.gcd_eq_one,co.lcm_eq_mul,Nat.cast_one,Nat.cast_mul]
  dsimp only
  rw [Int.ediv_one]

theorem NatE.joint (u : NatE e m) (v : NatE e n) (s : NatE e x) (t : NatE e y) :
    NatE e (fun i => RAM.joint (m i) (n i) (x i) (y i)) := by
  have a := IntE.natCast u
  have c := IntE.natCast v
  have l := (a.mul (u.gcdA v)).mul (IntE.natCast t)
  have r := (c.mul (u.gcdB v)).mul (IntE.natCast s)
  exact NatE.ite (fun i => m i=0) (u.eq (lit _ 0)) s
    (NatE.ite (fun i => n i=0) (v.eq (lit _ 0)) t
      (((l.add r).mod (a.mul c)).toNat))

theorem merge_value (a c : Answer) :
    (⟨a.order*c.order,
      if a.log?=none then none else if c.log?=none then none else
      if a.order.Coprime c.order then some (joint a.order c.order
        (a.log?.getD 0) (c.log?.getD 0)) else none⟩ : Answer) = merge a c := by
  unfold merge
  cases a.log? <;> cases c.log? <;> try rfl
  simp only [reduceCtorEq,ite_false,Option.getD_some]
  by_cases h : a.order.Coprime c.order
  · rw [ite_eq_left h,dite_eq_left h,joint_is_crt h]
  · rw [ite_eq_right h,dite_eq_right h]

theorem AnswerE.merge (h : AnswerE e a) (g : AnswerE e c) :
    AnswerE e (fun i => GroupReduction.merge (a i) (c i)) := by
  have computed := OptionE.present (h.order.joint g.order h.log.get g.log.get)
  have both := OptionE.ite (fun i => (a i).order.Coprime (c i).order)
    (h.order.coprime g.order) computed (OptionE.absent e)
  have value := OptionE.ite (fun i => (a i).log?=none) h.log.isNone (OptionE.absent e)
    (OptionE.ite (fun i => (c i).log?=none) g.log.isNone (OptionE.absent e) both)
  exact (AnswerE.make (h.order.mul g.order) value).change fun _ => merge_value _ _

theorem answer_size {s : Scale ι} (p : Poly s b) (valid : ∀ i, Work.Short (2^b i) (a i)) :
    Poly s (fun i => (answerData (a i)).size) := by
  have l : Poly s (fun i => (Data.n (a i).order).size) :=
    polyNat p (fun i => (valid i).size)
  have r : Poly s (fun i => (Data.n (optionNat (a i).log?)).size) := by
    refine polyNat p ?_
    intro i
    cases h : (a i).log? with
    | none => exact Nat.zero_le _
    | some k => exact ((valid i).log k h).trans_le (valid i).size
  exact polyPair l r

end ECDLP.RAM

