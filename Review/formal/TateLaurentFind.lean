import Review.formal.TateLaurentRead

/-!
# Greatest successful index by bounded scans
Rewriting the downward first-success search as a nested pair of sums
lets the register model charge unsuccessful tests and the empty case.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
open Finset Integer
set_option autoImplicit false
variable {N P d k l : Nat} (b : Nat → Bool)

def bit (b : Bool) : Int := if b then 1 else 0

theorem later (i : Nat) (hi : i<l) (hb : b i) : i≤Aux.find b l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [Aux.find]
    split
    · omega
    rename_i no
    exact ih (by by_cases h : i=l; · subst i; contradiction
                 omega)

def beyond (l i : Nat) := ∑ j ∈ range l, (if (i:Int)<j then (1:Int) else 0) * bit (b j)

theorem beyond_zero (l i : Nat) :
    beyond b l i = 0 ↔ ∀ j<l, b j → j ≤ i := by
  rw [beyond, sum_eq_zero_iff_of_nonneg]
  · simp [mem_range,bit]
  intro j _
  unfold bit
  split_ifs <;> simp

def win (l i : Nat) := if beyond b l i=0 then (i:Int)*bit (b i) else 0

theorem last (l : Nat) : ∑ i ∈ range l, win b l i = (Aux.find b l:Int) := by
  by_cases h : ∃ i<l, b i
  · have e := Aux.find_correct _ h
    rw [sum_eq_single_of_mem (Aux.find b l) (mem_range.mpr e.1)]
    · rw [win,ite_eq_left ((beyond_zero _ _ _).mpr (fun j hj => later _ j hj)),bit,ite_eq_left e.2,mul_one]
    intro i hi ne
    rw [win]
    split
    · rename_i z
      have no : ¬b i := fun hb => ne (Nat.le_antisymm (later b i (mem_range.mp hi) hb)
        ((beyond_zero _ _ _).mp z _ e.1 e.2))
      simp [bit,no]
    rfl
  push Not at h
  have e : Aux.find b l=0 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Aux.find,ite_eq_right (h _ (Nat.lt_succ_self _))]
      exact ih fun j hj => h j (by omega)
  rw [e,Int.natCast_zero]
  exact sum_eq_zero (fun i hi => by simp [win,bit,h _ (mem_range.mp hi)])

def seek (len : l≤N) (test : ∀ i, i<l → Register N P d k (bit (b i))) :
    Register N P (max 1 d+4) (2*k+9) (Aux.find b l) := by
  let t : ∀ i, i<l → Register N P (max 1 d+2) (k+5) (beyond b l i) := by
    intro i hi
    unfold beyond
    rw [show k+5=3+k+1+1 by omega]
    exact Register.sum len fun j hj =>
      ((Register.nat i (hi.le.trans len)).less (Register.nat j (hj.le.trans len))).mul (test j hj)
  refine Register.cast (last _ _) ?_
  rw [show 2*k+9=(k+5)+(1+k+1)+1+1 by omega]
  refine Register.sum len (fun i hi => ?_)
  exact ((t i hi).mark ((Register.nat i (hi.le.trans len)).mul (test i hi))).up
    (by omega) le_rfl

end ECDLP.Tate.Schedule.LaurentReader
