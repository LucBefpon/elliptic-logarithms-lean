import Review.formal.TateCRTDigit

/-!
# Trial division by a bounded integer fold
This representation exposes every trial and all its intermediate
operands to the register analysis. Both prime and composite candidates
receive the same upper time bound.
-/
namespace ECDLP.Tate.Schedule.Integer
set_option autoImplicit false
open Finset ECDLP.SignedCRT

def divides (q j : Nat) : Int := if (q:Int)%(j+2:Nat)=0 then 1 else 0

def count (q : Nat) := ∑ j ∈ range (q-2), divides q j

theorem divides_zero (q j : Nat) : divides q j=0 ↔ ¬ j+2 ∣ q := by
  simp [divides]
  exact_mod_cast Iff.rfl

theorem count_zero {q : Nat} (h : 2≤q) : count q=0 ↔ q.Prime := by
  have a (j : Nat) (_ : j ∈ range (q-2)) : 0≤divides q j := by
    unfold divides
    split <;> decide
  rw [count,sum_eq_zero_iff_of_nonneg a,Nat.prime_def_lt',and_iff_right h]
  simp only [mem_range,divides_zero]
  constructor
  · intro z k hk lt
    simpa only [Nat.sub_add_cancel hk] using z (k-2) (by omega)
  exact fun z j hj => z (j+2) (by omega) (by omega)

def modulusAt (cut q : Nat) : Int :=
  if cut<q ∧ 2≤q then 1+(if count q=0 then (q:Int)-1 else 0) else 1

theorem modulus_eq (cut q : Nat) : modulusAt cut q=aux cut q := by
  rw [modulusAt,aux_eq]
  split
  · rename_i h
    by_cases g : q.Prime
    · rw [ite_eq_left ((count_zero h.2).mpr g),ite_eq_left (And.intro h.1 g)]; omega
    rw [ite_eq_right (mt (count_zero h.2).mp g),ite_eq_right (fun e => g e.2)]
    simp
  · rename_i h
    rw [ite_eq_right (fun e => h ⟨e.1,e.2.two_le⟩)]; simp

theorem aux_bound {cut i n : Nat} (h : i<n) : aux cut i≤n := by
  rw [aux_eq]
  split <;> omega

end ECDLP.Tate.Schedule.Integer
