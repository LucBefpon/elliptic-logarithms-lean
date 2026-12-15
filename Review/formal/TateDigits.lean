import Review.formal.TateLift

/-!
# A small signed subset has a nonzero binary value
No uniqueness of general balanced binary expansions is needed. The
highest nonzero digit is larger than the sum of all preceding weights.
-/
namespace ECDLP.Tate.Path
set_option autoImplicit false
open Finset
variable {I : Type} [Fintype I] (rank : I → Nat) (v : I → Int)

def bits (m : Nat) := ∑ i, if rank i<m then (2:Int)^rank i*v i else 0

theorem bits_succ (m : Nat) : bits rank v (m+1) =
    bits rank v m + ∑ i, if rank i=m then (2:Int)^m*v i else 0 := by
  unfold bits
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : rank i=m
  · simp [h]
  simp [show rank i<m+1 ↔ rank i<m by omega,h]

theorem bits_bound (inj : Function.Injective rank) (hv : ∀ i, (v i).natAbs≤1) (m : Nat) :
    (bits rank v m).natAbs < 2^m ∧
    (bits rank v m=0 → ∀ i, rank i<m → v i=0) := by
  induction m with
  | zero => simp [bits]
  | succ m ih =>
    rw [bits_succ,pow_succ]
    by_cases e : ∃ j, rank j=m
    · obtain ⟨j,hj⟩ := e
      rw [sum_eq_single j,ite_eq_left hj]
      · have d := hv j
        have t : (2:Int)^m=((2:Nat)^m:Int) := by simp
        rw [t]
        rcases (show v j=0 ∨ v j=1 ∨ v j= -1 by omega) with z|z|z
        · rw [z,mul_zero,add_zero]
          refine ⟨by omega,?_⟩
          intro b i h
          by_cases r : rank i=m
          · rw [inj (r.trans hj.symm),z]
          exact ih.2 b i (by omega)
        · rw [z,mul_one]; omega
        · rw [z,mul_neg_one]; omega
      · intro i _ n
        rw [ite_eq_right (fun h => n (inj (h.trans hj.symm)))]
      · simp
    · push Not at e
      simp only [ite_eq_right (e _),sum_const_zero,add_zero]
      exact ⟨by omega,fun h i hi => ih.2 h i (by have := e i; omega)⟩

theorem bits_small (inj : Function.Injective rank) {m : Nat} (lt : ∀ i, rank i<m)
    (h : Lattice.Small v) :
    (∑ i, (2:Int)^rank i*v i).natAbs<2^m ∧ ∑ i, (2:Int)^rank i*v i ≠ 0 := by
  have b := bits_bound rank v inj h.2 m
  simp only [bits,ite_eq_left (lt _)] at b
  exact ⟨b.1,fun x => h.1 (funext (fun i => b.2 x i (lt i)))⟩
end ECDLP.Tate.Path
