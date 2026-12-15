import Review.formal.CorrAccessPath
import Review.formal.CorrAccessEstimate

/-!
# Explicit query bound for the finite reduction

The exponent 88 is a convenient absolute allowance, not an optimized
constant. The polynomial cost of local arithmetic is a separate matter.
-/
namespace Correlation.Reduction
open Finset
set_option autoImplicit false

variable {d L : ℕ}

private theorem basic_cost (h : 2 ≤ L) :
    budget L ≤ L^12 ∧ order L ≤ L^17 ∧ 32*order L + 1 ≤ L^23 ∧ 1+2*order L*L ≤ L^20 := by
  have h3 : 4 ≤ L^2 := by nlinarith
  have h5 : 32 ≤ L^5 := Nat.pow_le_pow_left h 5
  have h6 : 64 ≤ L^6 := Nat.pow_le_pow_left h 6
  have hg : height L ≤ L^6 := by
    rw [height,pow_succ L 5]
    nlinarith
  have hr : budget L ≤ L^12 := by
    exact (Nat.pow_le_pow_left hg 2).trans_eq (by rw [← pow_mul])
  have hp : order L ≤ L^17 := by
    unfold order
    exact (Nat.mul_le_mul (show 20 ≤ L^5 by omega) hr).trans_eq (by rw [← pow_add])
  refine ⟨hr,hp,?_,?_⟩
  · have hn := Nat.mul_le_mul h6 hp
    rw [←pow_add, show 6+17=23 by decide] at hn
    have : 0 < order L := (caps L).1
    omega
  · have hn := Nat.mul_le_mul_right L (Nat.mul_le_mul h3 hp)
    rw [←pow_add,←pow_succ,show 2+17+1=20 by decide] at hn
    have : 0 < order L * L := Nat.mul_pos (caps L).1 (by omega)
    rw [Nat.mul_assoc]
    rw [Nat.mul_assoc] at hn
    omega

theorem cost_bound (h : 2 ≤ L) (hd : d ≤ L) :
    totalCost d (order L) L (budget L) (estimateCost d (order L)) ≤ L^(88*(d+1)) := by
  let T := L^(d+1)
  have ht : L ≤ T := Nat.le_self_pow (Nat.succ_ne_zero d) L
  have hh : 2 ≤ T := h.trans ht
  have hp : 2^d ≤ T := (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : 5 ≤ T^3 := le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left hh 3)
  have h4 : 4 ≤ T^2 := Nat.pow_le_pow_left hh 2
  obtain ⟨hr,_,hm,ho⟩ := basic_cost h
  have h1 : (32*order L+1)^d ≤ T^23 := by
    apply (Nat.pow_le_pow_left hm d).trans
    unfold T
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (1+2*order L*L)^d ≤ T^20 := by
    apply (Nat.pow_le_pow_left ho d).trans
    unfold T
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : d*2+d*2+2^d ≤ T^4 := by
    rw [pow_succ T 3]
    exact (show d*2+d*2+2^d ≤ 5*T by omega).trans (Nat.mul_le_mul_right _ h5)
  have he : estimateCost d (order L) ≤ T^50 := by
    exact (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h3)).trans_eq (by rw [←pow_add,←pow_add])
  have hc : 4*budget L + 1 ≤ T^15 := by
    have hpos : 0 < budget L := (scheduled hd).pos
    refine (show 4*budget L + 1 ≤ 5*budget L by omega).trans ?_
    exact (Nat.mul_le_mul h5 (hr.trans (Nat.pow_le_pow_left ht 12))).trans_eq (by rw [←pow_add])
  have hl : 1+2*L ≤ T^3 := by
    rw [pow_succ T 2]
    exact (show 1+2*L ≤ 4*T by omega).trans (Nat.mul_le_mul_right _ h4)
  have hz : targetCost L (budget L) (estimateCost d (order L)) ≤ T^68 := by
    refine le_trans (b := (1+2*L)*((4*budget L+1)*estimateCost d (order L))) ?_ ?_
    · unfold targetCost pairCost
      exact le_of_eq (by ring)
    · exact (Nat.mul_le_mul hl (Nat.mul_le_mul hc he)).trans_eq (by rw [←pow_add,←pow_add])
  apply (Nat.mul_le_mul h2 hz).trans_eq
  rw [←pow_add]
  unfold T
  rw [←pow_mul,Nat.mul_comm (d+1)]

theorem query_bound (t : ℕ) (A : Form d) (v : Fin d → ℚ) (c : ℚ)
    (a B : Vec d) (pos : ∀ i, 0 < B i) :
    let L := (SharpQuadraticSum.request t A v c a B).length + t + 2
    Access (fun O => reduce t A v c a B O) (L^(88*(d+1))) := by
  let L := charge t A v c a B
  have h : d + (∑ i, Nat.clog 2 (B i).toNat) + t + 2 ≤ L := depth_budget t A v c a B
  have hd : d ≤ L := by omega
  have hb (i : Fin d) : 0 < (B i).toNat := by have := pos i; omega
  have hg : PerEstimate A (order L) (budget L) (estimateCost d (order L)) :=
    estimate_access (scheduled hd) A
  exact (algorithm_access hg hb hd (by omega) a v c).weaken (cost_bound (by omega : 2 ≤ L) hd)

#print axioms query_bound

end Correlation.Reduction
