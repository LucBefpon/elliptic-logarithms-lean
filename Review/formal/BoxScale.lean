import Review.formal.RAMNat

/-!
# Dimension-dependent costs
Time is L^(C*(d+1)) and space L^D. Neither bound uses a presumed
relationship between the requested precision and the dimension.
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
variable {ι : Type} {L d : ι → ℕ}

def scale (h : ∀ i, 2 ≤ L i) (l : ∀ i, d i+1 ≤ L i) : Scale ι where
  bits _ := 1
  positive _ := Nat.one_pos
  extent := L
  axes i := d i+1
  clock i := (d i+1)*bits (L i)
  room := h
  enough i := show 1 ≤ d i+1 from Nat.succ_pos _
  fits := l
  paced i := by
    have g : 2 ≤ bits (L i) := bits_monotone (h i)
    exact g.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  counter i := by
    rw [pow_two]
    apply Nat.mul_le_mul (l i)
    exact small_bits (lt_of_lt_of_le (by decide : 0 < 2) (h i))
  sweep i := by
    apply (Nat.pow_le_pow_left ((Nat.le_succ _).trans (Parameters.floor (L i))) _).trans
    rw [←pow_mul,Nat.mul_comm (bits (L i))]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide))

theorem to_polynomial (h : ∀ i, 2 ≤ L i) (l : ∀ i, d i+1 ≤ L i) {t : ι → ℕ}
    (u : Subexp (scale h l) t) : ∃ C : ℕ, ∀ i, t i ≤ (L i)^(C*(d i+1)) := by
  obtain ⟨c,r⟩ := u.explicit
  refine ⟨2*c,fun i => (r i).trans ?_⟩
  have z := h i
  have p : 2^bits (L i) ≤ (L i)^2 := by
    rw [bits,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) z
  change 2^(c*((d i+1)*bits (L i))) ≤ _
  rw [←Nat.mul_assoc,Nat.mul_comm _ (bits (L i)),pow_mul,Nat.mul_assoc,pow_mul (L i)]
  exact Nat.pow_le_pow_left p _

end ECDLP.BoxSum
