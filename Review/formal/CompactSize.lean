import Review.formal.CompactRecord

/-!
# Length of the sparse requests

The compact grammar has two variable-length integers in its header and
ten vectors, each with e entries. Besides the two header integers the
only nonzero entries are one coefficient equal to 2 and another equal to 1.
-/
namespace CompactFamily
set_option autoImplicit false
open ECDLP.Wire ECDLP.BitStacks ECDLP.Parameters

private theorem num_size {a : ℕ} (ha : 0 < a) :
    (natural a).length = 2*bits a + 2 := by
  have eq : (num a).length = bits a :=
    (num_len a).antisymm ((Nat.log2_lt ha.ne').mpr (num_high a))
  rw [←number_eq,binaryWord,List.length_map,wire,List.length_cons,mark_len,eq]

private theorem pair_size (s t : List Bool) :
    (pair s t).length = s.length+t.length+1 := by
  rw [pair,List.length_cons,List.length_append]

private theorem zero_size : (natural 0).length = 2 := by
  rw [natural,magnitude,ite_eq_left rfl]
  rfl

private theorem zero_vec (e : ℕ) :
    (vector (List.replicate e 0)).length = 3*e+2 := by
  induction e with
  | zero => exact zero_size
  | succ e ih =>
    rw [List.replicate_succ,vector,pair_size,ih,zero_size]
    omega

theorem exact_length {p e : ℕ} (hp : 0 < p) (he : 0 < e) :
    (input (sparse p e)).length = 30*e + 2*bits p + 2*bits e + 47 := by
  have n1 : (natural 1).length = 4 := num_size (by decide)
  have n2 : (natural 2).length = 6 := num_size (by decide)
  simp only [input,sparse,coordinates,vector,pair_size,zero_vec,zero_size,
    num_size hp,num_size he,n1,n2]
  omega

/-- Only the numerical size of the input is relevant here. -/
theorem short {p e : ℕ} (hp : 5 ≤ p) (lo : p.log2 < e) (hi : e ≤ 2*p.log2) :
    (input (sparse p e)).length ^ 2 ≤ 10000 * bits (p^e) := by
  have pos : 0 < p := by omega
  have two : 2 ≤ p.log2 := (Nat.le_log2 pos.ne').mpr (by omega)
  have he : 0 < e := by omega
  have a : (input (sparse p e)).length ≤ 100*p.log2 := by
    rw [exact_length pos he]
    have h := small_bits he
    unfold bits at h ⊢
    omega
  have b : e*p.log2 ≤ (p^e).log2 := by
    apply (Nat.le_log2 (pow_pos pos e).ne').mpr
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le pos.ne') _
  have c : p.log2^2 ≤ bits (p^e) := by
    rw [pow_two]
    exact ((Nat.mul_le_mul_right _ lo.le).trans b).trans (Nat.le_succ _)
  refine (Nat.pow_le_pow_left a 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ c

#print axioms short
end CompactFamily
