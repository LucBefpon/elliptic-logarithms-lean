import Review.formal.CompactSize
import Review.formal.CompactBinomial
import Review.formal.CompactPrimes

/-!
# Sharpness of the compact encoding's quadratic bound

This is a statement about lengths of genuine requests. There is no claim
of hardness for those requests. Both points are the point at infinity.
-/
namespace CompactFamily
set_option autoImplicit false
open ECDLP.Wire ECDLP.Parameters

/-- There are arbitrarily large field sizes in bits for which the square of
the compact length and the field size in bits are within a fixed factor. -/
theorem sharp (N : ℕ) :
    ∃ r : Record, r.Valid ∧
      N ≤ bits (r.p ^ r.degree) ∧
      bits (r.p ^ r.degree) ≤ (input r).length^2 ∧
      (input r).length^2 ≤ 10000 * bits (r.p ^ r.degree) := by
  obtain ⟨p,hp,hN,h5⟩ := primes (2^N)
  let _ : Fact p.Prime := ⟨hp⟩
  have m : 2 ≤ p.log2 := (Nat.le_log2 hp.ne_zero).mpr (by omega)
  let k := p.log2.log2+1
  let e := 2^k
  have lo : p.log2 < e := Nat.lt_log2_self
  have hi : e ≤ 2*p.log2 := by
    unfold e k
    rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.log2_self_le (by omega)
  have he : 0 < e := by omega
  have v : (sparse p e).Valid := valid hp (by omega) he (binomial h5 k)
  refine ⟨sparse p e,v,?_,v.lengths.1,short (p:=p) (by omega) lo hi⟩
  have a := (Nat.le_log2 hp.ne_zero).mpr hN.le
  have b : e ≤ (p^e).log2 :=
    (Nat.le_log2 (pow_pos hp.pos e).ne').mpr (Nat.pow_le_pow_left hp.two_le e)
  change N ≤ (p^e).log2+1
  omega

/-- No fixed exponent of the form 2 - 1/d, d positive, suffices. -/
theorem no_smaller_power (C d N : ℕ) (hd : 0 < d) :
    ∃ r : Record, r.Valid ∧ N ≤ (input r).length ∧
      C * (input r).length^(2*d-1) < bits (r.p ^ r.degree)^d := by
  obtain ⟨r,hv,hb,hl,hu⟩ := sharp ((N + C * 10000^d + 1)^2)
  let L := (input r).length
  let b := bits (r.p ^ r.degree)
  have large : N + C * 10000^d < L := by
    by_contra! h
    exact (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h) (by decide : 2 ≠ 0)).not_ge
      (hb.trans hl)
  refine ⟨r,hv,show N ≤ L by omega,?_⟩
  have h : C * 10000^d < L := by omega
  have pos : 0 < b := Nat.succ_pos _
  apply Nat.lt_of_mul_lt_mul_right (a:=L)
  calc
    C * L^(2*d-1) * L = C * (L^2)^d := by
      rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega),pow_mul]
    _ ≤ C * (10000*b)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu d)
    _ = C * 10000^d * b^d := by rw [mul_pow,mul_assoc]
    _ < L * b^d := Nat.mul_lt_mul_of_pos_right h (pow_pos pos _)
    _ = b^d * L := Nat.mul_comm _ _

#print axioms sharp
#print axioms no_smaller_power
end CompactFamily
