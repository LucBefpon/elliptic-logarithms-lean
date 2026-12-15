import Review.formal.PrimeSupply

/-!
# Small CRT digits without a Bézout computation
For the modulus mᵢ at a given position, enumerate all possible digits
below the common scan bound and retain the unique answer below mᵢ.
The quantity multiplied by the candidate is a modular product. The
large product with the ith factor deleted occurs only in the proof.
-/
namespace ECDLP.Tate.Schedule.Integer
set_option autoImplicit false
open Finset ECDLP.SignedCRT

def candidate (m c r : Int) (k : Nat) : Int :=
  (if (k:Int)<m then 1 else 0) *
    (if (k*c)%m-r%m=0 then (k:Int) else 0)

def scanDigit (m r : Nat → Int) (n i : Nat) :=
  ∑ k ∈ range n, candidate (m i) (cofMod (m i) m n i) (r i) k

variable {m r : Nat → Int} {n i : Nat}

theorem digit_iff (good : Good m n) (hi : i ∈ range n) (k : Nat) (hk : (k:Int)<m i) :
    (k*cofMod (m i) m n i)%m i-r i % m i=0 ↔ (k:Int)=digit m r n i := by
  have cop : IsCoprime (cofactor m n i) (m i) :=
    IsCoprime.prod_left (fun j hj => good.2 (mem_erase.mp hj).2 hi (mem_erase.mp hj).1)
  have gcd : Int.gcd (m i) (cofactor m n i)=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp cop.symm
  have c : cofMod (m i) m n i ≡ cofactor m n i [ZMOD m i] := by
    rw [cof_eq]
    exact mod_eq _ _
  have d := digit_correct (r:=r) good hi
  rw [sub_eq_zero]
  change (k:Int)*cofMod (m i) m n i ≡ r i [ZMOD m i] ↔ _
  constructor
  · intro e
    have v := ((c.symm.mul_left (k:Int)).trans (e.trans d.symm)).cancel_right_div_gcd
      (good.1 _ hi)
    rw [gcd,Nat.cast_one,Int.ediv_one] at v
    obtain ⟨a,b⟩ := digit_bounds (r:=r) good hi
    unfold Int.ModEq at v
    rw [Int.emod_eq_of_lt (by omega) hk,Int.emod_eq_of_lt a b] at v
    exact v
  intro t
  rw [t]
  exact (c.mul_left _).trans d

theorem scanDigit_eq (good : Good m n) (hi : i ∈ range n) (size : m i≤n) :
    scanDigit m r n i=digit m r n i := by
  obtain ⟨lo,lt⟩ := digit_bounds (r:=r) good hi
  let l := (digit m r n i).toNat
  have h : (l:Int)=digit m r n i := Int.toNat_of_nonneg lo
  have b : l∈range n := mem_range.mpr (by omega)
  unfold scanDigit
  rw [sum_eq_single_of_mem l b]
  · rw [candidate,ite_eq_left (by omega : (l:Int)<m i),one_mul,
      ite_eq_left ((digit_iff good hi l (by omega)).mpr h),h]
  intro k _ ne
  unfold candidate
  split
  · rename_i hk
    rw [ite_eq_right (show (k*cofMod (m i) m n i)%m i-r i % m i≠0 from
      mt (digit_iff good hi k hk).mp (by omega)),mul_zero]
  rw [zero_mul]

end ECDLP.Tate.Schedule.Integer
