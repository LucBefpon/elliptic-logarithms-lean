import Review.formal.SignedCRT

/-!
The discarded fractional parts in signed CRT are analyzed using integer
inequalities. None of the proof-side cross multiplications are needed
in the algorithm. The final modulus p need not be prime or coprime to the
auxiliary ones.
-/
namespace ECDLP.SignedCRT
open Finset

variable {m r : ℕ → ℤ} {n : ℕ} {z : ℤ}

theorem positive (good : Good m n) : 0 < modulus m n :=
  prod_pos good.1

theorem fixed_approx (good : Good m n) (r : ℕ → ℤ) :
    let T := addLoop (fixedPoint m r n) n 0
    T * modulus m n ≤ scale n * lifted m r n ∧
    scale n * lifted m r n ≤ (T + n) * modulus m n := by
  have localBound (i : ℕ) (hi : i ∈ range n) :
      fixedPoint m r n i * modulus m n ≤ scale n * (digit m r n i * cofactor m n i) ∧
      scale n * (digit m r n i * cofactor m n i) ≤
        (fixedPoint m r n i + 1) * modulus m n := by
    have ci : 0 < cofactor m n i := prod_pos (fun j hj => good.1 j (mem_erase.mp hj).2)
    have mi := good.1 _ hi
    have lo := mul_le_mul_of_nonneg_right (Int.ediv_mul_le (scale n * digit m r n i) mi.ne') ci.le
    have up := mul_le_mul_of_nonneg_right
      (Int.lt_ediv_add_one_mul_self (scale n * digit m r n i) mi).le ci.le
    rw [← mul_cofactor hi]
    unfold fixedPoint
    constructor <;> linarith
  dsimp only
  rw [addLoop_eq, zero_add, lifted, sum_mul, mul_sum, add_mul]
  constructor
  · exact sum_le_sum (fun i hi => (localBound _ hi).1)
  · refine (sum_le_sum (fun i hi => (localBound _ hi).2)).trans ?_
    simp [add_mul,sum_add_distrib,sum_mul]

theorem rounding {M J T N Z k : ℤ} (pm : 0 < M) (pj : 0 < J)
    (room : 8*N ≤ J) (small : 8*|Z| ≤ M)
    (lo : T*M ≤ J*(Z+k*M)) (hi : J*(Z+k*M) ≤ (T+N)*M) :
    (2*T+J)/(2*J) = k := by
  have down := mul_le_mul_of_nonneg_left (show -M ≤ 8*Z by
    have := neg_le_abs Z
    linarith) pj.le
  have up := mul_le_mul_of_nonneg_left (show 8*Z ≤ M by
    have := le_abs_self Z
    linarith) pj.le
  have margin := mul_le_mul_of_nonneg_right room pm.le
  have pos := mul_pos pj pm
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  constructor
  · apply le_of_mul_le_mul_right _ pm
    linarith
  · apply lt_of_mul_lt_mul_right _ pm.le
    linarith

theorem correction_eq (good : Good m n) (small : 8*|z| ≤ modulus m n)
    {k : ℤ} (eq : lifted m r n = z+k*modulus m n) : correction m r n = k := by
  have a := fixed_approx good r
  dsimp only at a
  rw [eq] at a
  exact rounding (positive good) (scale_pos n)
    (N:=(n:ℤ)) (by unfold scale; omega) small a.1 a.2

private theorem sum_congr_mod {p : ℤ} {f g : ℕ → ℤ} (step : ∀ i, f i ≡ g i [ZMOD p])
    (n : ℕ) : (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [ZMOD p] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ n ih => rw [sum_range_succ, sum_range_succ]; exact ih.add (step _)

theorem recover (p : ℤ) (good : Good m n) (small : 8*|z| ≤ modulus m n)
    (read : ∀ i<n, r i ≡ z [ZMOD m i]) : residue p m r n = z % p := by
  obtain ⟨k, h⟩ := global_congruence good read
  have partialSum :
      (∑ i ∈ range n, digit m r n i * cofMod p m n i % p) ≡ lifted m r n [ZMOD p] := by
    apply sum_congr_mod
    intro i
    rw [cof_eq]
    exact (mod_eq _ _).trans ((Int.ModEq.refl _).mul (mod_eq _ _))
  unfold residue
  rw [addLoop_eq, zero_add, correction_eq good small h, residue_product]
  have mod : (∏ i ∈ range n, m i) % p ≡ modulus m n [ZMOD p] := mod_eq _ _
  have ans := partialSum.sub ((Int.ModEq.refl k).mul mod)
  rw [h,add_sub_cancel_right] at ans
  exact ans

/-- Ranges of both sums retained in memory, before final correction.
The more expensive modular cofactor computations take place inside these loops. -/
theorem live_sums (good : Good m n) (r : ℕ → ℤ) {p : ℕ} (hp : 0<p)
    {t : ℕ} (ht : t ≤ n) :
    let T := addLoop (fixedPoint m r n) t 0
    let A := addLoop (fun i => digit m r n i * cofMod p m n i % p) t 0
    0 ≤ T ∧ T ≤ (t:ℤ)*scale n ∧ 0 ≤ A ∧ A ≤ (t:ℤ)*p := by
  have h1 := sum_bounds (fixedPoint m r n) (N:=n) (B:=32*(n+1))
    (fun i hi => by simpa [scale] using fixed_bounds (r:=r) good (mem_range.mpr hi)) t ht
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp
  have h2 := sum_bounds (fun i => digit m r n i * cofMod p m n i % p) (N:=n) (B:=p)
      (fun _ _ => ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩) t ht
  exact ⟨h1.1, by simpa [scale] using h1.2, h2⟩

end ECDLP.SignedCRT
