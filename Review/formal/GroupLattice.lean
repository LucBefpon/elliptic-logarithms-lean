import Review.formal.GroupConvolution
import Review.formal.GroupSignedCollision
import Review.formal.TateRankTwo

/-!
The concrete lattice maps for the two searches. Signed-subset freedom is
exactly what the high-rank Kummer recipes require. No promise on the
relative rank of the input points is used in these lemmas.
-/
namespace ECDLP.GroupReduction.RadixBox
open Finset ECDLP.Tate ECDLP.Tate.RankTwo

variable {H : Type} [AddCommGroup H] {P Q : H} {d D m : ℕ} {z : Fin m → ℤ}

def slots (z : Fin m → ℤ) (s : ℤ) := (univ.filter (fun i => z i = s)).image Fin.val

def pattern (z : Fin m → ℤ) : Signed.Pattern := (slots z 1, slots z (-1))

lemma slots_sub (z : Fin m → ℤ) (s : ℤ) : slots z s ⊆ range m := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := mem_image.mp hi
  exact mem_range.mpr k.isLt

lemma slots_mem (z : Fin m → ℤ) (s : ℤ) (i : Fin m) : i.val ∈ slots z s ↔ z i = s := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    rw [← Fin.ext e]
    exact (mem_filter.mp hk).2
  · intro e
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

lemma pattern_zero (h : ∀ i, (z i).natAbs ≤ 1) (eq : (pattern z).1 = (pattern z).2) :
    z = 0 := by
  funext i
  have t : z i = 1 ↔ z i = -1 := by
    rw [← slots_mem, ← slots_mem, show slots z 1 = slots z (-1) from eq]
  have bound := h i
  change z i = 0
  omega

lemma power_sum (D : ℕ) (z : Fin m → ℤ) (P : H) :
    value D z • P = ∑ i, z i • ((D^i.val) • P) := by
  rw [value, sum_smul]
  apply sum_congr rfl
  intro i _
  rw [mul_smul, ← Nat.cast_pow, natCast_zsmul]

lemma pattern_value (h : ∀ i, (z i).natAbs ≤ 1) (P : H) (D : ℕ) :
    value D z • P = Signed.combination D (pattern z) P := by
  rw [power_sum, Signed.combination]
  simp only [pattern, slots, sum_image Fin.val_injective.injOn, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have b := h i
  rcases (show z i = -1 ∨ z i = 0 ∨ z i = 1 by omega) with e|e|e <;> simp [e]

theorem order_represent (P Q : H) (D : ℕ) (z : Axis d → ℤ) :
    represent P Q (orderMap d D z) = value D z • P := by
  simp [represent, orderMap]

theorem log_represent (P Q : H) (D : ℕ) (z : Axes d → ℤ) :
    represent P Q (logMap d D z) =
      value D (fun i => z (.inl i)) • P + value D (fun i => z (.inr i)) • Q := by
  simp [represent, logMap]

theorem order_small (h : Signed.SingleFree (2*d) D P) (Q : H)
    (z : Axis d → ℤ) (hz : Lattice.Small z) :
    represent P Q (orderMap d D z) ≠ 0 := by
  rw [order_represent, pattern_value hz.2]
  exact h _ ⟨slots_sub _ _, slots_sub _ _, fun e => hz.1 (pattern_zero hz.2 e)⟩

theorem log_small (h : Signed.Free (2*d) D P Q)
    (z : Axes d → ℤ) (hz : Lattice.Small z) :
    represent P Q (logMap d D z) ≠ 0 := by
  have l : ∀ i : Axis d, (z (.inl i)).natAbs ≤ 1 := fun _ => hz.2 _
  have r : ∀ i : Axis d, (z (.inr i)).natAbs ≤ 1 := fun _ => hz.2 _
  rw [log_represent, pattern_value l, pattern_value r]
  refine h _ _ (slots_sub _ _) (slots_sub _ _) (slots_sub _ _) (slots_sub _ _) ?_
  by_contra! e
  have el := pattern_zero l e.1
  have er := pattern_zero r e.2
  apply hz.1
  funext i
  cases i with
  | inl k => exact congrFun el k
  | inr k => exact congrFun er k

theorem order_basis (P Q : H) (D : ℕ) (i : Axis d) :
    represent P Q (orderMap d D (Lattice.basis i)) = (D^i.val) • P := by
  rw [order_represent, power_sum]
  simp [Lattice.basis_apply, ite_smul]

theorem log_basis_left (P Q : H) (D : ℕ) (i : Axis d) :
    represent P Q (logMap d D (Lattice.basis (.inl i))) = (D^i.val) • P := by
  rw [log_represent, power_sum, power_sum]
  simp [Lattice.basis_apply, ite_smul]

theorem log_basis_right (P Q : H) (D : ℕ) (i : Axis d) :
    represent P Q (logMap d D (Lattice.basis (.inr i))) = (D^i.val) • Q := by
  rw [log_represent, power_sum, power_sum]
  simp [Lattice.basis_apply, ite_smul]

variable {j : ℤ} {r : ℕ}

theorem order_read (hd : 0 < d) (pos : 0 < D) (room : j.natAbs < D^d) (hr : r < D^d)
    (δ : ℤ) (P Q : H) :
    represent P Q (orderMap d D (eval (orderForm d D j δ) (digits d D r))) =
      j • ((r+1) • P) + δ • P := by
  rw [order_exact hd pos room, value_digits pos hr]
  simp [represent, lattice, add_smul, mul_smul]

theorem log_read (hd : 0 < d) (pos : 0 < D) (room : j.natAbs < D^d) (hr : r < D^d)
    (δ : ℤ) (P Q : H) :
    represent P Q (logMap d D (eval (logForm d D j δ) (digits d D r))) =
      j • (r • P - Q) + δ • P := by
  rw [log_exact hd pos room, value_digits pos hr]
  simp [represent, lattice, add_smul, mul_smul, smul_sub]
  abel

end ECDLP.GroupReduction.RadixBox
