import Review.formal.GroupRAMInjective

/-!
# Size of the exact binary input

The compact encoding suppresses leading zeroes on all coefficients.
Its length is at most linear in the bit length of q and its square
dominates that bit length. With the optional cardinality header the
length is uniformly within a constant factor in both directions.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open BitStacks Parameters WeierstrassCurve

theorem binary_lower (x : Data) : x.size ≤ (binaryWord x).length := by
  unfold binaryWord
  rw [List.length_map]
  induction x with
  | n m =>
    rw [wire,Data.size_n,List.length_cons,mark_len]
    have := bits_upper (num_high m).le
    omega
  | pair x y a b =>
    rw [wire,Data.size_pair,List.length_cons,List.length_append]
    omega

namespace Extension
variable (F : Extension)

theorem card_pos : 0 < F.q := pow_pos F.prime.pos _

theorem deg_log : F.degree ≤ F.q.log2 :=
  (Nat.le_log2 F.card_pos.ne').mpr (Nat.pow_le_pow_left F.prime.two_le _)

theorem words_log : F.degree*F.p.log2 ≤ F.q.log2 := by
  apply (Nat.le_log2 F.card_pos.ne').mpr
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_log2 F.prime.ne_zero).mp le_rfl) _

theorem word_bits : bits F.p ≤ bits F.q :=
  Nat.succ_le_succ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos F.n)).trans F.words_log)

theorem card_bits : bits F.q ≤ F.degree*bits F.p := by
  apply (Nat.log2_lt F.card_pos.ne').mpr
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left (Parameters.floor _) (Nat.succ_ne_zero _)

theorem vector_size (f : Fin F.degree → ZMod F.p) :
    (table fun j => .n (f j).val).size ≤ 4*bits F.q := by
  have a : ∀ j, (Data.n (f j).val).size ≤ bits F.p+1 :=
    fun j => Nat.succ_le_succ (bits_monotone (ZMod.val_lt (f j)).le)
  refine (table_size a).trans ?_
  unfold bits
  have d := F.deg_log
  have g := F.words_log
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem relation_bounds : F.degree ≤ F.relation.size ∧ F.relation.size ≤ 4*bits F.q := by
  refine ⟨?_,F.vector_size fun j => F.c[j.val]⟩
  have h := pack_length (List.ofFn fun i : Fin F.degree => Data.n F.c[i.val].val)
  rw [List.length_ofFn] at h
  exact h

theorem description_bounds :
    F.degree ≤ F.description.size ∧ bits F.p ≤ F.description.size ∧
      F.description.size ≤ 6*bits F.q+4 := by
  have u := F.word_bits
  have v := (small_bits (b:=F.degree) (Nat.succ_pos _)).trans (F.deg_log.trans (Nat.le_succ _))
  have y := F.relation_bounds
  simp only [description,Data.size_pair,Data.size_n,bits] at *
  omega

theorem value_bound (x : F.K) : (value x).size ≤ 4*bits F.q := F.vector_size (x.get)

theorem curve_bound (W : Affine F.K) : (curve W).size ≤ 20*bits F.q+4 := by
  have h₁ := F.value_bound W.a₁
  have h₂ := F.value_bound W.a₂
  have h₃ := F.value_bound W.a₃
  have h₄ := F.value_bound W.a₄
  have h₆ := F.value_bound W.a₆
  simp only [curve,Data.size_pair]
  omega

theorem point_bound {W : Affine F.K} (P : W.Point) : (point P).size ≤ 8*bits F.q+4 := by
  have h : (Data.n (tag P)).size=2 := by cases P <;> rfl
  have a := F.value_bound (x P)
  have b := F.value_bound (y P)
  simp only [point,Data.size_pair,h]
  omega

end Extension

namespace Problem

theorem tree_bound (i : Problem) :
    i.F.degree ≤ i.input.size ∧ Parameters.bits i.F.p ≤ i.input.size ∧
      i.input.size ≤ 42*Parameters.bits i.F.q+19 := by
  have a := i.F.description_bounds
  have b := i.F.curve_bound i.W
  have p := i.F.point_bound i.P
  have q := i.F.point_bound i.Q
  simp only [input,Extension.problem,Data.size_pair]
  omega

theorem compact_length (i : Problem) :
    Parameters.bits i.F.q ≤ (binaryWord i.input).length^2 ∧
      (binaryWord i.input).length ≤ 128*Parameters.bits i.F.q := by
  obtain ⟨d,p,a⟩ := i.tree_bound
  have u := binary_lower i.input
  constructor
  · rw [pow_two]
    exact i.F.card_bits.trans (Nat.mul_le_mul (d.trans u) (p.trans u))
  · have h := binary_length i.input
    have y : 0 < Parameters.bits i.F.q := Nat.succ_pos _
    omega

theorem header_length (i : Problem) :
    Parameters.bits i.F.q ≤ (binaryWord i.header).length ∧
      (binaryWord i.header).length ≤ 128*Parameters.bits i.F.q := by
  have h : i.header.size = Parameters.bits i.F.q+1+i.input.size+1 := rfl
  have a := i.tree_bound.2.2
  have u := binary_lower i.header
  have v := binary_length i.header
  have y : 0 < Parameters.bits i.F.q := Nat.succ_pos _
  omega

end Problem
end ECDLP.RAM
