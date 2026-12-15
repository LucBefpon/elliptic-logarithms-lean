import Review.formal.GroupWorkController
import Review.formal.GroupWorkIntegers

/-!
Word sizes through the controller even if every box bit is unsupported.
In particular each CRT input may be bounded independently of correctness,
and an arbitrary unsuccessful digit proposal cannot create a huge order.
-/
namespace ECDLP.GroupReduction.Work
open Signed ECDLP.Parameters

structure Short (cap : ℕ) (a : Answer) : Prop where
  pos : 0 < a.order
  size : a.order ≤ cap
  log : ∀ k, a.log? = some k → k < a.order

variable {a c : Answer} {i j b m n D T l e r p : ℕ}

lemma Short.weaken (h : Short i a) (le : i ≤ j) : Short j a :=
  ⟨h.pos,h.size.trans le,h.log⟩

lemma Short.merge (x : Short i a) (y : Short j c) :
    Short (i*j) (GroupReduction.merge a c) := by
  refine ⟨Nat.mul_pos x.pos y.pos,Nat.mul_le_mul x.size y.size,?_⟩
  intro k hit
  simp only [GroupReduction.merge] at hit ⊢
  split at hit
  · split at hit
    · rename_i co
      cases hit
      exact Nat.chineseRemainder_lt_mul co _ _ x.pos.ne' y.pos.ne'
    · contradiction
  · contradiction

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {paid : G → G → Run (Option ℕ)} {digit : G → G → Option ℕ}

lemma component_short (prime : l.Prime) (budget : DigitFits l b T paid digit)
    (P Q : G) : Short (l^e) (primePower l e digit P Q) := by
  refine ⟨Nat.pow_pos prime.pos, Nat.pow_le_pow_right prime.pos (orderExponent_le ..),?_⟩
  intro k hit
  simp only [primePower] at hit ⊢
  split at hit
  · exact lift_small budget _ _ _ k hit
  · contradiction

lemma mixed_short {P Q : G} {k : ℕ} (pos : 0<r)
    (hit : mixedSearch m n r D P Q = some k) : k < r := by
  obtain ⟨_,_,first⟩ := firstPattern_found hit
  obtain ⟨_,_,last⟩ := firstPattern_found first
  split at last
  · cases last
    exact Nat.mod_lt _ pos
  · contradiction

lemma check_short {P Q : G} {k : ℕ} {out : Option ℕ}
    (hit : Guarded.check r P Q out = some k) : k < r := by
  cases out with
  | none => contradiction
  | some l =>
    rw [Guarded.check] at hit
    split at hit
    · cases hit
      exact (by assumption : k < r ∧ k • P = Q).1
    · contradiction

lemma finish_short (b n D : ℕ) (A : Backend G) (P Q : G) :
    Short (2^b) (Guarded.finish b n D A P Q) := by
  let ord := readOrder b n (A.orderQuery n D P)
  have pos : 0<ord := Nat.succ_pos _
  refine ⟨pos,order_bound b n _,?_⟩
  intro k hit
  simp only [Guarded.finish] at hit ⊢
  split at hit
  · cases hit
    exact pos
  · split at hit
    · cases hit
      exact mixed_short pos (by assumption)
    · exact check_short hit

lemma residual_short (pos : 0<n) (size : n ≤ 2^b)
    (rough : Rough (threshold b (horizon b)) n) (A : Backend G) (P Q : G) :
    Short (2^b) (Guarded.residual b A n P Q) := by
  rw [Guarded.residual]
  split
  · refine ⟨Nat.zero_lt_one,Nat.two_pow_pos _,?_⟩
    intro k hit
    dsimp only at hit
    split at hit
    · cases hit
      exact Nat.zero_lt_one
    · contradiction
  · obtain ⟨i,_,h,_⟩ := choose_correct (2^width b+1) pos size rough
    rw [h]
    exact finish_short ..

lemma peel_short {residual : ℕ → G → G → Answer}
    (pos : 0<n) (size : n ≤ 2^i) (P Q : G)
    (next : ∀ r, r ∣ n → 0<r → Rough T r → ∀ U V, Short j (residual r U V)) :
    Short (n*j) (peelSmall T residual i n P Q) := by
  induction i generalizing n P Q with
  | zero =>
    rw [peelSmall]
    rw [pow_zero] at size
    have one : n=1 := by omega
    have rough : Rough T n := by
      intro l prime dv
      rw [one,Nat.dvd_one] at dv
      exact (prime.ne_one dv).elim
    exact (next _ (dvd_refl _) pos rough _ _).weaken (Nat.le_mul_of_pos_left _ pos)
  | succ i ih =>
    rw [peelSmall]
    have h := smallDivisor_spec n T
    cases choice : smallDivisor n T with
    | none =>
      rw [choice] at h
      exact (next _ (dvd_refl _) pos h _ _).weaken (Nat.le_mul_of_pos_left _ pos)
    | some l =>
      rw [choice] at h
      obtain ⟨prime,dv,low⟩ := h
      obtain ⟨_,mul,pr,_⟩ := strip_spec prime pos size
      have dr : (strip l (i+1) n).2 ∣ n := ⟨_,mul.trans (Nat.mul_comm _ _)⟩
      have ls := (Nat.le_of_dvd pos dv).trans size
      have first := component_short (G:=G) (e:=(strip l (i+1) n).1) prime (scanFits ls low)
      have more := ih pr (strip_decreases prime dv pos size)
      have tail := fun U V => more U V (fun r rd => next r (rd.trans dr))
      exact ((first _ _).merge (tail _ _)).weaken (by rw [← Nat.mul_assoc,← mul])

theorem solve_short (prime : p.Prime) (ps : p ≤ 2^b)
    (pos : 0<n) (size : n ≤ 2^b) (P Q : G) (A : Backend G)
    (budget : DigitFits p b (threshold b (horizon b)) paid digit) :
    Short (2^(b+b)) (Guarded.solve b p n digit A P Q) := by
  obtain ⟨_,mul,pr,_⟩ := strip_spec prime pos size
  have dr : (strip p b n).2 ∣ n := ⟨_,mul.trans (Nat.mul_comm _ _)⟩
  have small := (Nat.le_of_dvd pos dr).trans size
  have first : ∀ U V : G, Short (p^(strip p b n).1) (primePower p (strip p b n).1
      (if p ≤ threshold b (horizon b) then fun X Y => GroupReduction.scan X Y p else digit)
      U V) := by
    intro U V
    split
    · exact component_short prime (scanFits ps ‹_›) _ _
    · exact component_short prime budget _ _
  have tail := fun U V => peel_short (residual:=Guarded.residual b A) pr small U V
    (fun _ d pos' rough _ _ =>
      residual_short pos' ((Nat.le_of_dvd pr d).trans small) rough A _ _)
  unfold Guarded.solve streamSolve
  exact ((first _ _).merge (tail _ _)).weaken (by
    rw [← Nat.mul_assoc,← mul,pow_add]
    exact Nat.mul_le_mul_right _ size)

end ECDLP.GroupReduction.Work

