import Review.formal.GaussHeight

/-!
# Logarithmic Fourier descent

A symmetric nearest-integer shear, followed by at most two coordinate
rotations, either finishes or at least halves the positive integer
|det Q|. The prefix, word length, allowed shear entries and intermediate
frame sizes are bounded explicitly. All lower-rank inputs are included.
-/

namespace ECDLP.Gauss.Frame
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Frame ι}

theorem pivot (h : F.Isotropic) (hn : F.q.det ≠ 0) (hc : F.Centered)
    (hr : F.num ≠ 0) :
    ∃ l : List ι, l.length ≤ 2 ∧
      (F.walk (l.map Move.one)).q.det ≠ 0 ∧
      2*|(F.walk (l.map Move.one)).q.det| ≤ |F.q.det| := by
  by_cases diag : ∃ i, F.num i i ≠ 0
  · obtain ⟨i,hi⟩ := diag
    refine ⟨[i],by simp,?_⟩
    change (F.rotate i).q.det ≠ 0 ∧ 2*|(F.rotate i).q.det| ≤ |F.q.det|
    rw [det_rotate]
    exact ⟨hi,hc i i⟩
  push Not at diag
  have off : ∃ i j, F.num i j ≠ 0 := by
    by_contra! he
    exact hr (Matrix.ext he)
  obtain ⟨i,j,hij⟩ := off
  have ne : i ≠ j := by intro e; subst j; exact hij (diag _)
  refine ⟨[i,j],by simp,?_⟩
  let D := ((F.rotate i).rotate j).q.det
  change D ≠ 0 ∧ 2*|D| ≤ |F.q.det|
  have e : F.q.det * D = -(F.num i j)^2 := det_two h hn ne (diag _) (diag _)
  constructor
  · intro z
    rw [z, mul_zero] at e
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hij)) e.symm
  · apply le_of_mul_le_mul_left _ (abs_pos.mpr hn)
    have m := hc i j
    calc
      _ = 2*|F.q.det*D| := by rw [abs_mul]; ring
      _ = (2*|F.num i j|)*|F.num i j| := by rw [e, abs_neg, abs_pow]; ring
      _ ≤ _ := mul_le_mul m (by linarith [abs_nonneg (F.num i j)]) (abs_nonneg _)
        (abs_nonneg _)

/-- The integral descent once Q is nonsingular, indexed by the bit bound t. -/
theorem descent (h : F.Isotropic) (hn : F.q.det ≠ 0)
    {B : ℕ} (hb : F.Height B) (t : ℕ) (ht : |F.q.det| < 2^t) :
    ∃ l : List (Move ι), l.length ≤ 3*t ∧
      (∀ m ∈ l, Move.Small (Nat.factorial (Fintype.card ι) * B) m) ∧
      (F.walk l).q = 0 := by
  induction t generalizing F with
  | zero =>
    rw [pow_zero] at ht
    have := abs_pos.mpr hn
    omega
  | succ t ih =>
    let m := Move.shear F.correction (correction_symm h hn)
    have ms : Move.Small (Nat.factorial (Fintype.card ι) * B) m := hb.correction hn
    have iso : F.center.Isotropic := h.move m
    by_cases stop : F.center.num = 0
    · refine ⟨[m,.all], by simp; omega, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ms
        · trivial
      · exact p_zero_of_num_zero (F:=F.center) hn stop
    obtain ⟨r,lr,nz,dec⟩ := pivot iso hn (center_bound hn) stop
    change 2*|(F.center.walk (r.map Move.one)).q.det| ≤ |F.q.det| at dec
    rw [pow_succ] at ht
    have ht' : |(F.center.walk (r.map Move.one)).q.det| < 2^t := by linarith
    have bd := hb.after hn r (by linarith [abs_nonneg (F.center.walk (r.map Move.one)).q.det])
    obtain ⟨w,lw,sw,endw⟩ := ih (iso.walk _) nz bd ht'
    refine ⟨m::(r.map Move.one ++ w), ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_append, List.length_map]; omega
    · intro u hu
      rw [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hu | hu
      · exact ms
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu; trivial
      · exact sw u hu
    · rw [walk_cons, walk_append]
      exact endw

/-- Maximum permitted absolute value in any symmetric shear. -/
def maxShear (d B : ℕ) : ℕ := d.factorial * maxDet d B

/-- Number of moves. The single simultaneous final rotation can also be
implemented by d successive scalar Fourier transforms. -/
def maxMoves (d B : ℕ) : ℕ := d + 3*((maxDet d B).log2+1)

theorem reduce (h : F.Isotropic) (hp : F.Primitive) {B : ℕ} (hb : F.Bounded B) :
    ∃ l : List (Move ι),
      l.length ≤ maxMoves (Fintype.card ι) B ∧
      (∀ m ∈ l, Move.Small (maxShear (Fintype.card ι) B) m) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det := by
  obtain ⟨r,lr,nz⟩ := full h hp
  let n := maxDet (Fintype.card ι) B
  have bnd := (hb.rotations r).height
  have t : |(F.walk (r.map Move.one)).q.det| < (2:ℤ)^(n.log2+1) := by
    refine lt_of_le_of_lt bnd.1 ?_
    exact_mod_cast Nat.lt_log2_self (n:=n)
  obtain ⟨w,lw,sw,endw⟩ := descent (h.walk _) nz bnd (n.log2+1) t
  refine ⟨r.map Move.one ++ w,?_,?_,?_,?_⟩
  · rw [List.length_append, List.length_map, maxMoves]
    exact Nat.add_le_add lr lw
  · intro u hu
    rcases List.mem_append.mp hu with e | e
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e; trivial
    · exact sw u e
  · rw [walk_append]; exact endw
  · exact (hp.walk _).unit_of_zero (by rw [walk_append]; exact endw)

/-- A conservative, explicit entry bound for any word with bounded shears. -/
def growth (d s : ℕ) : ℕ := 1 + d*s

omit [Fintype ι] [DecidableEq ι] in
theorem Bounded.mono {b b' : ℕ} (h : F.Bounded b) (he : b ≤ b') :
    F.Bounded b' :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.mpr he), (h i j).2.trans (Nat.cast_le.mpr he)⟩

theorem Bounded.move {B s : ℕ} (hb : F.Bounded B) {m : Move ι} (hs : Move.Small s m) :
    (F.move m).Bounded (growth (Fintype.card ι) s * B) := by
  have up : B ≤ growth (Fintype.card ι) s * B := by
    rw [growth, add_mul, one_mul]
    exact Nat.le_add_right _ _
  cases m with
  | one i => exact (hb.rotate i).mono up
  | all =>
    apply Bounded.mono _ up
    intro i j
    simp only [Frame.move, Matrix.neg_apply, abs_neg]
    exact (hb i j).symm
  | shear K hk =>
    have hK : ∀ i j, |K i j| ≤ (s:ℤ) := hs
    intro i j
    refine ⟨?_,((hb.mono up) i j).2⟩
    change |F.p i j-(K*F.q) i j| ≤ _
    have sum : |(K*F.q) i j| ≤ (Fintype.card ι : ℤ)*(s*B) := by
      rw [Matrix.mul_apply]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [← Finset.card_univ, ← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro k _
      rw [abs_mul]
      exact mul_le_mul (hK i k) (hb k j).2 (abs_nonneg _) (Nat.cast_nonneg _)
    apply (abs_sub _ _).trans
    rw [growth, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    linarith [(hb i j).1]

theorem Bounded.walk {B s : ℕ} (hb : F.Bounded B) (l : List (Move ι))
    (hs : ∀ m ∈ l, Move.Small s m) :
    (F.walk l).Bounded (growth (Fintype.card ι) s ^ l.length * B) := by
  induction l generalizing B F with
  | nil => simpa
  | cons m l ih =>
    rw [walk_cons, List.length_cons, pow_succ, mul_assoc]
    apply ih (hb.move (hs m (List.mem_cons_self ..)))
    exact fun u e => hs u (List.mem_cons_of_mem m e)

end ECDLP.Gauss.Frame
