import Review.formal.Interpolation

/-!
# Deterministic generators and scalar logarithms in the small prime fields
The cost permitted here is polynomial in the auxiliary characteristic.
No factorization of its predecessor is needed.
-/
namespace ECDLP.Aux
set_option autoImplicit false

def find (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if p k then k else find p k

def test (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => if p k then test p k else false

theorem find_correct (p : ℕ → Bool) {k : ℕ} (h : ∃ j < k, p j) :
    find p k < k ∧ p (find p k) := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    rw [find]
    split
    · exact ⟨by omega,by assumption⟩
    · rename_i no
      obtain ⟨i,hi,ok⟩ := h
      have ne : i ≠ k := fun e => no (e ▸ ok)
      have w := ih ⟨i,by omega,ok⟩
      exact ⟨Nat.lt_succ_of_lt w.1,w.2⟩

theorem test_iff (p : ℕ → Bool) (k : ℕ) : test p k ↔ ∀ i < k, p i := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    rw [test]
    split
    · rename_i ok
      rw [ih]
      exact ⟨fun h i hi => if e : i=k then e.symm ▸ ok else h i (by omega),
        fun h i hi => h i (by omega)⟩
    · rename_i no
      exact ⟨fun bad => by contradiction,fun h => False.elim (no (h k (by omega)))⟩

variable {q : ℕ} [prime : Fact q.Prime]

def log (g x : ZMod q) := find (fun j => decide (g^j=x)) (q-1)

def full (g : ZMod q) :=
  decide (g≠0) && test (fun i => decide ((i:ZMod q)=0 ∨ g^(log g i)=i)) q

theorem full_iff (g : ZMod q) : full g ↔ g≠0 ∧
    ∀ x : ZMod q, x≠0 → g^(log g x)=x ∧ log g x < q-1 := by
  rw [full,Bool.and_eq_true,decide_eq_true_eq,test_iff]
  simp only [decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h x hx
    have e : g^(log g x)=x := by
      have r := h x.val x.val_lt
      rw [ZMod.natCast_zmod_val] at r
      exact r.resolve_left hx
    refine ⟨e,?_⟩
    unfold log
    suffices m : ∀ k, k < q → find (fun j => decide (g^j=x)) k < q-1 from
      m _ (by have := prime.out.two_le;omega)
    intro k
    induction k with
    | zero => simp [find];have := prime.out.two_le;omega
    | succ k ih =>
      intro hk
      rw [find]
      split
      · omega
      · exact ih (by omega)
  · intro h i _
    by_cases z : (i:ZMod q)=0
    · exact .inl z
    · exact .inr (h _ z).1

def base (q : ℕ) [Fact q.Prime] : ZMod q := (find (fun i => full (i:ZMod q)) q : ℕ)

theorem base_full : full (base q) := by
  obtain ⟨g,ng,gen⟩ := Interpolation.generator (ZMod q)
  rw [ZMod.card] at gen
  have h : full g := by
    refine (full_iff _).mpr ⟨ng,?_⟩
    intro x hx
    have e : ∃ j < q-1, decide (g^j=x) := by simpa only [decide_eq_true_eq] using gen x hx
    have a := find_correct _ e
    exact ⟨of_decide_eq_true a.2,a.1⟩
  exact (find_correct (fun i => full (i:ZMod q)) (k:=q)
    ⟨g.val,g.val_lt,by rw [ZMod.natCast_zmod_val];exact h⟩).2

theorem correct (x : ZMod q) (h : x≠0) :
    x=base q^(log (base q) x) ∧ log (base q) x ≤ q-1 := by
  have e := ((full_iff _).mp base_full).2 x h
  exact ⟨e.1.symm,e.2.le⟩

def generator (q : ℕ) [Fact q.Prime] : (ZMod q)ˣ :=
  Units.mk0 (base q) ((full_iff _).mp base_full).1

theorem order : orderOf (generator q) = q-1 := by
  have all (x : (ZMod q)ˣ) : x ∈ Subgroup.zpowers (generator q) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨(log (base q) x : ℤ),?_⟩
    rw [zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact (correct _ x.ne_zero).1.symm
  rw [orderOf_eq_card_of_forall_mem_zpowers all,Nat.card_eq_fintype_card,Fintype.card_units,
    ZMod.card]

end ECDLP.Aux
