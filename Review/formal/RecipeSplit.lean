import Review.formal.RecipeSize

/-!
Signed supports need just two selected nonzero coordinates at each
recursive call. The proof also records a strict drop in support of
every recursive input, including the argument of the extra determinant.
-/
namespace ECDLP.Tate.Lattice

variable {I : Type}

def Signed (v : I → ℤ) := ∀ i, (v i).natAbs ≤ 1

/-- At each index at most one piece of the partition is nonzero. -/
def Split (v p q r : I → ℤ) :=
  ∀ k, (p k = v k ∧ q k = 0 ∧ r k = 0) ∨
       (p k = 0 ∧ q k = v k ∧ r k = 0) ∨
       (p k = 0 ∧ q k = 0 ∧ r k = v k)

variable [DecidableEq I]

theorem split_off {v : I → ℤ} (h : Signed v) {i j : I} (hi : v i ≠ 0)
    (hj : v j ≠ 0) (ne : i ≠ j) :
    let q := signBasis i (v i)
    let r := signBasis j (v j)
    let p := v - q - r
    Split v p q r ∧ q ≠ 0 ∧ r ≠ 0 := by
  dsimp only
  refine ⟨fun k => ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply,sign_at hi (h _),sign_at hj (h _)]
    by_cases a : k=i
    · subst k; simp [ne]
    by_cases b : k=j
    · subst k; simp [ne.symm]
    simp [a,b]
  · intro z
    have u := congrFun z i
    simp [sign_at hi (h _),hi] at u
  · intro z
    have u := congrFun z j
    simp [sign_at hj (h _),hj] at u

variable [Fintype I]

def support (v : I → ℤ) := Finset.univ.filter fun i => v i ≠ 0

omit [DecidableEq I] in
theorem mem_support {v : I → ℤ} {i : I} : i ∈ support v ↔ v i ≠ 0 := by simp [support]

def Before (v x : I → ℤ) := Signed x ∧ (support x).card < (support v).card

variable {v p q r : I → ℤ}

omit [DecidableEq I] [Fintype I] in
private theorem nonzero {x y : I → ℤ} (u : y ≠ 0)
    (keep : ∀ k, y k ≠ 0 → x k ≠ 0) : x ≠ 0 := by
  obtain ⟨k,h⟩ := Function.ne_iff.mp u
  exact fun bad => keep k h (congrFun bad k)

omit [DecidableEq I] in
private theorem before (h : Signed v) {x y : I → ℤ} (u : y≠0)
    (le : ∀ k, (x k).natAbs ≤ (v k).natAbs)
    (skip : ∀ k, y k ≠ 0 → v k ≠ 0 ∧ x k = 0) : Before v x := by
  refine ⟨fun k => (le k).trans (h k), Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro i hi
    rw [mem_support] at hi ⊢
    have := le i
    omega
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp u
    obtain ⟨vk,xk⟩ := skip k hk
    intro sub
    exact (mem_support.mp (sub (mem_support.mpr vk))) xk

omit [DecidableEq I] [Fintype I] in
theorem Split.units (part : Split v p q r) (h : Signed v) (u : q ≠ 0) (w : r ≠ 0) :
    Small (p+(q-r)) ∧ Small (p-(q-r)) ∧ Small (p+r) ∧ Small (p-r) ∧ Small q := by
  refine ⟨⟨nonzero u ?_,?_⟩,⟨nonzero u ?_,?_⟩,⟨nonzero w ?_,?_⟩,⟨nonzero w ?_,?_⟩,u,?_⟩
  all_goals
    intro k
    have hk := h k
    try simp only [Pi.add_apply,Pi.sub_apply]
    rcases part k with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> omega

omit [DecidableEq I] in
theorem Split.decrease (part : Split v p q r) (h : Signed v)
    (t : p ≠ 0) (u : q ≠ 0) (w : r ≠ 0) :
    Before v p ∧ Before v q ∧ Before v r ∧
    Before v (p+q) ∧ Before v (p+r) ∧ Before v (q+r) ∧ Before v (q-r) := by
  refine ⟨before h w ?_ ?_, before h w ?_ ?_, before h u ?_ ?_,
    before h w ?_ ?_, before h u ?_ ?_, before h t ?_ ?_, before h t ?_ ?_⟩
  all_goals
    intro k
    try simp only [Pi.add_apply,Pi.sub_apply]
    rcases part k with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> omega

end ECDLP.Tate.Lattice
