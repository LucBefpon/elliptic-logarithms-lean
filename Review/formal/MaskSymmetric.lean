import Review.formal.MaskFibers

/-!
# Symmetrically split probes

The labels are the entries of the sum of the two points and the symmetric
outer product. They identify an unordered pair of points, including when
the two points agree.
-/

noncomputable section
namespace ECDLP.Mask
open Finset

variable {D T : Type} {B M k : ℕ}

abbrev Coordinates (D : Type) := D ⊕ (D × D)

def symProbe (p : Pairs D B) : Coordinates D → ℤ
  | .inl i => digit (p.1 i) + digit (p.2 i)
  | .inr (i,j) => digit (p.1 i) * digit (p.2 j) + digit (p.2 i) * digit (p.1 j)

theorem symProbe_swap (p : Pairs D B) : symProbe p.swap = symProbe p := by
  funext j
  cases j <;> simp [symProbe, add_comm]

theorem symProbe_small (hB : 0 < B) (hM : 2*B^2 ≤ M) (p q : Pairs D B)
    (j : Coordinates D) : (symProbe p j - symProbe q j).natAbs < M := by
  have hm : 2*(B:ℤ)^2 ≤ M := by exact_mod_cast hM
  have bounds (r : Pairs D B) : 1 ≤ symProbe r j ∧ symProbe r j ≤ 2*(B:ℤ)^2 := by
    have low (x : Fin B) : 1 ≤ digit x := by unfold digit; omega
    have high (x : Fin B) : digit x ≤ (B:ℤ) := by unfold digit; omega
    have pos (x y : Fin B) : 1 ≤ digit x * digit y :=
      one_le_mul_of_one_le_of_one_le (low _) (low _)
    have lim (x y : Fin B) : digit x * digit y ≤ (B:ℤ)^2 := by
      rw [sq]
      exact mul_le_mul (high _) (high _) (le_trans zero_le_one (low _)) (by positivity)
    cases j with
    | inl i =>
      simp only [symProbe]
      constructor
      · linarith [low (r.1 i),low (r.2 i)]
      · have hb : 1 ≤ (B:ℤ) := by omega
        nlinarith [high (r.1 i),high (r.2 i)]
    | inr ij =>
      simp only [symProbe]
      constructor
      · linarith [pos (r.1 ij.1) (r.2 ij.2),pos (r.2 ij.1) (r.1 ij.2)]
      · linarith [lim (r.1 ij.1) (r.2 ij.2),lim (r.2 ij.1) (r.1 ij.2)]
  have := bounds p
  have := bounds q
  omega

theorem equal_outer (v w : D → ℤ) (e : ∀ i j, v i * v j = w i * w j) :
    v = w ∨ v = -w := by
  have same (i : D) : v i = w i ∨ v i = -w i :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using e i i)
  by_cases nz : ∃ i, w i ≠ 0
  · obtain ⟨i,hi⟩ := nz
    rcases same i with eq|eq
    · left
      funext j
      apply mul_left_cancel₀ hi
      simpa [eq] using e i j
    · right
      funext j
      apply mul_left_cancel₀ hi
      rw [Pi.neg_apply,mul_neg,←neg_eq_iff_eq_neg]
      simpa only [eq,neg_mul] using e i j
  · push Not at nz
    left
    exact funext fun i => by simpa [nz] using same i

def diff (p : Pairs D B) : D → ℤ := fun i => digit (p.1 i) - digit (p.2 i)

theorem symProbe_eq {p q : Pairs D B} (h : symProbe p = symProbe q) :
    p = q ∨ p = q.swap := by
  have hs (i : D) : digit (p.1 i) + digit (p.2 i) =
      digit (q.1 i) + digit (q.2 i) := congrFun h (.inl i)
  have pair (i j : D) : diff p i * diff p j = diff q i * diff q j := by
    have e : digit (p.1 i) * digit (p.2 j) + digit (p.2 i) * digit (p.1 j) =
        digit (q.1 i) * digit (q.2 j) + digit (q.2 i) * digit (q.1 j) :=
      congrFun h (.inr (i,j))
    unfold diff
    linear_combination congrArg₂ (· * ·) (hs i) (hs j) - 2 * e
  rcases equal_outer (diff p) (diff q) pair with e|e
  · left
    apply Prod.ext <;> funext i <;> apply Fin.ext
    all_goals
      have s := hs i
      have t := congrFun e i
      simp only [diff,digit] at s t
      omega
  · right
    apply Prod.ext <;> funext i <;> apply Fin.ext
    all_goals
      have s := hs i
      have t := congrFun e i
      simp only [Pi.neg_apply,diff,digit,Prod.fst_swap,Prod.snd_swap] at s t ⊢
      omega

variable [Fintype D] [DecidableEq D] [Fintype T]

theorem symmetric_bound (A : T → Atom D B) (base : Pairs D B → ℂ)
    (hk : 0 < k) (hB : 16*k^2 ≤ B) (hM : 2*B^2 ≤ M)
    (unit : ∀ p, ‖base p‖ = 1) (hs : ∀ p, base p.swap = base p)
    (hm : ∀ x y : Cube D B, total A x (castVec y) = total A y (castVec x))
    (good : ∀ a : Cube (Coordinates D) M,
      ‖doubled A base symProbe a - diagonal base symProbe a‖ ≤ 1/2) :
    k^Fintype.card D ≤ 2*Fintype.card T := by
  have b : 0 < B := by nlinarith
  have m : 0 < M := lt_of_lt_of_le (by positivity) hM
  have same (p q : Pairs D B) (eq : symProbe p = symProbe q) :
      residual A p * base p = residual A q * base q := by
    rcases symProbe_eq eq with rfl|rfl
    · rfl
    rw [hs]
    simp only [residual,error,Prod.fst_swap,Prod.snd_swap,castVec_injective.eq_iff]
    simp only [hm q.2 q.1,eq_comm (a:=q.1)]
  have hp := fiber_bound m (symProbe_small b hM) (fun p => residual A p * base p) same
    (ε:=1/2) (fun a => by rw [difference]; exact good a)
  apply growth A hk hB
  simpa only [norm_mul,unit,mul_one] using hp

end ECDLP.Mask
end
