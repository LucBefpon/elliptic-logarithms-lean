import Review.formal.MaskFourier

/-!
# A fixed duplication mask cannot be short even for absolute-error queries

Each test phase is bilinear in the two copies of the point, with an
additional linear phase on the first copy. Translated to one-based digits
the label vector consists exactly of (xᵢ, xᵢ yᵢ). Restricted to the diagonal
this family varies the linear and diagonal quadratic coefficients. Any other
unit multiplier can be held fixed in all tests.

The conclusion only concerns a fixed expansion independent of these tests.
It gives no lower bound against a general algorithm, or against gadgets
with unrestricted additional variables on both sides.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Complex

variable {D T J : Type} {B M k : ℕ}

abbrev Pairs (D : Type) (B : ℕ) := Cube D B × Cube D B

def digit (x : Fin B) : ℤ := x.val + (1:ℤ)

def probe (p : Pairs D B) : D ⊕ D → ℤ
  | .inl i => digit (p.1 i)
  | .inr i => digit (p.1 i) * digit (p.2 i)

theorem probe_injective : Function.Injective (@probe D B) := by
  intro p q e
  have he (i : D) : digit (p.1 i) = digit (q.1 i) := congrFun e (.inl i)
  apply Prod.ext
  · funext i
    have := he i
    unfold digit at this
    exact Fin.ext (by omega)
  · funext i
    have h : digit (p.1 i) * digit (p.2 i) = digit (q.1 i) * digit (q.2 i) :=
      congrFun e (.inr i)
    rw [he i] at h
    have e' := mul_left_cancel₀ (by unfold digit; omega : digit (q.1 i) ≠ 0) h
    unfold digit at e'
    exact Fin.ext (by omega)

theorem probe_range (p : Pairs D B) (j : D ⊕ D) :
    1 ≤ probe p j ∧ probe p j ≤ (B:ℤ)^2 := by
  have low (x : Fin B) : 1 ≤ digit x := by unfold digit; omega
  have high (x : Fin B) : digit x ≤ (B:ℤ) := by unfold digit; omega
  cases j with
  | inl i =>
    have := low (p.1 i)
    have := high (p.1 i)
    dsimp [probe]
    constructor <;> nlinarith
  | inr i =>
    simp only [probe, sq]
    constructor
    · exact one_le_mul_of_one_le_of_one_le (low _) (low _)
    · exact mul_le_mul (high _) (high _) (le_trans zero_le_one (low _)) (by positivity)

theorem probe_small (hM : B^2 ≤ M) (p q : Pairs D B) (j : D ⊕ D) :
    (probe p j - probe q j).natAbs < M := by
  have hm : (B:ℤ)^2 ≤ M := by exact_mod_cast hM
  have := probe_range p j
  have := probe_range q j
  omega

variable [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] [Fintype T]
variable (A : T → Atom D B) (base : Pairs D B → ℂ) (tag : Pairs D B → J → ℤ)

/-- Proposed weighted sum over two copies. -/
def doubled (a : Cube J M) : ℂ :=
  ∑ p : Pairs D B, total A p.1 (castVec p.2) * (base p * sample tag a p)

/-- Desired value on the diagonal only. -/
def diagonal (a : Cube J M) : ℂ :=
  ∑ x : Cube D B, base (x,x) * sample tag a (x,x)

omit [DecidableEq J] in
theorem difference (a : Cube J M) :
    ∑ p : Pairs D B, residual A p * base p * sample tag a p =
      doubled A base tag a - diagonal base tag a := by
  have split (p : Pairs D B) :
      residual A p * base p * sample tag a p =
        total A p.1 (castVec p.2) * (base p * sample tag a p) -
          if p.2 = p.1 then base p * sample tag a p else 0 := by
    simp only [residual,error,castVec_injective.eq_iff]
    split <;> ring
  simp_rw [split]
  rw [sum_sub_distrib, doubled, diagonal]
  congr 1
  rw [Fintype.sum_prod_type]
  simp

theorem residual_bound (hM : 0 < M) (inj : Function.Injective tag)
    (small : ∀ p q j, (tag p j - tag q j).natAbs < M) (unit : ∀ p, ‖base p‖ = 1)
    {ε : ℝ} (good : ∀ a : Cube J M, ‖doubled A base tag a - diagonal base tag a‖ ≤ ε) :
    ∑ p, ‖residual A p‖^2 ≤ ε^2 := by
  have h := recover_l2 hM inj small (fun p => residual A p * base p)
    (ε:=ε) (fun a => by rw [difference]; exact good a)
  simpa only [norm_mul,unit,mul_one] using h

/-- Even when the common, fixed base has off-diagonal terms, varying just
the linear and diagonal coefficients gives a complete set of tests. -/
theorem obstruction (hk : 0 < k) (hB : 16*k^2 ≤ B) (hM : B^2 ≤ M)
    (unit : ∀ p, ‖base p‖ = 1)
    (good : ∀ a : Cube (D ⊕ D) M, ‖doubled A base probe a - diagonal base probe a‖ ≤ 1/2) :
    k^Fintype.card D ≤ 2*Fintype.card T := by
  have b : 0 < B := by nlinarith
  have m : 0 < M := lt_of_lt_of_le (by positivity) hM
  exact growth A hk hB
    (residual_bound A base _ m probe_injective (probe_small hM) unit good)

/-- Only the real components are needed when a quarter-turn of the
constant phase can also be tested with the same mask. -/
theorem real_obstruction (hk : 0 < k) (hB : 16*k^2 ≤ B) (hM : B^2 ≤ M)
    (unit : ∀ p, ‖base p‖ = 1)
    (good : ∀ a : Cube (D ⊕ D) M, ∀ w ∈ ({1,I} : Finset ℂ),
      |(w * (doubled A base probe a - diagonal base probe a)).re| ≤ 1/4) :
    k^Fintype.card D ≤ 2*Fintype.card T := by
  apply obstruction A base hk hB hM unit
  intro a
  have r := good a 1 (by simp)
  have s := good a I (by simp)
  rw [one_mul] at r
  rw [I_mul_re,abs_neg] at s
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

end ECDLP.Mask
end
