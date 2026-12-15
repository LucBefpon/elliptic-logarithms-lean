import Review.formal.GroupRAMCoverage

/-!
Unpacking the input coverage and complexity quantifiers of the
finite-control theorem. The optional header gives a second bound in
the actual length of the binary string, even for sparse coefficients.
-/
namespace ECDLP.Verified
set_option autoImplicit false
open ECDLP.RAM ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open ECDLP.BitStacks.FiniteControl WeierstrassCurve

universe u

/-- All finite fields admit suitable presentations. The same machine
works for every presentation, not just one selected for each field. -/
theorem all_finite_curves :
    ∃ (T : Machine) (C A : ℕ), ∀ (K : Type u) [Field K] [DecidableEq K] [Finite K],
      (∃ F : Extension, Nat.card K=F.q ∧ Nonempty (K ≃+* F.K)) ∧
      ∀ (F : Extension) (φ : K ≃+* F.K) (W : Affine K) [W.IsElliptic] (P Q : W.Point),
      ∃ a : Answer, Presentation.Statement P Q a ∧
        T.Realizes (input Problem.input (Presentation.instanceOf (F:=F) φ P Q)) (output a)
          (2^(C*Parameters.width (Parameters.bits (Nat.card K))))
          ((Parameters.bits (Nat.card K)+1)^A/5) := by
  obtain ⟨T,C,A,h⟩ := every_presented_curve.{u}
  exact ⟨T,C,A,fun K _ _ _ => ⟨Extension.represents K,h K⟩⟩

def length (x : Problem) := (BitStacks.binaryWord x.header).length

theorem length_bounds (x : Problem) : b x ≤ length x ∧ length x ≤ 128*b x := x.header_length

theorem width_mono {a b : ℕ} (h : a ≤ b) : Parameters.width a ≤ Parameters.width b :=
  Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.mul_le_mul h (RAM.bits_monotone h)))

theorem by_serialized_length :
    ∃ (T : Machine) (C A : ℕ), ∀ x : Problem, ∃ a : Answer, Solved x.P x.Q a ∧
      T.Realizes (input Problem.header x) (output a)
        (2^(C*Parameters.width (length x))) ((length x+1)^A/5) := by
  obtain ⟨T,C,A,h⟩ := deterministic_header
  refine ⟨T,C,A,fun x => ?_⟩
  obtain ⟨a,ok,run⟩ := h x
  have u := (length_bounds x).1
  exact ⟨a,ok,run.grow (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (width_mono u)))
    (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.succ_le_succ u) A))⟩

end ECDLP.Verified
