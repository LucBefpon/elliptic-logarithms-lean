import Review.formal.EndToEnd
import Review.formal.PostOrdinalTape

/-!
# Integer-indexed single-tape algorithm

A fixed rectangular array suffices. State 0 is initial and letter 0
is blank. The boundary is letter 1. Letters 2 and 3 mean bit zero
and bit one respectively. The time and space refer to Turing.TM0.step.
The direct finite-vector interpreter also succeeds with the same
number of steps and the same space allowance, including input and output.
-/
namespace ECDLP.Post.Ordinal
set_option autoImplicit false
open Turing

variable {m n : ℕ}

private def interface (A : Table m n) : Binary where
  Γ := Letter m
  Λ := State n
  blank := inferInstance
  start := inferInstance
  letters := inferInstance
  states := inferInstance
  M := machine A
  boundary := boundary m
  digit := digit m
  inj := by
    intro b c eq
    have q := congrArg Fin.val eq
    cases b <;> cases c <;> first | rfl | simp [digit] at q
  nonblank := by
    intro b h
    have q := congrArg Fin.val h
    cases b <;> simp [digit] at q
  distinct := by
    intro b h
    have q := congrArg Fin.val h
    cases b <;> simp [digit,boundary] at q
  boundary_nonblank := by
    intro h
    have q := congrArg Fin.val h
    simp [boundary] at q

theorem word_injective (m : ℕ) : Function.Injective (fun x => ListBlank.mk (word m x)) :=
  Binary.injective (interface (rows (n:=0) (m:=m) (fun _ _ => none)))

end ECDLP.Post.Ordinal

namespace ECDLP.Conclusion
set_option autoImplicit false
open ECDLP.Parameters ECDLP.RAM ECDLP.GroupReduction ECDLP.Verified
open ECDLP.Post.Ordinal WeierstrassCurve Turing

universe u

theorem ecdlp_table :
    ∃ (m n : ℕ) (A : Table m n) (C D : ℕ),
    ∀ (K : Type u) [Field K] [DecidableEq K] [Finite K],
      (∃ F : Extension, Nat.card K = F.q ∧ Nonempty (K ≃+* F.K)) ∧
      ∀ (F : Extension) (φ : K ≃+* F.K) (W : Affine K) [W.IsElliptic] (P Q : W.Point),
      ∃ a : Answer, a.order = addOrderOf P ∧
        (a.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
        (∀ k, a.log? = some k ↔ k < a.order ∧ k • P = Q) ∧
        (∀ k, a.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) ∧
        let b := bits (Nat.card K)
        let x := word m (query Problem.input (Presentation.instanceOf (F:=F) φ P Q))
        let y := word m (reply a)
        ∃ t S : ℕ,
          t ≤ 2^(C*width b) ∧
          (t:ℝ) ≤ (2:ℝ)^((4:ℝ)*C*Real.sqrt ((b:ℝ)*Real.log b)) ∧
          S+1 ≤ (b+1)^D ∧
          Trajectory (machine A) x y t S ∧
          (∀ a', ListBlank.mk (word m (reply a')) ∈ TM0.eval (machine A) x ↔ a'=a) ∧
          ∃ c, simulate A x t S = some c ∧ c.head = 0 ∧ c.tape = display S y ∧ read A c = none := by
  obtain ⟨B,C,D,v⟩ := compact
  obtain ⟨m,n,A,run⟩ := tabulate B
  refine ⟨m,n,A,C,D,fun K _ _ _ => ⟨Extension.represents K,?_⟩⟩
  intro F φ W _ P Q
  obtain ⟨a,ok,h⟩ := v (Presentation.instanceOf (F:=F) φ P Q)
  obtain ⟨ord,absent,log,least⟩ := (Presentation.iff_solved φ P Q a).mp ok
  rw [Presentation.bits_eq φ P Q] at h
  obtain ⟨t,S,r,time,space⟩ := h
  obtain ⟨t',le,path⟩ := trajectory (run r)
  have bound := le.trans time
  refine ⟨a,ord,absent,log,least,t',S,bound,clock_real (two_le_bits card_ge) bound,
    space,path,?_,on_array path⟩
  intro a'
  exact ⟨fun p => reply_unique (word_injective m (Part.mem_unique p path.2.2.1)),
    fun e => e.symm ▸ path.2.2.1⟩

#print axioms ecdlp_table
#print axioms ECDLP.Post.Ordinal.word_injective

end ECDLP.Conclusion
