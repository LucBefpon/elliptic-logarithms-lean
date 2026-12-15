import Review.formal.PostElliptic
import Review.formal.PostBits

/-!
# Main result

One deterministic, finite-alphabet, finite-state Mathlib TM0 machine.
The constants in the time and space bounds precede the field quantifier.
Inputs are valid power-basis presentations. The presentation isomorphism
identifies what the characters mean and is never provided to the machine.
No promises on order, characteristic, membership or nondegeneracy of the
points are used.
-/
namespace ECDLP.Conclusion
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
open ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open ECDLP.BitStacks (binaryWord wire sym)
open ECDLP.Verified ECDLP.Post WeierstrassCurve Turing

universe u

theorem card_ge {K : Type u} [Field K] [Finite K] : 2 ≤ Nat.card K := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

noncomputable def configurationBits (T : Binary) (S : ℕ) := Nat.card (Slots T.Γ T.Λ S)

/-- The exponent surcharge depends on the one fixed finite table alone. -/
noncomputable def overhead (T : Binary) := Nat.card (Token T.Γ T.Λ)

theorem bit_bound (T : Binary) {S D q : ℕ} (p : S+1 ≤ (bits q+1)^D) :
    configurationBits T S ≤ (bits q+1)^(D+overhead T) := by
  rw [configurationBits,Post.slots,pow_add]
  refine Nat.mul_le_mul p ?_
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left
    (show 2 ≤ bits q+1 from Nat.succ_le_succ (Nat.succ_pos _)) _)

theorem subexp_rate {t C b : ℕ} (u : t ≤ 2^(C*width b)) (k : ℕ)
    (large : 2^(16*(k*C)*(k*C)+2) ≤ b) : t^k ≤ 2^b := by
  refine (Nat.pow_le_pow_left u k).trans ?_
  rw [←pow_mul,Nat.mul_comm _ k,←Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (sublinear _ _ large)

def Certified (T : Binary) (C D q : ℕ) (x : List Bool) (a : Answer) : Prop :=
  ∃ t S : ℕ, Post.Exact T.M (T.code x) (T.code (reply a)) t S ∧
    (T.code x).length ≤ S+1 ∧ (T.code (reply a)).length ≤ S+1 ∧
    (∀ p q' : View T.Γ T.Λ, Inside S p → Inside S q' → store S p=store S q' → p=q') ∧
    (∀ a', ListBlank.mk (T.code (reply a')) ∈ TM0.eval T.M (T.code x) ↔ a'=a) ∧
    t ≤ 2^(C*width (bits q)) ∧ S+1 ≤ (bits q+1)^D ∧
    configurationBits T S ≤ (bits q+1)^(D+overhead T) ∧
    (∀ k, 2^(16*(k*C)*(k*C)+2) ≤ bits q → t^k ≤ 2^bits q) ∧
    (t:ℝ) ≤ (2:ℝ)^((4:ℝ)*C*Real.sqrt ((bits q:ℝ)*Real.log (bits q))) ∧
    (16 ≤ q → (t:ℝ) ≤ Real.exp (16*C*Real.sqrt (Real.log q * Real.log (Real.log q))))

theorem certify {T : Binary} {C D q : ℕ} {x : List Bool} {a : Answer}
    (z : 2 ≤ q) (v : Within T C D (bits q) x a) : Certified T C D q x a := by
  have e := v.read
  obtain ⟨t,S,h,g,p⟩ := v
  obtain ⟨r,d,done⟩ := Executes.clock h
  have gd := d.trans g
  exact ⟨r,S,done,h.1,h.2.1,fun _ _ => store_inj,e,gd,p,bit_bound T p,subexp_rate gd,
    clock_real (two_le_bits z) gd,
    fun w => clock_card w gd⟩

/-- Every finite field admits a presentation. For every such choice,
the machine computes the order and the unique least nonnegative
logarithm, or determines that there is no logarithm. -/
theorem ecdlp :
    ∃ (T : Binary) (C D : ℕ), ∀ (K : Type u) [Field K] [DecidableEq K] [Finite K],
      (∃ F : Extension, Nat.card K = F.q ∧ Nonempty (K ≃+* F.K)) ∧
      ∀ (F : Extension) (φ : K ≃+* F.K) (W : Affine K) [W.IsElliptic] (P Q : W.Point),
      ∃ a : Answer, a.order = addOrderOf P ∧
        (a.log? = none ↔ Q ∉ AddSubgroup.zmultiples P) ∧
        (∀ k, a.log? = some k ↔ k < a.order ∧ k • P = Q) ∧
        (∀ k, a.log? = some k → ∀ j : ℕ, j • P = Q → k ≤ j) ∧
        Certified T C D (Nat.card K)
          (query Problem.input (Presentation.instanceOf (F:=F) φ P Q)) a := by
  obtain ⟨T,C,D,v⟩ := compact
  refine ⟨T,C,D,fun K _ _ _ => ⟨Extension.represents K,?_⟩⟩
  intro F φ W _ P Q
  obtain ⟨a,ok,h⟩ := v (Presentation.instanceOf (F:=F) φ P Q)
  obtain ⟨ord,absent,log,least⟩ := (Presentation.iff_solved φ P Q a).mp ok
  rw [Presentation.bits_eq φ P Q] at h
  exact ⟨a,ord,absent,log,least,certify card_ge h⟩

#print axioms ecdlp
#print axioms Post.Exact.unique
#print axioms Post.store_inj
#print axioms Post.Binary.injective
#print axioms query_unique
#print axioms reply_unique
#print axioms Problem.compact_length
#print axioms Problem.header_length

end ECDLP.Conclusion
