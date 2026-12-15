import Review.formal.GroupFixedDecode
import Review.formal.PostOrdinal

/-!
# One transition table, linear-size input with fixed-width coefficients
-/
namespace ECDLP.Fixed
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
open ECDLP.BitStacks (binaryWord binary_length num num_high num_short)
open WeierstrassCurve

open ECDLP.Post.Ordinal ECDLP.GroupReduction.RadixBox ECDLP.GroupReduction
open ECDLP.Conclusion Turing

theorem parsed : AnswerE env Problem.answer := Build.lift (r:=id) Verified.uniform covers

theorem unique : Function.Injective (query input) :=
  BitStacks.binary_injective.comp injective

theorem ecdlp_fixed :
    ∃ (m n : ℕ) (A : Table m n) (C D : ℕ), ∀ i : Problem,
      let b := bits i.F.q
      let x := query input i
      let L := x.length
      b ≤ L ∧ L ≤ 128*b ∧
      ∃ (a : Answer) (t S : ℕ), Solved i.P i.Q a ∧
        t ≤ 2^(C*width b) ∧ S+1 ≤ (b+1)^D ∧
        t ≤ 2^(C*width L) ∧ S+1 ≤ (L+1)^D ∧
        (t:ℝ) ≤ (2:ℝ)^((4:ℝ)*C*Real.sqrt ((L:ℝ)*Real.log L)) ∧
        Trajectory (machine A) (word m x) (word m (reply a)) t S ∧
        (∀ a', ListBlank.mk (word m (reply a')) ∈ TM0.eval (machine A) (word m x) ↔ a'=a) ∧
        ∃ c, simulate A (word m x) t S = some c ∧ c.head = 0 ∧
          c.tape = display S (word m (reply a)) ∧ read A c = none := by
  obtain ⟨T,C,D,p⟩ := on_records (env:=env) rfl parsed
  obtain ⟨m,n,A,convert⟩ := tabulate T
  refine ⟨m,n,A,C,D,fun i => ?_⟩
  obtain ⟨a,v,t,S,w,u,g⟩ := p i
  obtain ⟨r,z,path⟩ := trajectory (convert w)
  have lower : bits i.F.q ≤ (query input i).length := (length i).1
  have h := z.trans u
  have bound : r ≤ 2^(C*width (query input i).length) :=
    h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Verified.width_mono lower)))
  have two : 2 ≤ bits i.F.q := bits_monotone (i.F.prime.two_le.trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) i.F.p))
  refine ⟨lower,(length i).2,a,r,S,v,h,g,bound,g.trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ lower) D),clock_real (two.trans lower) bound,
    path,?_,on_array path⟩
  intro a'
  exact ⟨fun h => reply_unique (word_injective m (Part.mem_unique h path.2.2.1)),
    fun h => h.symm ▸ path.2.2.1⟩

#print axioms ecdlp_fixed
#print axioms unique

end ECDLP.Fixed

