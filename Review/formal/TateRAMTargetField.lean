import Review.formal.TateRAMEntry

/-!
# Signed reconstruction directly into a polynomial-basis target field

For the final evaluation the accumulator represents the most significant
prefix as a polynomial in the target root. Only one integer coefficient
and one target accumulator are needed at each step.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.SignedCRT ECDLP.Clear Finset
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {n b cut k j : ι → ℕ} {m d : ι → ℕ → ℤ} {p : ι → ℤ}
open ECDLP.GroupReduction ECDLP.GroupReduction.PolynomialField
variable {F : ι → Extension} {u : ∀ i, Entry (cut i) (b i)}
    {x : ∀ i, (F i).K} {t : ∀ i, (u i).F} {V : ∀ i, Entry.Values (cut i) (b i)}

section
variable {R : Type} [CommRing R]

def high (α : R) (a : ℕ → ℤ) (n k : ℕ) :=
  ∑ j ∈ range k, (a (n-k+j):R)*α^j

theorem high_step (α : R) (a : ℕ → ℤ) {n k : ℕ} (ok : k < n) :
    high α a n (k+1) = high α a n k * α + (a (n-(k+1)):R) := by
  unfold high
  rw [Finset.sum_range_succ',Finset.sum_mul,Nat.add_zero,pow_zero,mul_one]
  refine congrArg (· + (a (n-(k+1)):R)) (sum_congr rfl ?_)
  intro i _
  rw [show n-(k+1)+(i+1) = n-k+i from by omega, pow_succ,mul_assoc]
end

theorem SamplesE.evaluate (h : SamplesE e V) (bank : BankE e F)
    (y : FieldE e (F:=F) x) (v : Subexp e.s b) :
    FieldE e (F:=F) (fun i => Entry.evaluate (F i).p (x i) (V i)) := by
  let t := h.len.add (NatE.lit e 1)
  let A := fun i => Entry.integer (F i).p (V i)
  let state := fun i => high (x i) (A i) (b i+1)
  refine FieldE.change (bank.fold t (v.add (Bound.lit _ 1)) state ?_ ?_) ?_
  · exact FieldE.change bank.zero (fun _ => by simp [state,high])
  · intro κ f r w j hj lt cur
    let T := bank.lift w
    have idx := (t.over w).sub (hj.add (NatE.lit f 1))
    have q := (h.lift w).integer T.p (fun i => (F (r i)).prime.pos) idx
    exact FieldE.change (T.add (T.mul cur (FieldE.over y w)) (T.intCast q))
      (fun i => (high_step _ _ (lt i)).symm)
  intro i
  simp only [state,A,high,Nat.sub_self,zero_add,Entry.evaluate]

end ECDLP.Tate.Uniform
