import Review.formal.TateLazyPadding

/-!
# Eliminating the fuel parameter of a clearing formula
No field is required here. Even when an intermediate denominator is zero
the identity is between the same four ring elements.
-/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Schedule.Lazy ECDLP.Clear
variable {I K : Type} [DecidableEq I] [Fintype I] [CommRing K]
    (E : Key I → K) (pick : Picker I) {v : I → ℤ}

omit [Fintype I] in
theorem unpad {k l : ℕ} (u : Ready v k) (h : k ≤ l) :
    (scalar E).eval (pad u h) = (scalar E).eval u :=
  actual_eq E u.val _ _

def empty : Four K :=
  (scalar E).eval (k:=0) ⟨.zero,by simp [Recipe.depth]⟩

omit [Fintype I] in
theorem empty_eq (n : ℕ) :
    (scalar E).eval (k:=n) ⟨.zero,by simp [Recipe.depth]⟩ = empty E :=
  actual_eq E .zero _ _

theorem extend (k : ℕ) (h : Lattice.Signed v) (lim : (support v).card≤k) :
    (scalar E).run pick (k+1) v = (scalar E).run pick k v := by
  induction k generalizing v with
  | zero =>
    have no : ¬ (support v).Nonempty := fun t => (Finset.card_pos.mpr t).not_ge lim
    rw [Algebra.run,Algebra.run]
    simp only [dite_eq_right no,empty_eq]
  | succ k ih =>
    conv_lhs => rw [Algebra.run]
    conv_rhs => rw [Algebra.run]
    by_cases h₀ : (support v).Nonempty
    · simp only [dite_eq_left h₀]
      let i := (pick _ h₀).val
      by_cases h₁ : ((support v).erase i).Nonempty
      · rw [dite_eq_left h₁,dite_eq_left h₁]
        let j := (pick _ h₁).val
        let q := signBasis i (v i)
        let r := signBasis j (v j)
        let p := v - q - r
        by_cases z : p = 0
        · rw [ite_eq_left z,ite_eq_left z,unpad,unpad]
        rw [ite_eq_right z,ite_eq_right z]
        have hi := mem_support.mp (pick _ h₀).property
        have hj := Finset.mem_erase.mp (pick _ h₁).property
        obtain ⟨part,u,w⟩ := split_off h hi (mem_support.mp hj.2) hj.1.symm
        obtain ⟨ap,aq,ar,as',at',au,av⟩ := part.decrease h z u w
        have e (x : I → ℤ) (r : Before v x) : (scalar E).run pick (k+1) x =
            (scalar E).run pick k x := ih r.1 (Nat.le_of_lt_succ (r.2.trans_le lim))
        rw [e _ ap,e _ aq,e _ ar,e _ as',e _ at',e _ au,e _ av]
      rw [dite_eq_right h₁,dite_eq_right h₁,unpad,unpad]
    simp only [dite_eq_right h₀,empty_eq]

def value (v : I → ℤ) := (scalar E).run pick (Fintype.card I) v

theorem fuel (k : ℕ) (h : Lattice.Signed v) (lim : (support v).card ≤ k)
    (top : k ≤ Fintype.card I) :
    (scalar E).run pick k v = value E pick v := by
  unfold value
  generalize Fintype.card I = t at *
  induction t,top using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [extend E pick n h (lim.trans hn),ih]

theorem zero : value E pick 0 = empty E := by
  have no : ¬(support (0:I → ℤ)).Nonempty := by simp [support]
  rw [value,Algebra.run]
  simp only [dite_eq_right no,empty_eq]

end ECDLP.Tate.Suffix
