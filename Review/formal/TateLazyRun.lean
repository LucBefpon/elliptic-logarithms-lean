import Review.formal.TateLazyCharge

/-!
# A local costed evaluator for all signed labels
The recursive procedure tabulates the current argument before selecting
its children. For invalid labels it still terminates within the same
fuel allowance. All active labels in clearing are signed.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {K I : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]
    [Fintype I] (E : Key I → K) (enum : Transfer.Enumeration I) (pick : Picker I)
    {t : Nat} (ht : 1≤t) (s : Nat)

def level (k : Nat) (v : I → Int) (go : (I → Int) → Four K)
    (run : ∀ l, k=l+1 → ∀ w, Costed (Fintype.card I) t s l (go w)) :
    Costed (Fintype.card I) t s k ((scalar E).step pick k go v) := by
  rw [Algebra.step]
  by_cases h₀ : (support v).Nonempty
  · rw [dite_eq_left h₀]
    let i := (pick _ h₀).val
    by_cases h₁ : ((support v).erase i).Nonempty
    · rw [dite_eq_left h₁]
      let j := (pick _ h₁).val
      let q := signBasis i (v i)
      let r := signBasis j (v j)
      let p := v-q-r
      by_cases z : p=0
      · rw [ite_eq_left z]
        exact Costed.bottom E ht s _ k (signTwo i j
          (Finset.mem_erase.mp (pick _ h₁).property).1.symm (v i) (v j)) (by decide) (by omega)
      rw [ite_eq_right z]
      cases k with
      | zero =>
        exact Costed.bottom E ht s _ 0 (a:=0) (l:=0) ⟨.zero,by simp [Recipe.depth]⟩
          (by decide) (by decide)
      | succ k =>
        let e := run k rfl
        exact Costed.join ht (e p) (e q) (e r) (e (p+q)) (e (p+r)) (e (q+r)) (e (q-r))
    rw [dite_eq_right h₁]
    exact Costed.bottom E ht s _ k (signOne i (v i)) (by decide) (by omega)
  rw [dite_eq_right h₀]
  exact Costed.bottom E ht s _ k (a:=0) (l:=0) ⟨.zero,by simp [Recipe.depth]⟩
    (by decide) (by omega)

def run (k : Nat) (v : I → Int) :
    Costed (Fintype.card I) t s k ((scalar E).direct enum pick k v) := by
  cases k with
  | zero =>
    rw [Algebra.direct]
    exact level E pick ht s 0 (tab enum v) _ (by intro l e; omega)
  | succ k =>
    rw [Algebra.direct]
    refine level E pick ht s (k+1) (tab enum v) _ ?_
    intro l e w
    have eq : l=k := by omega
    subst l
    exact run k w
termination_by k

def signed (z : I → Fin 3) :
    Costed (Fintype.card I) t s (Fintype.card I)
      (leaf E (signedRecipe pick _ _ (signed_decode z) (Finset.card_le_univ _))) :=
  Costed.cast ((Algebra.direct_eq _ _ _ _ _).trans
    (Algebra.correct (scalar E) pick _ _ (signed_decode z) (Finset.card_le_univ _)))
    (run E enum pick ht s _ (decode z))

theorem signed_eq (z : I → Fin 3) :
    (signed E enum pick ht s z).val.1.1=
      Stream.node E (signedRecipe pick _ _ (signed_decode z) (Finset.card_le_univ _)) :=
  congrArg (fun v => v.1.1) (signed E enum pick ht s z).exact

end ECDLP.Tate.Schedule.Lazy
