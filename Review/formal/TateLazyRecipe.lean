import Review.formal.RecipeBuild

/-!
# Evaluating the signed clearing recipe without building the tree
An algebra sees bounded terminal recipes and the seven evaluated children
of a join. The search is the original deterministic support split, with
no need to save a recursive expression as data.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice
variable {I : Type} [DecidableEq I] {C : Type}

/-- The result type is independent of the lattice label. -/
structure Algebra (I C : Type) [DecidableEq I] where
  eval : ∀ {v : I → Int} {k : Nat}, Ready v k → C
  join : C → C → C → C → C → C → C → C
  comp : ∀ {p q r : I → Int} {k : Nat}
    (x : Ready p k) (y : Ready q k) (z : Ready r k)
    (u : Ready (p+q) k) (v : Ready (p+r) k) (w : Ready (q+r) k)
    (t : Ready (q-r) k)
    (h₁ : Small (p+(q-r))) (h₂ : Small (p-(q-r))) (h₃ : Small (p+r))
    (h₄ : Small (p-r)) (h₅ : Small q) (h),
    eval (k:=k+1) ⟨Recipe.triple x.val y.val z.val u.val v.val w.val t.val h₁ h₂ h₃ h₄ h₅,h⟩ =
      join (eval x) (eval y) (eval z) (eval u) (eval v) (eval w) (eval t)

namespace Algebra
variable (a : Algebra I C)

theorem transport {k : Nat} {v w : I → Int} (e : v=w) (r : Ready v k) :
    a.eval (v:=w) (e ▸ r)=a.eval r := by subst w; rfl

variable [Fintype I] (pick : Picker I)

def run (k : Nat) (v : I → Int) : C :=
  if h₀ : (support v).Nonempty then
    let i := (pick _ h₀).val
    if h₁ : ((support v).erase i).Nonempty then
      let j := (pick _ h₁).val
      let q := signBasis i (v i)
      let r := signBasis j (v j)
      let p := v-q-r
      if p=0 then
        a.eval (pad (signTwo i j (Finset.mem_erase.mp (pick _ h₁).property).1.symm (v i) (v j))
          (by omega : 2≤k+2))
      else
        match k with
        | 0 => a.eval (k:=2) ⟨.zero, by simp [Recipe.depth]⟩
        | k+1 =>
          let go := fun u => run k u
          a.join (go p) (go q) (go r) (go (p+q)) (go (p+r)) (go (q+r)) (go (q-r))
    else
      a.eval (pad (signOne i (v i)) (by omega : 1≤k+2))
  else
    a.eval (k:=k+2) ⟨.zero,by simp [Recipe.depth]⟩
termination_by k

theorem correct (k : Nat) (v : I → Int) (h : Signed v) (lim : (support v).card≤k) :
    a.run pick k v=a.eval (signedRecipe pick k v h lim) := by
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [run,signedRecipe]
    by_cases h₀ : (support v).Nonempty
    · simp only [dite_eq_left h₀]
      let i := (pick _ h₀).val
      by_cases h₁ : ((support v).erase i).Nonempty
      · rw [dite_eq_left h₁,dite_eq_left h₁]
        let j := (pick _ h₁).val
        let q := signBasis i (v i)
        let r := signBasis j (v j)
        let p := v-q-r
        by_cases z : p=0
        · rw [ite_eq_left z,dite_eq_left z]
          rw [transport]
        rw [ite_eq_right z,dite_eq_right z]
        cases k with
        | zero => exact False.elim ((Finset.card_pos.mpr h₀).not_ge lim)
        | succ k =>
          dsimp only
          rw [transport,comp]
          congr 1 <;> exact ih _ (Nat.lt_succ_self k) _ _ _
      rw [dite_eq_right h₁,dite_eq_right h₁]
      rw [transport]
    simp only [dite_eq_right h₀]
    rw [transport]

end Algebra
end ECDLP.Tate.Schedule.Lazy
