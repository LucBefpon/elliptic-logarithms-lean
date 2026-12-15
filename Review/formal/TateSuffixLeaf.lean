import Review.formal.TateSuffixAdvance

/-!
# Eliminating signed leaf syntax from the suffix program
Negating an entire signed vector preserves both homogeneous coordinates,
including the represented denominators. A mixed pair is orientation-sensitive.
-/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Schedule.Lazy ECDLP.Clear
variable {I K : Type} [DecidableEq I] [CommRing K]
    (E : Key I → K) (i j : I) (ne : i ≠ j)

def basic := collect ((Stream.ready E).single i)
def direct := collect ((Stream.ready E).pair i j ne)
def mixed := plus E (basic E i) (basic E j) (direct E i j ne)

theorem empty_formula : empty E = ((((0:ℕ):K),((1:ℕ):K)),(((1:ℕ):K),((1:ℕ):K))) := by
  unfold empty Schedule.Lazy.scalar leaf
  dsimp only
  rw [Budget.ReadyAt.recipe]
  rfl

theorem evalSingle {k : ℕ} (h : (Recipe.single i).depth ≤ k) :
    actual E (.single i) k h = basic E i := by
  unfold actual leaf
  dsimp only
  rw [Budget.ReadyAt.recipe]
  rfl

theorem evalPair {k : ℕ} (h : (Recipe.pair i j ne).depth ≤ k) :
    actual E (.pair i j ne) k h = direct E i j ne := by
  unfold actual leaf
  dsimp only
  rw [Budget.ReadyAt.recipe]
  rfl

theorem evalNeg {v : I → ℤ} (a : Recipe I v) {k : ℕ}
    (h : a.neg.depth ≤ k) (g : a.depth ≤ k) :
    actual E a.neg k h = actual E a k g := by
  unfold actual leaf
  dsimp only
  rw [Budget.ReadyAt.recipe]
  rfl

theorem mpr {v w : I → ℤ} {k : ℕ} {eq : Ready v k = Ready w k}
    (p : v=w) (u : Ready w k) :
    (scalar E).eval (v:=v) (Eq.mpr eq u) = (scalar E).eval u := by subst w; rfl

theorem single_formula (z : ℤ) : single E i z = basic E i := by
  unfold single signOne signBasis
  split <;> dsimp only [id]
  · refine (mpr E ?_ _).trans ?_
    · simp [*]
    exact evalSingle E i _
  refine (mpr E ?_ _).trans ?_
  · simp [*]
  exact (evalNeg E (.single i) (k:=1) (by simp [Recipe.depth]) (by simp [Recipe.depth])).trans
    (evalSingle E i _)

theorem cast {v w : I → ℤ} {k : ℕ} (eq : v=w) (t : Ready v k) :
    (scalar E).eval (v:=w) (eq ▸ t) = (scalar E).eval t := by subst w; rfl

theorem actual_mpr {v w : I → ℤ} {k l : ℕ} {eq : Ready v k = Ready w k}
    (p : v=w) (u : Ready w k) (h : (Eq.mpr eq u).val.depth ≤ l) :
    actual E (Eq.mpr eq u).val l h = (scalar E).eval u := by
  subst w
  exact actual_eq E u.val _ _

theorem evalMixed : (scalar E).eval (mixedPair i j ne) = mixed E i j ne := by
  unfold mixedPair
  dsimp only
  refine (actual_plus E _ _ _ _ _ (by simp [Recipe.depth]) (by simp [Recipe.depth])
    (by refine Nat.le_trans ?_ (show 0 ≤ 2-1 from by decide); exact (fun t : Ready (basis i - -basis j) 0 => t.property) _)).trans ?_
  erw [evalSingle,evalNeg E (.single j) _ (by simp [Recipe.depth]),evalSingle]
  unfold mixed
  apply congrArg (plus E _ _)
  refine (actual_mpr E (sub_neg_eq_add ..) _ _).trans ?_
  exact evalPair E i j ne _

theorem pair_formula (s t : ℤ) :
    pair E i j ne s t =
      if s=1 then
        (if t=1 then direct E i j ne else mixed E i j ne)
      else
        (if t=1 then mixed E j i ne.symm else direct E i j ne) := by
  unfold pair signTwo signBasis
  split <;> split <;> dsimp only [id] <;> refine (mpr E ?_ _).trans ?_ <;>
    try (solve | simp [*])
  all_goals refine (mpr E ?_ _).trans ?_ <;> try (solve | simp [*])
  · exact evalPair E i j ne _
  · exact evalMixed E i j ne
  · refine (mpr E ?_ _).trans ?_
    · exact add_comm ..
    exact evalMixed E j i ne.symm
  refine (mpr E ?_ _).trans ?_
  · exact (neg_add ..).symm
  exact (evalNeg E (.pair i j ne) (k:=2) (by simp [Recipe.depth]) (by simp [Recipe.depth])).trans
    (evalPair E i j ne _)
end ECDLP.Tate.Suffix
