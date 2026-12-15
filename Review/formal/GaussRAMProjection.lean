import Review.formal.GaussRAMChain

/-!
# Reusable bottom-up folds on a projection chain
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.RationalLLL (sweep firstViolation potential coefficients corrections readTable read_store
  iterate fuel denominator)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.Kannan (project)
variable {δ : ι → ℚ}


theorem QMatE.projectFold (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) (F : ι → ∀ m, QMat m → Data)
    (w : Poly e.s b)
    (l : ∀ i m (H : QMat m), Chain (G i) m H → (F i m H).size ≤ b i)
    (seed : Build e (fun i => F i 0 (Projected.atRank (G i) 0)))
    (step : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ (m : κ → ℕ) (A : ∀ j, QMat (m j+1)), NatE f m → Poly f.s m →
      QMatE f A → Build f (fun j => F (ρ j) (m j) (DLog.Kannan.project (A j))) →
        Build f (fun j => F (ρ j) (m j+1) (A j))) :
    Build e (fun i => F i (n i) (G i)) := by
  let x := fun i k => F i k (Projected.atRank (G i) k)
  have q : ShortStates e n x := (poly_pull w row).down
    (fun j => l _ _ _ (Projected.chain _ (col_lt j).le))
  have t := visit_over h q
  have s := visit_index h q
  have g := QMatE.atRank (v.lift t) (h.lift t) (t.poly p) (fun _ => r _) s.next (fun j => col_lt j)
  have y : Build (visit h q)
      (fun j => F j.1 (col j) (DLog.Kannan.project (Projected.atRank (G j.1) (col j+1)))) := by
    apply (visit_state h q).congr
    intro j
    change F j.1 (col j) (Projected.atRank (G j.1) (col j)) = _
    exact congrArg (F j.1 (col j)) (Projected.descent (G j.1) (col_lt j))
  have d := step t col _ s ((t.poly p).down (fun j => (col_lt j).le)) g y
  exact (Build.fold h p.time x seed q d).congr fun _ => by simp only [x,Projected.top]

def potentialWidth (n a u : ℕ) := blockDenBits n a u*(n*(n+1))+a*(n*n)

theorem poly_potential (p : Poly s n) (v : Poly s a) (w : Poly s u) :
    Poly s (fun i => potentialWidth (n i) (a i) (u i)) := by
  have := poly_minor p v w
  unfold potentialWidth blockDenBits
  psize

theorem QMatE.potential (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) : RatE e (fun i => DLog.RationalLLL.potential (G i)) := by
  obtain ⟨a,u,y,z,w⟩ := v.window h p r
  have b := poly_potential p y z
  apply v.projectFold h p r (fun _ _ H => encQ (DLog.RationalLLL.potential H))
    (poly_rationalSize b b)
  · intro i m H g
    have d := Binary.potential_size (g.window (w i))
    exact encQ_digit (Digit.of_size ⟨d.2,d.1⟩)
  · exact RatE.lit e 1
  · intro κ f ρ t m A j q g d
    have x : RatE f (fun i => A i 0 0) :=
      g.get (fun _ => 0) (fun _ => 0) (NatE.lit _ 0) (NatE.lit _ 0)
    have l : RatE f (fun i => DLog.RationalLLL.potential (DLog.Kannan.project (A i))) := d
    apply RatE.congr ((x.pow j.next (q.add (Bound.lit _ 1))).mul l)
    intro i
    rw [DLog.RationalLLL.potential,tabulate_eq,project_is]

end ECDLP.RAM
