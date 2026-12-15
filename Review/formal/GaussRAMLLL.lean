import Review.formal.GaussRAMRunning

/-!
# Uniform deterministic rational LLL, size reduction and two-column Gauss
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


theorem ZMatE.swapCols {T : ∀ i, ZMat (n i)} (v : ZMatE e T) (h : NatE e n) (p : Poly e.s n)
    (j k : ∀ i, Fin (n i)) (q : NatE e (fun i => (j i).val)) (t : NatE e (fun i => (k i).val)) :
    ZMatE e (fun i => (T i).submatrix id (Equiv.swap (j i) (k i))) := by
  apply MatE.generate h h p p
  intro κ f ρ w r c y z
  exact (v.lift w).get r (fun i => Equiv.swap (j (ρ i)) (k (ρ i)) (c i)) y
    (NatE.swap (i:=fun i => j (ρ i)) (j:=fun i => k (ρ i)) (k:=c) (q.lift w) (t.lift w) z)

namespace Running

theorem ready {T : ∀ i, ZMat (n i)} (v : QMatE e G) (w : ZMatE e T)
    (h : NatE e n) (p : Poly e.s n) (r : ∀ i, Valid (G i)) (q : RatE e δ) :
    Build e (fun i => code (advance (δ i) (some (G i),T i))) := by
  have y := v.sweep h p r q
  have b : ZMatE e (fun i => readTable (sweep (δ i) (G i)).cols) := y.fst
  have c : ViolationE e (fun i => (sweep (δ i) (G i)).violation) := y.snd
  apply GaussOptionE.cases c
  · intro κ f ρ t j
    have l := w.mul b h h h p p p
    apply ((NatE.lit f 0).pair (l.lift t)).congr
    intro i
    simp only [advance,j]
    rfl
  · intro κ f ρ t a j k
    have n₀ := h.lift t
    have p₀ := t.poly p
    have s := ZMatE.swapCols (b.lift t) n₀ p₀ (fun i => (a i).1)
      (fun i => (a i).2) k.fst k.snd
    have l := QMatE.change (v.lift t) s n₀ p₀
    have m := ZMatE.mul (w.lift t) s n₀ n₀ n₀ p₀ p₀ p₀
    apply ((l.pair (NatE.lit f 0)).pair m).congr
    intro i
    simp only [advance,j,swapped,tabulate_eq]
    rfl

theorem advanceE {x : ∀ i, State (n i)}
    (h : NatE e n) (p : Poly e.s n) (q : RatE e δ)
    (v : Build e (fun i => code (x i))) (g : ∀ i A, (x i).1 = some A → Valid A) :
    Build e (fun i => code (advance (δ i) (x i))) := by
  have c : GaussOptionE e (A:=fun i => QMat (n i)) (fun _ => matrixData encQ)
      (fun i => (x i).1) := v.fst
  have d : ZMatE e (fun i => (x i).2) := v.snd
  apply GaussOptionE.cases c
  · intro κ f ρ t j
    exact (v.lift t).congr fun _ => by simp only [advance,j]
  · intro κ f ρ t A j k
    apply (ready (G:=A) k (d.lift t) (h.lift t) (t.poly p)
      (fun i => g _ _ (j i)) (q.lift t)).congr
    intro i
    rw [show x (ρ i) = (some (A i),(x (ρ i)).2) from Prod.ext (j i) rfl]

end Running

theorem QMatE.run (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (r : ∀ i, Valid (G i))
    (q : RatE e δ) : ZMatE e (fun i => readTable (DLog.RationalLLL.run (δ i) (G i))) := by
  obtain ⟨a,u,y,z,w⟩ := v.window h p r
  let clock := fun i => DLog.RationalLLL.fuel (G i)
  have f : NatE e clock := v.fuel h p r
  have t : Poly e.s clock := v.poly_fuel h p r
  let x := fun i k => Running.code (Running.atTime (δ i) (G i) k)
  have b (j : Rows clock) := (Running.live (δ j.1) (w j.1) j.2.isLt.le).fields (w j.1) j.2.isLt.le
  have l : ShortStates e clock x :=
    (poly_pull (Running.field_poly p y z) row).down (fun j => (b j).1)
  have seed : Build e (fun i => x i 0) := (v.pair (NatE.lit e 0)).pair (ZMatE.one h p)
  have g := current_over l
  have m := Running.advanceE (e:=current l) (n:=fun j => n j.1) (δ:=fun j => δ j.1)
    (x:=fun j => Running.atTime (δ j.1) (G j.1) (col j))
    (h.lift g) (g.poly p) (q.lift g) (current_state l) (fun j => (b j).2)
  have step : Build (current l) (fun j => x (row j) (col j+1)) := by
    apply m.congr
    intro j
    simp only [x,Running.atTime,Function.iterate_succ_apply']
    rfl
  have out := Build.loop f t.time x seed l step
  have d : ZMatE e (fun i => (Running.atTime (δ i) (G i) (clock i)).2) := out.snd
  apply MatE.congr d
  intro i
  simp only [Running.atTime,Running.same,clock,DLog.RationalLLL.run,tabulate_eq]

theorem QMatE.lll (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) : ZMatE e (fun i => DLog.RationalLLL.lll (G i)) :=
  v.run h p r (RatE.lit _ (3/4))

theorem QMatE.gauss {G : ι → QMat 2} (v : QMatE e G)
    (r : ∀ i, Valid (G i)) : ZMatE e (fun i => DLog.RationalLLL.gauss (G i)) :=
  v.run (NatE.lit _ 2) (Bound.lit _ 2) r (RatE.lit _ 1)

end ECDLP.RAM
