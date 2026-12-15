import Review.formal.GaussRAMFuel

/-!
# Dense exact changes of basis and signed nearest-integer corrections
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

variable {T : ∀ i, ZMat (n i)} {x : ι → ℤ} {z : ∀ i, Fin (n i) → ℤ}

theorem RatE.round (t : RatE e δ) : IntE e (fun i => _root_.round (δ i)) :=
  (t.add (RatE.lit e (1/2))).floor.congr (fun _ => (round_eq _).symm)

theorem QMatE.change (v : QMatE e G) (w : ZMatE e T) (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => DLog.GramMatrix.change (G i) (T i)) := by
  have z : QMatE e (fun i => liftQ (T i)) := w.toQ h h p p
  have y := QMatE.mul (z.transpose h h p p) v h h h p p p
  exact MatE.congr (y.mul z h h h p p p) (fun _ => by
    simp only [DLog.GramMatrix.change,tabulate_eq,liftQ])

theorem QMatE.coefficients {G : ∀ i, QMat (n i+1)} (v : QMatE e G) (h : NatE e n)
    (p : Poly e.s n) : QVecE e (fun i => (DLog.RationalLLL.coefficients (G i)).get) := by
  apply VecE.generate h p
  intro κ f ρ y j s
  let t := v.lift y
  have z := NatE.lit f 0
  apply RatE.congr (RatE.div
    (t.get (fun _ => 0) (fun i => (j i).succ) z s.next) (t.get (fun _ => 0) (fun _ => 0) z z))
  intro i
  rw [DLog.RationalLLL.coefficients,DLog.FastMatrix.get_ofFn]

theorem ZMatE.corrections {c : ∀ i, Vector ℚ (n i)} (v : ZMatE e T)
    (w : QVecE e (fun i => (c i).get)) (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => (DLog.RationalLLL.corrections (c i) (T i)).get) := by
  apply VecE.generate h p
  intro κ f ρ y j s
  have a := h.lift y
  have b := y.poly p
  have m := ZVecE.toQ ((v.lift y).colAt a b j s) a b
  apply IntE.congr (QVecE.dot (w.lift y) m a b).round.neg
  intro i
  rw [DLog.RationalLLL.corrections_apply]
  rfl

theorem vecData_cons {n : ℕ} (c : α → Data) (a : α) (v : Fin n → α) :
    vectorData c (Matrix.vecCons a v) = .pair (c a) (vectorData c v) := by
  simp only [vectorData,table,List.ofFn_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,pack_cons]

theorem ZVecE.cons (v : ZVecE e z) (b : IntE e x) :
    ZVecE e (fun i => Matrix.vecCons (x i) (z i)) :=
  (b.pair v).congr fun _ => (vecData_cons _ _ _).symm

def border {n : ℕ} (M : ZMat n) (c : Fin n → ℤ) : ZMat (n+1) :=
  Matrix.of (Matrix.vecCons (Matrix.vecCons 1 c) fun i => Matrix.vecCons 0 (M i))

theorem borderData {n : ℕ} (M : ZMat n) (c : Fin n → ℤ) :
    matrixData encI (border M c) = .pair (vectorData encI (Matrix.vecCons 1 c))
      (table fun j => vectorData encI (Matrix.vecCons 0 (M j))) := by
  unfold matrixData
  exact vecData_cons _ _ _

theorem ZMatE.border (v : ZMatE e T) (w : ZVecE e z) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => RAM.border (T i) (z i)) := by
  have t := tab_over h
  have m := (v.lift t).rowAt (fun i => i.2) (tab_index h)
  have y := Build.tabulate h p (fun i j => vectorData encI (Matrix.vecCons 0 (T i j)))
    (ZVecE.cons m (IntE.lit _ 0))
  exact ((w.cons (IntE.lit _ 1)).pair y).congr (fun _ => (borderData _ _).symm)

theorem ZMatE.onTail (v : ZMatE e T) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => DLog.Kannan.onTail (T i)) := by
  apply MatE.congr (v.border (ZVecE.zeroVector h p) h p)
  intro i
  ext j k
  cases j using Fin.cases <;> rfl

theorem ZMatE.extend {c : ∀ i, Vector ℤ (n i)} (v : ZMatE e T)
    (w : ZVecE e (fun i => (c i).get)) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => DLog.RationalLLL.extend (c i) (T i)) :=
  v.border w h p

end ECDLP.RAM
