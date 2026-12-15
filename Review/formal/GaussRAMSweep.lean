import Review.formal.GaussRAMViolation

/-!
# Uniform one-pass size reduction with an optional first swap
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


def sweepData {n : ℕ} (δ : ℚ) (G : QMat n) :=
  let r := sweep δ G
  Data.pair (matrixData encI (readTable r.cols)) (optionData violationPairData r.violation)

def sweepSize (N a u : ℕ) :=
  matrixSize N N (signedSize (sizeBits N a (blockDenBits N a u))) + (2*N+8)+1

theorem sweep_small {n N a u : ℕ} {G : QMat n} (q : Window G N a (blockDenBits N a u))
    (δ : ℚ) : (sweepData δ G).size ≤ sweepSize N a u := by
  apply Nat.add_le_add_right (Nat.add_le_add (zLimit_size q.rank (q.sweep_matrix δ)) _)
  cases (sweep δ G).violation with
  | none => change 2 ≤ 2*N+8; omega
  | some x =>
    have l := (abs_bits _).trans (Nat.add_le_add_right (x.1.isLt.le.trans q.rank) 2)
    have r := (abs_bits _).trans (Nat.add_le_add_right (x.2.isLt.le.trans q.rank) 2)
    change (Data.n x.1.val).size+(Data.n x.2.val).size+1+2+1 ≤ 2*N+8
    omega

theorem poly_sweepSize (p : Poly s n) (y : Poly s a) (z : Poly s u) :
    Poly s (fun i => sweepSize (n i) (a i) (u i)) := by
  have b : Poly s (fun i => sizeBits (n i) (a i) (blockDenBits (n i) (a i) (u i))) := by
    have := poly_minor p y z
    unfold sizeBits coefficientBits Recursion.inverseBits blockDenBits cofactorBits
    psize
  have := poly_matrixSize p p (poly_signedSize b)
  unfold sweepSize
  psize

theorem sweep_succ {G : ∀ i, QMat (n i+1)}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (b : RatE e δ)
    (w : Build e (fun i => sweepData (δ i) (project (G i)))) :
    Build e (fun i => sweepData (δ i) (G i)) := by
  let t := fun i => sweep (δ i) (project (G i))
  let M := fun i => readTable (t i).cols
  let c := fun i => corrections (coefficients (G i)) (M i)
  have l : ZMatE e M := w.fst
  have y : ViolationE e (fun i => (t i).violation) := w.snd
  have d : ZVecE e (fun i => (c i).get) :=
    l.corrections (c:=fun i => coefficients (G i)) (v.coefficients h p) h p
  have a := l.extend (c:=c) d h p
  have g := y.first (c:=c) b v d h p
  apply (a.pair g).congr
  intro i
  simp only [sweepData,sweep,tabulate_eq,project_is,read_store,t,c,M]

theorem QMatE.sweep (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) (b : RatE e δ) :
    Build e (fun i => sweepData (δ i) (G i)) := by
  obtain ⟨a,u,y,z,w⟩ := v.window h p r
  apply v.projectFold h p r (fun i _ M => sweepData (δ i) M) (poly_sweepSize p y z)
  · intro i m H g
    exact sweep_small (g.window (w i)) _
  · exact (NatE.lit e 0).pair (NatE.lit e 0)
  · intro κ f ρ t m A j q g l
    exact sweep_succ g j q (b.lift t) l

theorem QMatE.sizeReduce (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) : ZMatE e (fun i => DLog.RationalLLL.sizeReduce (G i)) := by
  have y : ZMatE e (fun i => readTable (DLog.RationalLLL.sweep (3/4) (G i)).cols) :=
    (v.sweep h p r (RatE.lit _ (3/4))).fst
  exact MatE.congr y (fun _ => by simp only [DLog.RationalLLL.sizeReduce,tabulate_eq])

end ECDLP.RAM
