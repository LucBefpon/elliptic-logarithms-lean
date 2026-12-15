import Review.formal.GaussRAMSweep

/-!
# Constant control state for the sequence of LLL swaps

Upon the first pass without a violation the cumulative basis is
retained and the Gram matrix is discarded. Further ticks leave this
state unchanged. Each prefix before exit satisfies the same pass
invariant as the recursive implementation.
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

open DLog.RationalLLL (support sparseMul sparseChange sparseMul_int sparseChange_eq)
namespace Running


abbrev State (n : ℕ) := Option (QMat n) × ZMat n

section
variable {n k N a u : ℕ} {G H : QMat n} {δ : ℚ} {T : ZMat n}

def advance (δ : ℚ) (z : State n) : State n :=
  match z.1 with
  | none => z
  | some G =>
    let v := sweep δ G
    match v.violation with
    | none => (none,z.2 * readTable v.cols)
    | some (i,j) =>
      let S := swapped δ G i j
      (some (change G S),z.2*S)

def atTime (δ : ℚ) (G : QMat n) (k : ℕ) : State n := (advance δ)^[k] (some G,1)

theorem same (δ : ℚ) (G : QMat n) (T : ZMat n) (k : ℕ) :
    ((advance δ)^[k] (some G,T)).2 = readTable (iterate δ k G T) := by
  induction k generalizing G T with
  | zero => rw [iterate,read_store]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,advance,iterate]
    dsimp only
    match (sweep δ G).violation with
    | none =>
      dsimp only
      rw [Function.iterate_fixed (f:=advance δ) (by rfl) _,read_store,sparseMul_int]
    | some (i,j) =>
      dsimp only
      rw [ih,sparseChange_eq,tabulate_eq,sparseMul_int]
      simp only [swapped,tabulate_eq]

def Live (δ : ℚ) (G : QMat n) (k N a u : ℕ) (z : State n) : Prop :=
  match z.1 with
  | none => ZLimit z.2 (2^(runBits N a u))
  | some H => Pass δ G k H z.2

theorem live (δ : ℚ) (h : Window G N a u) (t : k ≤ fuel G) :
    Live δ G k N a u (atTime δ G k) := by
  induction k with
  | zero => exact Pass.start
  | succ k ih =>
    have r := ih (Nat.le_of_succ_le t)
    have eq : atTime δ G (k+1) = advance δ (atTime δ G k) :=
      Function.iterate_succ_apply' _ _ _
    rw [eq]
    cases w : atTime δ G k with
    | mk H T =>
      rw [w] at r
      cases H with
      | none => exact r
      | some H =>
        change Pass δ G k H T at r
        match v : (sweep δ H).violation with
        | none =>
          simp only [advance,v,Live]
          exact (r.bounds h (Nat.le_of_succ_le t)).updated
        | some (i,j) =>
          have y := r.next v
          rw [sparseChange_eq,tabulate_eq,sparseMul_int] at y
          simp only [advance,v,Live]
          exact y

def code (z : State n) := Data.pair (optionData (matrixData encQ) z.1) (matrixData encI z.2)

def fieldSize (N a u : ℕ) :=
  matrixSize N N (rationalSize (sweepBits N a u) u)+3+
    matrixSize N N (signedSize (runBits N a u))+1

theorem Live.fields {z : State n} (v : Live δ G k N a u z) (h : Window G N a u)
    (t : k ≤ fuel G) :
    (code z).size ≤ fieldSize N a u ∧ ∀ H, z.1 = some H → Valid H := by
  rcases z with ⟨_|H,T⟩
  · refine ⟨?_,fun _ q => by contradiction⟩
    have d := zLimit_size h.rank (show ZLimit T (2^(runBits N a u)) from v)
    change 2+(matrixData encI T).size+1 ≤ _
    unfold fieldSize
    omega
  · change Pass δ G k H T at v
    have b := v.bounds h t
    have z := zLimit_size h.rank b.cumulative
    refine ⟨Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (range_size b.input.range) 3) z) 1,?_⟩
    intro M r
    cases Option.some.inj r
    exact b.input.valid

end

theorem field_poly (p : Poly s n) (y : Poly s a) (z : Poly s u) :
    Poly s (fun i => fieldSize (n i) (a i) (u i)) := by
  have v : Poly s (fun i => sweepBits (n i) (a i) (u i)) := by
    have := p.pass y z
    unfold sweepBits
    psize
  have r : Poly s (fun i => runBits (n i) (a i) (u i)) := by
    unfold runBits coefficientBits Recursion.inverseBits cofactorBits
    psize
  have m := poly_matrixSize p p (poly_rationalSize v z)
  have l := poly_matrixSize p p (poly_signedSize r)
  unfold fieldSize
  psize

end Running
end ECDLP.RAM
