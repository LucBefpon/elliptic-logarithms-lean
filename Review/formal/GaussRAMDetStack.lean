import Review.formal.GaussRAMDispatch

/-!
# Stack implementation and bounds for Gaussian elimination

Each suspended record stores a signed nonzero pivot. Rows are
searched in order with the last acceptable row selected. This
differs from the earlier charged reference, but the determinant
identity applies to every such choice, including a zero column.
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

open ECDLP.Gauss.Stack
open DLog.Kannan (project)

namespace DetStack

abbrev Block := Σ n : ℕ, QMat n
abbrev Job := Block ⊕ ℚ

def test {n : ℕ} (G : QMat (n+1)) (j : Fin (n+1)) := decide (G j 0 ≠ 0)
def pivot {n : ℕ} (G : QMat (n+1)) := picked (test G)

def solve : ∀ n, QMat n → Action Job ℚ ℚ
  | 0,_ => .done 1
  | n+1,G =>
    let j := pivot G
    if G j 0 = 0 then .done 0
    else .call (.inl ⟨n,project (swapRows G j)⟩) (signed G j)

def program : Program Job ℚ ℚ :=
  ⟨Sum.elim (fun r => solve r.1 r.2) Action.done,fun p r => .inr (p*r)⟩

def blockData (z : Block) := Data.pair (.n z.1) (matrixData encQ z.2)
def code : Encoders Job ℚ ℚ := ⟨tagged blockData encQ,encQ,encQ⟩

def guard (n a u : ℕ) : Guard Job ℚ ℚ :=
  let b := minorBits n a u
  let v := blockDenBits n a u
  let k := determinantBits n b v
  ⟨Sum.elim (fun z => Range z.2 n b v) (fun x => Digit x k k),
    fun x => Digit x b v,fun x => Digit x k k⟩

theorem zero_column {n : ℕ} {G : QMat (n+1)} (h : G (pivot G) 0 = 0) : G.det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro j
  by_contra e
  have p : test G j := decide_eq_true e
  have f : test G (pivot G) := pick_hit p _ j.isLt
  exact of_decide_eq_true f h

theorem within {n m a u : ℕ} {H : QMat m} {G : QMat n} (h : Range H m a u)
    (v : Stage H n G) :
    Within program (guard m a u) (.inl ⟨n,G⟩) G.det (3*n+1) n := by
  induction n with
  | zero =>
    exact Within.done (v.bound h) (by rw [Matrix.det_fin_zero]; rfl) (v.bound h).det
  | succ n ih =>
    have w := v.bound h
    let j := pivot G
    by_cases p : G j 0 = 0
    · have z : program.enter (.inl ⟨n+1,G⟩) = .done G.det := by
        change solve _ G = _
        rw [solve,zero_column p,ite_eq_left p]
      exact (Within.done (p:=program) (g:=guard m a u) (a:=.inl ⟨n+1,G⟩) w z w.det).up (by omega) (Nat.zero_le _)
    · have z : program.enter (.inl ⟨n+1,G⟩) =
          .call (.inl ⟨n,project (swapRows G j)⟩) (signed G j) := by
        change solve _ G = _
        rw [solve,ite_eq_right p]
      have l : Stage H (n+1) (swapRows G j) := v.shuffle le_rfl _ _
      have t : swapRows G j 0 0 ≠ 0 := by simpa [swapRows] using p
      have child := ih (l.pivot t)
      have keep : (guard m a u).stored (signed G j) := by
        have g := (l.bound h).digit 0 0
        rw [signed]
        split
        · exact g
        · exact g.neg
      have y : program.resume (signed G j) (project (swapRows G j)).det = .inr G.det :=
        congrArg Sum.inr (signed_spec _ _ p)
      have ret : Within program (guard m a u)
          (program.resume (signed G j) (project (swapRows G j)).det) G.det 1 0 := by
        rw [y]
        exact Within.done w.det rfl w.det
      exact (Within.call w z keep child ret).up (by omega) (by omega)

def fieldSize (n a u : ℕ) :=
  let b := minorBits n a u
  let v := blockDenBits n a u
  let k := determinantBits n b v
  n+2+matrixSize n n (rationalSize b v)+rationalSize b v+rationalSize k k+6

theorem sizes (n a u : ℕ) : Sizes (guard n a u) code (fieldSize n a u) := by
  let b := minorBits n a u
  let v := blockDenBits n a u
  let k := determinantBits n b v
  have d (x : ℚ) (g : Digit x k k) : (encQ x).size+3 ≤ fieldSize n a u := by
    have t := encQ_digit g
    change _ ≤ n+2+matrixSize n n (rationalSize b v)+rationalSize b v+rationalSize k k+6
    omega
  constructor
  · rintro (⟨m,G⟩|x) g
    · change Range G n b v at g
      have t := range_size g
      have p := (Nat.log2_le_self m).trans g.rank
      change 2+(m.log2+1+1+(matrixData encQ G).size+1)+1 ≤
        n+2+matrixSize n n (rationalSize b v)+rationalSize b v+rationalSize k k+6
      omega
    · change 2+(encQ x).size+1 ≤ _
      have := d x g
      omega
  · intro x g
    change Digit x b v at g
    have := encQ_digit g
    change (encQ x).size ≤ n+2+matrixSize n n (rationalSize b v)+rationalSize b v+rationalSize k k+6
    omega
  · intro x g
    exact (Nat.le_add_right _ 3).trans (d x g)

theorem field_poly (p : Poly s n) (v : Poly s a) (w : Poly s u) :
    Poly s (fun i => fieldSize (n i) (a i) (u i)) := by
  have b := poly_minor p v w
  have k := poly_det p b (b.add w)
  have r := poly_rationalSize b (b.add w)
  have t := poly_matrixSize p p r
  have l := poly_rationalSize k k
  unfold fieldSize blockDenBits
  psize

end DetStack
end ECDLP.RAM
