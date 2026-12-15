import Review.formal.GaussDotCharge

/-!
# Matrix products and congruences in the binary model

All entries use the priced rational inner product. Both output vectors
and intermediate tables are materialized. The cost bounds sum column
charges over the entire table. This also bounds the scalar workspace
even if every local computation's scratch were retained.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}


abbrev Table (n m : ℕ) := Vector (Vector (Charge ℚ) m) n

@[noinline] def tab {n m : ℕ} (F : Fin n → Fin m → Charge ℚ) : Table n m :=
  Vector.ofFn fun i => Vector.ofFn (F i)

def read (T : Table n m) : QCols n m := Matrix.of fun i j => ((T.get i).get j).out
def columns (T : Table n m) := ∑ i, ∑ j, ((T.get i).get j).columns

theorem tab_value (F : Fin n → Fin m → Charge ℚ) (i : Fin n) (j : Fin m) :
    read (tab F) i j = (F i j).out := by simp [read,tab]

theorem tab_price (F : Fin n → Fin m → Charge ℚ) (hn : n ≤ N) (hm : m ≤ N)
    (f : ∀ i j, (F i j).columns ≤ k) : columns (tab F) ≤ N*(N*k) := by
  simp only [columns,tab,DLog.FastMatrix.get_ofFn]
  exact sum_le hn fun i => sum_le hm (f i)

def Fields (X : QCols n m) (a e : ℕ) := ∀ i j, Digit (X i j) a e

theorem Fields.transpose {X : QCols n m} (h : Fields X a e) : Fields Xᵀ a e :=
  fun i j => h j i

theorem Fields.integer {X : Columns n m} (h : ZLimit X (2^b)) : Fields (liftQ X) b 0 :=
  fun i j => Digit.int (h i j)

theorem Fields.product {X : QCols n m} {Y : QCols m p} (h : Fields X a e) (g : Fields Y b f)
    (r : m ≤ N) : Fields (X*Y) (a+b+N) ((e+f)*N) :=
  fun i j => Digit.total _ r (fun l => (h i l).mul (g l j))

def matrix (k : ℕ) (X : QCols n m) (Y : QCols m p) : Table n p :=
  tab fun i j => inner k (X i) (Y.col j) (List.finRange m)

def matrixCap (N k : ℕ) := N*(N*dotCap N k)

theorem matrix_spec {X : QCols n m} {Y : QCols m p} (h : Fields X a e) (g : Fields Y b f)
    (hn : n ≤ N) (hm : m ≤ N) (hp : p ≤ N) (v : dotWidth N a e b f ≤ k) :
    read (matrix k X Y) = X*Y ∧ columns (matrix k X Y) ≤ matrixCap N k := by
  have r (i : Fin n) (j : Fin p) := filled (h i) (G:=Y.col j) (fun l => g l j) hm v
  constructor
  · ext i j
    rw [matrix,tab_value]
    exact (r i j).1
  · exact tab_price _ hn hp (fun i j => (r i j).2)

def turnWidth (N a e b : ℕ) :=
  max (dotWidth N b 0 a e) (dotWidth N (b+a+N) ((0+e)*N) b 0)

def turn (k : ℕ) (G : QMat n) (M : DLog.Realization.ZMat n) : Table n n × ℕ :=
  let x := matrix k (liftQ M)ᵀ G
  let y := matrix k (read x) (liftQ M)
  (y,columns x+columns y)

theorem turn_spec {G : QMat n} {M : DLog.Realization.ZMat n} (h : Range G N a e)
    (u : ZLimit M (2^b)) (p : turnWidth N a e b ≤ k) :
    read (turn k G M).1 = DLog.GramMatrix.change G M ∧
    (turn k G M).2 ≤ matrixCap N k + matrixCap N k := by
  have g : Fields G a e := h.digit
  have m := Fields.integer u
  have r := h.rank
  obtain ⟨x,t⟩ := matrix_spec m.transpose g r r r ((le_max_left _ _).trans p)
  obtain ⟨y,s⟩ := matrix_spec (m.transpose.product g r) m r r r ((le_max_right _ _).trans p)
  simp only [turn,x,y,DLog.GramMatrix.change,DLog.FastMatrix.tabulate_eq]
  exact ⟨rfl,Nat.add_le_add t s⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
