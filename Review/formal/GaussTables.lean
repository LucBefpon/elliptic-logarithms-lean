import Review.formal.GaussDivisions

/-!
# Table-valued implementation of the outer construction

In Lean, a matrix is a function of two indices. A compiler can eta-expand
a definition returning a matrix, and the definition may then recompute its
body on every entry lookup. The workers here return vectors or structures.
In particular the reduction step is bound before taking its matrix field.
The equalities below hold for all inputs, without positivity assumptions.
-/

namespace ECDLP.Gauss.Quotient.Table
open Matrix
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail reduce)
open DLog.FastMatrix (tabulate_eq integerDet integerAdjugate)
open scoped Matrix

variable {n d : ℕ}

abbrev Block (n d : ℕ) := Vector (Vector ℤ d) n

@[noinline] def save (X : Columns n d) : Block n d :=
  Vector.ofFn fun i => Vector.ofFn (X i)

def read (B : Block n d) : Columns n d :=
  Matrix.of fun i j => (B.get i).get j

@[simp] theorem read_save (X : Columns n d) : read (save X) = X := by
  ext i j
  simp [read,save]

@[noinline] def partner (s : State (n+1)) : Block n n :=
  let row := Vector.ofFn s.row
  let u := save (DLog.PrimitiveColumn.extend row.get)
  let d := integerDet (read u)
  let v := save (integerAdjugate (read u))
  save ((d • read v)ᵀ)

theorem read_partner (s : State (n+1)) : read (partner s) = s.adjust := by
  have h : (Vector.ofFn s.row).get = s.row := by funext i; simp
  simp only [partner,h,read_save,State.adjust,unitInv,tabulate_eq]

@[noinline] def prepare (s : State (n+2)) : Block (n+2) (n+2) :=
  let step := reduce (n+2) s.G
  let u := partner (s.turn step.matrix)
  save (step.matrix * onTail (read u))

theorem read_prepare (s : State (n+2)) : read (prepare s) = s.prepare := by
  simp only [prepare,read_save,read_partner,State.prepare,SVP.basis,tabulate_eq]

@[noinline] def build : (d : ℕ) → State (rank d) → Block (rank d) d
  | 0,_ => save 0
  | d+1,s =>
    let u := prepare s
    let t := s.turn (read u)
    let child := build d t.child
    let v := save (complete t.G (read child))
    save (read u * read v)

theorem read_build (d : ℕ) (s : State (rank d)) : read (build d s) = Quotient.build d s := by
  induction d with
  | zero => exact read_save _
  | succ d ih =>
    change State (rank d+2) at s
    rw [build_succ]
    change read (save (read (prepare s) * read (save (complete (s.turn (read (prepare s))).G
      (read (build d (s.turn (read (prepare s))).child)))))) = _
    rw [read_save,read_save,ih,read_prepare]
    rfl

end ECDLP.Gauss.Quotient.Table

namespace ECDLP.Gauss.Quotient.Ambient
open DLog.RationalGeometry (QMat QV)
variable {d : ℕ}

@[noinline] def cachedFrame (w : QV d) (M : QMat d) : Frame (Fin d) :=
  let result := Table.build d (start w M)
  extract (Table.read result)

theorem cachedFrame_eq (w : QV d) (M : QMat d) : cachedFrame w M = frame w M := by
  rw [cachedFrame,Table.read_build,frame]

end ECDLP.Gauss.Quotient.Ambient
