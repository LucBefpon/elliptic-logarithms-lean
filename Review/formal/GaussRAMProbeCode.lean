import Review.formal.GaussRAMRotation

/-!
# Encoding the coordinate-search stack
All non-lattice fields are paths of length at most the current dimension
or the search depth. No determinant or matrix grows during a search.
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

open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open ECDLP.Gauss (Frame SVP.basis)
variable {d D : ι → ℕ} {S : ∀ i, State (n i)}

open ECDLP.Gauss (Move)
open ECDLP.Gauss.ProbeStack
open DLog.FastMatrix (integerDet integerDet_eq)
variable {F : ∀ i, Frame (Fin (d i))} {L : ∀ i, Path (d i)} {t B : ι → ℕ}

open ECDLP.Gauss.Stack (Encoders Sizes Handlers)
namespace ProbeCode

def queryData {d : ℕ} (q : Query d) := Data.pair (.n q.1) (gaussFrameData q.2)
def scanData {d : ℕ} (x : Scan d) :=
  Data.pair (queryData x.1) (.pair (pathData x.2.1) (optionData pathData x.2.2))
def saveData {d : ℕ} (k : Save d) :=
  Data.pair (queryData k.1) (.pair (finData k.2.1) (pathData k.2.2))
def code {d : ℕ} : Encoders (Job d) (Save d) (Reply d) :=
  ⟨tagged queryData scanData,saveData,optionData pathData⟩

def pathSize (d t : ℕ) := t+2+vectorSize t (d+2)+1
def querySize (d t b : ℕ) := t+2+frameSize d b+1
def fields (d t b : ℕ) :=
  querySize d t b + pathSize d d + pathSize d t + d + 10

theorem poly_fields (p : Poly s d) (q : Poly s t) (r : Poly s b) :
    Poly s (fun i => fields (d i) (t i) (b i)) := by
  have := poly_frameSize p r
  unfold fields querySize pathSize vectorSize
  psize

section
variable {d t b : ℕ}

theorem path_size {l : Path d} (h : l.length ≤ t) :
    (pathData l).size ≤ pathSize d t :=
  Nat.add_le_add_right (Nat.add_le_add ((abs_bits _).trans (Nat.add_le_add_right h _))
    (typedList_bound h (fun i _ => (abs_bits _).trans (Nat.add_le_add_right i.isLt.le _)))) 1

theorem query_size {q : Query d} (h : request t (2^b) q) :
    (queryData q).size ≤ querySize d t b :=
  Nat.add_le_add_right (Nat.add_le_add ((abs_bits _).trans (Nat.add_le_add_right h.1 _))
    (frame_size h.2)) 1

theorem reply_size {r : Reply d} (h : short t r) :
    (optionData pathData r).size ≤ pathSize d t + 3 := by
  cases r with
  | none => change 2 ≤ _; omega
  | some l =>
    change (pathData l).size + 2 + 1 ≤ _
    have := path_size (h _ rfl)
    omega

theorem sizes (d t b : ℕ) : Sizes (guard d t (2^b)) code (fields d t b) := by
  constructor
  · intro x h
    cases x with
    | inl q =>
      change 2 + (queryData q).size + 1 ≤ _
      have := query_size (q:=q) (t:=t) (b:=b) h
      unfold fields
      omega
    | inr x =>
      change request t (2^b) x.1 ∧ x.2.1.length ≤ d ∧ short t x.2.2 at h
      change 2+((queryData x.1).size+((pathData x.2.1).size+
        (optionData pathData x.2.2).size+1)+1)+1 ≤ _
      have := query_size h.1
      have := path_size h.2.1
      have := reply_size h.2.2
      unfold fields
      omega
  · intro k h
    change request t (2^b) k.1 ∧ k.2.2.length ≤ d at h
    change (queryData k.1).size+((Data.n k.2.1.val).size+(pathData k.2.2).size+1)+1 ≤ _
    have := query_size h.1
    have := path_size h.2
    have := (abs_bits _).trans (Nat.add_le_add_right k.2.1.isLt.le 2)
    unfold fields
    omega
  · intro r h
    exact (reply_size (t:=t) (r:=r) h).trans (by unfold fields; omega)
end

end ProbeCode
end ECDLP.RAM
