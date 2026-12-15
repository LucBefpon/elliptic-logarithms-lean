import Review.formal.GaussRAMKernelCode

/-!
# Uniform bit bounds for active calls, suspended continuations and results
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

open DLog.Kannan (Step save save_matrix onTail project reduce onTail_unit)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.GramShortest (first search)
open DLog.ReductionSpec (shorten)
open DLog.GramMatrix (onPrefix onPrefix_eq)
open ECDLP.Gauss.Stack
open ECDLP.Gauss.Quotient.Recursion.KernelStack
variable {B D : ι → ℕ}

namespace KernelCode


def gramSize (N a u : ℕ) :=
  matrixSize N N (rationalSize (capBits N a) (maxDenBits N a u))

def stepSize (N a u : ℕ) :=
  matrixSize N N (signedSize (replyBits N a u))+4

def levelSize (N a u : ℕ) :=
  N+2+(gramSize N a u + stepSize N a u + 1)+1

def fieldSize (N a u : ℕ) := levelSize N a u + rounds N + 24

theorem field_poly (p : Poly s N) (y : Poly s a) (z : Poly s u) :
    Poly s (fun i => fieldSize (N i) (a i) (u i)) := by
  have r : Poly s (fun i => capBits (N i) (a i)) := by
    unfold capBits coreBits axisBits
    psize
  have t : Poly s (fun i => maxDenBits (N i) (a i) (u i)) := by
    unfold maxDenBits factorBits
    psize
  have l : Poly s (fun i => replyBits (N i) (a i) (u i)) := by
    unfold replyBits baseBits coefficientBits Recursion.inverseBits cofactorBits
    psize
  have q := poly_matrixSize p p (poly_rationalSize r t)
  have b := poly_matrixSize p p (poly_signedSize l)
  unfold fieldSize levelSize stepSize gramSize rounds
  psize

section
variable {n N B D a u : ℕ} {G : QMat n} {x : Step n}

theorem step_small (h : n ≤ N) (p : ZLimit x.matrix (2^(replyBits N a u))) :
    (stepData x).size ≤ stepSize N a u := by
  have g := zLimit_size h p
  have l := abs_bits x.finished.toNat
  have t : x.finished.toNat ≤ 1 := by cases x.finished <;> decide
  simp only [stepData,Data.size_pair,stepSize]
  omega

theorem gram_small (h : Call G N B D) (p : Fits B a) (q : Fits D u) :
    (matrixData encQ G).size ≤ gramSize N a u := range_size (h.window p q).range

theorem level_small {x : Level} (h : Call x.G N B D) (p : Fits B a) (q : Fits D u)
    (t : Held x.G N B x.x) : (levelData x).size ≤ levelSize N a u := by
  have r := (h.window p q).matrix ((t.changed h).window p q).gram
  have w : x.n ≤ N := (Nat.le_add_right _ 3).trans h.rank
  exact Nat.add_le_add_right (Nat.add_le_add ((abs_bits _).trans (Nat.add_le_add_right w 2))
    (Nat.add_le_add_right (Nat.add_le_add (gram_small h p q) (step_small h.rank r)) 1)) 1

theorem count_small {x : Counted} (h : Call x.1.G N B D) (p : Fits B a) (q : Fits D u)
    (t : Held x.1.G N B x.1.x) (l : x.2 ≤ rounds N) :
    (countedData x).size ≤ levelSize N a u+(rounds N+2)+1 :=
  Nat.add_le_add_right (Nat.add_le_add (level_small (x:=x.1) h p q t)
    ((abs_bits _).trans (Nat.add_le_add_right l 2))) 1

theorem reply_small {r : Reply} (h : GoodReply N (replyBits N a u) r) :
    (replyData r).size ≤ levelSize N a u := by
  have g := step_small (x:=r.step) h.rank h.small
  have y := (abs_bits _).trans (Nat.add_le_add_right h.rank 2)
  simp only [levelSize,replyData,Data.size_pair]
  omega

theorem sizes (N : ℕ) (p : Fits B a) (q : Fits D u) :
    Sizes (KernelStack.guard N B D (replyBits N a u)) code (fieldSize N a u) := by
  unfold fieldSize
  constructor
  · intro r v
    cases r with
    | begin n G =>
      change Call G N B D at v
      have b := gram_small v p q
      have l := (abs_bits _).trans (Nat.add_le_add_right v.rank 2)
      change 2+((Data.n n).size+(matrixData encQ G).size+1)+1 ≤ _
      unfold levelSize
      omega
    | loop n G k x =>
      change Call G N B D ∧ Held G N B x ∧ k ≤ rounds N at v
      have b := count_small (x:=(⟨n,G,x⟩,k)) v.1 p q v.2.1 v.2.2
      change 2+(2+(countedData (⟨n,G,x⟩,k)).size+1)+1 ≤ _
      omega
    | test n G k x =>
      change Call G N B D ∧ Held G N B x ∧ k ≤ rounds N at v
      have b := count_small (x:=(⟨n,G,x⟩,k)) v.1 p q v.2.1 v.2.2
      change 2+(2+(2+(countedData (⟨n,G,x⟩,k)).size+1)+1)+1 ≤ _
      omega
    | last n G x =>
      change Call G N B D ∧ Held G N B x ∧ _ at v
      have b := level_small (x:=⟨n,G,x⟩) v.1 p q v.2.1
      change 2+(2+(2+(2+(levelData ⟨n,G,x⟩).size+1)+1)+1)+1 ≤ _
      omega
    | answer r =>
      have b := reply_small (r:=r) (a:=a) (u:=u) (N:=N) v
      change 2+(2+(2+(2+(replyData r).size+1)+1)+1)+1 ≤ _
      omega
  · intro s v
    change Stored N B D s at v
    have b := level_small (x:=⟨s.n,s.G,s.x⟩) v.call p q v.held
    have r : (optionData Data.n s.remaining).size ≤ rounds N+5 := by
      have g := v.count
      cases he : s.remaining with
      | none => change 2 ≤ _; omega
      | some k =>
        rw [he] at g
        change k ≤ rounds N at g
        exact Nat.add_le_add_right ((abs_bits k).trans (Nat.add_le_add_right g 2)) 3
    change (levelData ⟨s.n,s.G,s.x⟩).size+(optionData Data.n s.remaining).size+1 ≤ _
    omega
  · intro r v
    have b := reply_small (r:=r) (a:=a) (u:=u) (N:=N) v
    change (replyData r).size ≤ _
    omega

end
end KernelCode
end ECDLP.RAM
