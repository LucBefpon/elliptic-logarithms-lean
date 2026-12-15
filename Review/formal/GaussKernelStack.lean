import Review.formal.GaussSearchStack
import Review.formal.GaussMetered

/-!
# A first-order stack program for recursion in Kannan reduction

Active records and continuations are finite tagged data, with rank
paired with each Gram matrix or integral table. Local calls use
rational operations, LLL, primitive completion, or a separate clocked
enumeration. Neither program nor its continuations contain an oracle
for a smaller-rank reduction.
-/

namespace ECDLP.Gauss.Quotient.Recursion.KernelStack
open ECDLP.Gauss.Stack
open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.GramMatrix (change)
open DLog.GramShortest (first search)
open DLog.Kannan (Step save reduce project onTail tailStep improve save_matrix)
open DLog.RationalLLL (lll gauss sizeReduce)
open DLog.ReductionSpec (shorten loopWork lastWork cost)
open scoped Matrix
variable {n N a e k B D f u : ℕ}


structure Reply where
  rank : ℕ
  step : Step rank

def Reply.atRank (r : Reply) (n : ℕ) : Step n :=
  if h : r.rank = n then h ▸ r.step else save 1 false

theorem atRank_mk (x : Step n) : (Reply.mk n x).atRank n = x := by simp [Reply.atRank]

structure Suspended where
  n : ℕ
  G : QMat (n+3)
  x : Step (n+3)
  remaining : Option ℕ

inductive Job where
  | begin (n : ℕ) (G : QMat n)
  | loop (n : ℕ) (G : QMat (n+3)) (f : ℕ) (x : Step (n+3))
  | test (n : ℕ) (G : QMat (n+3)) (f : ℕ) (x : Step (n+3))
  | last (n : ℕ) (G : QMat (n+3)) (x : Step (n+3))
  | answer (y : Reply)

def child (G : QMat (n+3)) (x : Step (n+3)) := project (change G x.matrix)

def ask (G : QMat (n+3)) (x : Step (n+3)) (t : Option ℕ) : Action Job Suspended Reply :=
  .call (.begin (n+2) (child G x)) ⟨n,G,x,t⟩

def restart (G : QMat (n+3)) (x : Step (n+3)) (z : Fin (n+3) → ℤ) : Step (n+3) :=
  let M := tabulate (x.matrix * DLog.PrimitiveColumn.extend z)
  save (M * lll (change G M)) x.finished

def enter : Job → Action Job Suspended Reply
  | .begin 0 _ => .done ⟨0,save 1 true⟩
  | .begin 1 _ => .done ⟨1,save 1 true⟩
  | .begin 2 G => .done ⟨2,save (gauss G) true⟩
  | .begin (n+3) G => .jump (.loop n G (4*(n+3)+4) (save (lll G) true))
  | .loop n G 0 x => .jump (.last n G {x with finished := false})
  | .loop _ G (f+1) x => ask G x (some f)
  | .test n G f x =>
    let H := change G x.matrix
    if 3*H 0 0 ≤ 4*H 1 1 then .jump (.last n G x) else .jump (.loop n G f (shorten G x))
  | .last n G x =>
    let z := search (change G x.matrix)
    if z = first (n+3) then .done ⟨n+3,x⟩ else ask G (restart G x z) none
  | .answer y => .done y

def finishTail (G : QMat (n+3)) (x : Step (n+3)) (y : Step (n+2)) : Step (n+3) :=
  let M := tabulate (x.matrix * onTail y.matrix)
  save (M * sizeReduce (change G M)) (x.finished && y.finished)

def resume (s : Suspended) (y : Reply) : Job :=
  let z := finishTail s.G s.x (y.atRank (s.n+2))
  match s.remaining with
  | none => .answer ⟨s.n+3,z⟩
  | some f => .test s.n s.G f z

def program : Program Job Suspended Reply := ⟨enter,resume⟩

def quota (N : ℕ) := (32*(N+1))^N
def rounds (N : ℕ) := 4*N+4
def jobs (N : ℕ) := 3*rounds N+5

structure GoodReply (N k : ℕ) (r : Reply) : Prop where
  rank : r.rank ≤ N
  unit : IsUnit r.step.matrix
  small : ZLimit r.step.matrix (2^k)

structure Stored (N B D : ℕ) (s : Suspended) : Prop where
  call : Call s.G N B D
  held : Held s.G N B s.x
  count : s.remaining.getD 0 ≤ rounds N

def active (N B D k : ℕ) : Job → Prop
  | .begin _ G => Call G N B D
  | .loop _ G f x => Call G N B D ∧ Held G N B x ∧ f ≤ rounds N
  | .test _ G f x => Call G N B D ∧ Held G N B x ∧ f ≤ rounds N
  | .last _ G x => Call G N B D ∧ Held G N B x ∧
      DLog.QuasiNodes.nodes (change G x.matrix) ≤ quota N
  | .answer y => GoodReply N k y

def guard (N B D k : ℕ) : Guard Job Suspended Reply :=
  ⟨active N B D k,Stored N B D,GoodReply N k⟩

def answer (G : QMat n) : Reply := ⟨n,reduce n G⟩

def ready (N B D k n : ℕ) :=
  ∀ G : QMat n, Call G N B D →
    Within program (guard N B D k) (.begin n G) (answer G) (cost n G*jobs N) n

def replyBits (N a e : ℕ) := baseBits N (capBits N a) (maxDenBits N a e)

theorem reply_good {G : QMat n} (h : Call G N B D) (v : Fits B a) (w : Fits D e) :
    GoodReply N (replyBits N a e) (answer G) :=
  ⟨h.rank,SVP.basis_unit h.valid,(h.window v w).matrix
    ((h.turn (SVP.basis_unit h.valid) h.output).window v w).gram⟩

theorem resume_call (G : QMat (n+3)) (x : Step (n+3)) (f : ℕ) :
    program.resume ⟨n,G,x,some f⟩ (answer (child G x)) =
      .test n G f (tailStep (reduce (n+2)) G x) := by
  simp only [program,resume,answer,atRank_mk]
  rfl

theorem resume_last (G : QMat (n+3)) (x : Step (n+3)) :
    program.resume ⟨n,G,x,none⟩ (answer (child G x)) =
      .answer ⟨n+3,tailStep (reduce (n+2)) G x⟩ := by
  simp only [program,resume,answer,atRank_mk]
  rfl

end ECDLP.Gauss.Quotient.Recursion.KernelStack
