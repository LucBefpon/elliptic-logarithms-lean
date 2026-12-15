import Review.formal.GaussRAMJoin

/-!
# First-order encoding of recursive lattice-reduction requests

Control tags, ranks, counters and saved steps all appear in the
encoding. The decomposition gives one uniform handler for each tag.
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


abbrev Start := Σ n, QMat n

structure Level where
  n : ℕ
  G : QMat (n+3)
  x : Step (n+3)

abbrev Counted := Level × ℕ
abbrev Request := Start ⊕ Counted ⊕ Counted ⊕ Level ⊕ Reply

def startData (s : Start) := Data.pair (.n s.1) (matrixData encQ s.2)
def levelData (s : Level) :=
  Data.pair (.n s.n) (.pair (matrixData encQ s.G) (stepData s.x))
def countedData (s : Counted) := Data.pair (levelData s.1) (.n s.2)
def savedData (s : Suspended) :=
  Data.pair (levelData ⟨s.n,s.G,s.x⟩) (optionData Data.n s.remaining)

def requestData : Request → Data :=
  tagged startData (tagged countedData (tagged countedData (tagged levelData replyData)))

def fields : Job → Request
  | .begin n G => .inl ⟨n,G⟩
  | .loop n G f x => .inr (.inl (⟨n,G,x⟩,f))
  | .test n G f x => .inr (.inr (.inl (⟨n,G,x⟩,f)))
  | .last n G x => .inr (.inr (.inr (.inl ⟨n,G,x⟩)))
  | .answer y => .inr (.inr (.inr (.inr y)))

def request : Request → Job
  | .inl u => .begin u.1 u.2
  | .inr (.inl t) => .loop t.1.n t.1.G t.2 t.1.x
  | .inr (.inr (.inl t)) => .test t.1.n t.1.G t.2 t.1.x
  | .inr (.inr (.inr (.inl s))) => .last s.n s.G s.x
  | .inr (.inr (.inr (.inr y))) => .answer y

theorem request_fields (x : Job) : request (fields x) = x := by cases x <;> rfl

def code : Encoders Job Suspended Reply := ⟨requestData ∘ fields,savedData,replyData⟩

def Implements (e : Env ι) {A : Type} (c : A → Data) (P : ι → A → Prop) (Y : ι → A → Data) :=
  ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ → ∀ a : κ → A,
    (∀ j, P (ρ j) (a j)) → Build f (fun j => c (a j)) → Build f (fun j => Y (ρ j) (a j))

theorem Implements.sum {A B : Type} {c : A → Data} {d : B → Data}
    {P : ι → A ⊕ B → Prop} {Y : ι → A ⊕ B → Data}
    (l : Implements e c (fun i a => P i (.inl a)) (fun i a => Y i (.inl a)))
    (r : Implements e d (fun i b => P i (.inr b)) (fun i b => Y i (.inr b))) :
    Implements e (tagged c d) P Y := by
  intro κ f ρ z a w v
  apply Build.sumCases a (fun _ => c) (fun _ => d) v
  · intro μ g σ t x q b
    have h (j : μ) : P (ρ (σ j)) (.inl (x j)) := by rw [←q j]; exact w _
    exact (l (z.trans t) x h b).congr (fun j => by rw [q])
  · intro μ g σ t x q b
    have h (j : μ) : P (ρ (σ j)) (.inr (x j)) := by rw [←q j]; exact w _
    exact (r (z.trans t) x h b).congr (fun j => by rw [q])

abbrev LevelE (e : Env ι) (x : ι → Level) := Build e (fun i => levelData (x i))
abbrev CountedE (e : Env ι) (x : ι → Counted) := Build e (fun i => countedData (x i))
abbrev JobE (e : Env ι) (x : ι → Job) := Build e (fun i => code.active (x i))
abbrev ActionE (e : Env ι) (x : ι → Action Job Suspended Reply) :=
  Build e (fun i => code.action (x i))

theorem LevelE.rank {x : ι → Level} (u : LevelE e x) : NatE e (fun i => (x i).n) := u.fst

theorem LevelE.gram {x : ι → Level} (u : LevelE e x) : QMatE e (fun i => (x i).G) :=
  u.snd.fst

theorem LevelE.step {x : ι → Level} (u : LevelE e x) : StepE e (fun i => (x i).x) :=
  u.snd.snd

theorem CountedE.level {x : ι → Counted} (u : CountedE e x) : LevelE e (fun i => (x i).1) := u.fst

theorem CountedE.count {x : ι → Counted} (u : CountedE e x) : NatE e (fun i => (x i).2) := u.snd

variable {G : ∀ i, QMat (n i+3)} {x : ∀ i, Step (n i+3)}

theorem beginE {G : ∀ i, QMat (n i)} (h : NatE e n) (v : QMatE e G) :
    JobE e (fun i => .begin (n i) (G i)) :=
  (NatE.lit e 0).pair (h.pair v)

theorem loopE (h : NatE e n) (v : QMatE e G) (w : StepE e x) (t : NatE e b) :
    JobE e (fun i => .loop (n i) (G i) (b i) (x i)) :=
  (NatE.lit e 1).pair ((NatE.lit e 0).pair ((h.pair (v.pair w)).pair t))

theorem testE (h : NatE e n) (v : QMatE e G) (w : StepE e x) (t : NatE e b) :
    JobE e (fun i => .test (n i) (G i) (b i) (x i)) :=
  (NatE.lit e 1).pair ((NatE.lit e 1).pair ((NatE.lit e 0).pair ((h.pair (v.pair w)).pair t)))

theorem lastE (h : NatE e n) (v : QMatE e G) (w : StepE e x) :
    JobE e (fun i => .last (n i) (G i) (x i)) :=
  (NatE.lit e 1).pair ((NatE.lit e 1).pair ((NatE.lit e 1).pair
    ((NatE.lit e 0).pair (h.pair (v.pair w)))))

theorem answerE {x : ∀ i, Step (n i)} (h : NatE e n) (v : StepE e x) :
    JobE e (fun i => .answer ⟨n i,x i⟩) :=
  (NatE.lit e 1).pair ((NatE.lit e 1).pair ((NatE.lit e 1).pair
    ((NatE.lit e 1).pair (h.pair v))))

theorem askE {r : ι → Option ℕ} (h : NatE e n) (p : Poly e.s n)
    (v : QMatE e G) (w : StepE e x) (t : GaussOptionE e (fun _ => Data.n) r) :
    ActionE e (fun i => ask (G i) (x i) (r i)) :=
  callE (fun _ => code) (fun i => .begin (n i+2) (child (G i) (x i)))
    (fun i => ⟨n i,G i,x i,r i⟩) (beginE h.next.next (w.child v h p))
    ((h.pair (v.pair w)).pair t)

end KernelCode
end ECDLP.RAM
