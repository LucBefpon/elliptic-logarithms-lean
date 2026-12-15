import Review.formal.GaussRAMProbeCode

/-!
# A first-order implementation of the two stages of coordinate probes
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

variable {test : ∀ i, Frame (Fin (d i)) → Bool}

def TestE (e : Env ι) {d : ι → ℕ} (test : ∀ i, Frame (Fin (d i)) → Bool) :=
  ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
    ∀ G : ∀ j, Frame (Fin (d (ρ j))), GaussFrameE f G →
      BoolE f (fun j => test (ρ j) (G j))

theorem start {q : ∀ i, Query (d i)} (v : Build e (fun i => queryData (q i)))
    (h : NatE e d) (p : Poly e.s d) (u : BoolE e (fun i => test i (q i).2)) :
    Build e (fun i => code.action (begin (test i) (q i))) := by
  have z := NatE.lit e 0
  have n : NatE e (fun i => (q i).1) := v.fst
  have y := doneE (fun i => code (d:=d i)) (fun _ => some []) ((PathE.nil e d).pair z)
  have r := doneE (fun i => code (d:=d i)) (fun _ => none) z
  have g := jumpE (fun i => code (d:=d i))
    (fun i => .inr (((q i).1-1,(q i).2),List.finRange (d i),none))
    (z.next.pair (((n.sub z.next).pair v.snd).pair ((PathE.full h p).pair z)))
  have b : BoolE e (fun i => decide (test i (q i).2 = true)) :=
    u.congr fun _ => by simp
  apply (Build.ite _ b y (Build.ite _ (n.eq z) r g)).congr
  intro i
  simp only [begin]
  split
  · rfl
  · split <;> rfl

theorem siblings {x : ∀ i, Scan (d i)} (v : Build e (fun i => scanData (x i)))
    (h : NatE e d) (p : Poly e.s d) :
    Build e (fun i => code.action (scan (x i))) := by
  have q : Build e (fun i => queryData (x i).1) := v.fst
  have l : PathE e (fun i => (x i).2.1) := v.snd.fst
  have r : GaussOptionE e (fun _ => pathData) (fun i => (x i).2.2) := v.snd.snd
  apply r.cases
  · intro κ f ρ t u
    have w : PathE f (fun i => (x (ρ i)).2.1) := Build.lift l t
    apply w.cases
    · intro μ g σ _ m
      apply (doneE (fun i => code (d:=d (ρ (σ i)))) (fun _ => none) (NatE.lit g 0)).congr
      intro i
      simp [ECDLP.Gauss.ProbeStack.scan,u,m]
    · intro μ g σ a i l v b j
      have o := t.trans a
      have z : GaussFrameE e (fun k => (x k).1.2) := q.snd
      have c := (z.lift o).rotate (h.lift o) (o.poly p) i b
      have k := callE (fun i => code (d:=d (ρ (σ i))))
        (fun k => .inl ((x (ρ (σ k))).1.1,(x (ρ (σ k))).1.2.rotate (i k)))
        (fun k => ((x (ρ (σ k))).1,i k,l k))
        ((NatE.lit g 0).pair ((Build.lift q.fst o).pair c))
        ((Build.lift q o).pair (b.pair j))
      apply k.congr
      intro k
      simp [ECDLP.Gauss.ProbeStack.scan,u,v]
  · intro κ f ρ _ l a b
    apply (doneE (fun i => code (d:=d (ρ i))) (fun i => some (l i))
      (b.pair (NatE.lit f 0))).congr
    intro i
    simp [ECDLP.Gauss.ProbeStack.scan,a]

theorem handlers (h : NatE e d) (p : Poly e.s d) (w : TestE e test) (t B : ι → ℕ) :
    Handlers e (fun i => program (test i)) (fun i => guard (d i) (t i) (B i))
      (fun _ => code) := by
  constructor
  · intro κ f ρ y x _ v
    apply Build.sumCases x (fun _ => queryData) (fun _ => scanData) v
    · intro μ g σ z q b u
      have r := y.trans z
      have a := w r (fun i => (q i).2) u.snd
      exact (start u (h.lift r) (r.poly p) a).congr fun i => by rw [b]; rfl
    · intro μ g σ z m b u
      have r := y.trans z
      exact (siblings u (h.lift r) (r.poly p)).congr fun i => by rw [b]; rfl
  · intro κ f ρ _ k r _ _ v u
    have j : NatE f (fun i => (k i).2.1.val) := v.snd.fst
    have m : GaussOptionE f (fun _ => pathData) r := u
    have a : GaussOptionE f (fun _ => pathData) (fun i => (r i).map (List.cons (k i).2.1)) := by
      apply GaussOptionE.map m
      intro μ g σ z l b
      exact PathE.cons b (fun i => (k (σ i)).2.1) (j.lift z)
    exact (NatE.lit f 1).pair (v.fst.pair (v.snd.snd.pair a))

end ProbeCode
end ECDLP.RAM
