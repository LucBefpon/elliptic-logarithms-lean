import Review.formal.GroupRAMPeel

/-! First-order programs for projection addresses and their local answers. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters Peel

def frameData {i : Problem} (x : Frame i.W.Point) :=
  Data.pair (.n x.n) (.pair (Extension.point x.P) (Extension.point x.Q))

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : ι → Problem} {u : κ → ι}
    {x : ∀ i, Frame (r i).W.Point} {k : ι → ℕ}

abbrev FrameE (e : Env ι) (r : ι → Problem) (x : ∀ i, Frame (r i).W.Point) :=
  Build e (fun j => frameData (i:=r j) (x j))

namespace FrameE

theorem lift (a : FrameE e r x) (g : Over e d u) :
    FrameE d (fun j => r (u j)) (fun j => x (u j)) := Build.lift a g

theorem modulus (a : FrameE e r x) : NatE e (fun i => (x i).n) := a.fst

theorem first (a : FrameE e r x) :
    InstancePoint e r (fun i => (x i).P) := a.snd.fst

theorem second (a : FrameE e r x) :
    InstancePoint e r (fun i => (x i).Q) := a.snd.snd

theorem make {n : ι → ℕ} {P Q : ∀ i, (r i).W.Point} (h : NatE e n)
    (p : InstancePoint e r P) (q : InstancePoint e r Q) :
    FrameE e r (fun i => ⟨n i,P i,Q i⟩) := h.pair (p.pair q)

variable (w : Over Problem.env e r)
include w

theorem size (x : ∀ i, Frame (r i).W.Point) (h : ∀ i, (x i).n ≤ 2^(r i).bits) :
    Poly e.s (fun i => (frameData (i:=r i) (x i)).size) :=
  polyPair (polyNat w.length h)
    (polyPair (w.bank.pointRoom (W:=fun i => (r i).W) (fun i => (x i).P))
      (w.bank.pointRoom (W:=fun i => (r i).W) (fun i => (x i).Q)))

theorem scan (a : FrameE e r x) :
    OptionE e (fun i => smallDivisor (x i).n (r i).bound) :=
  a.modulus.divisor w.boundCode w.boundTime

theorem step (a : FrameE e r x) (h : NatE e k) (p : Poly e.s k) :
    FrameE e r (fun i => Peel.step (r i).bound (k i) (x i)) := by
  have z := a.scan w
  have l := z.get
  obtain ⟨low,next⟩ := l.strip h p.time a.modulus
  have scale := l.pow low (p.down (fun i => (Strip.bounds ..).1))
  have yes := FrameE.make next (w.bank.pointMul w.curve scale a.first)
    (w.bank.pointMul w.curve scale a.second)
  refine (Build.ite _ z.isNone a yes).congr ?_
  intro i
  dsimp only [Peel.step,Peel.selected]
  split <;> rfl

theorem component (a : FrameE e r x) (h : NatE e k) (p : Poly e.s k) :
    AnswerE e (fun i => localAnswer (r i).bound (k i) (x i)) := by
  have l := (a.scan w).get
  have low := w.boundTime.down (g:=fun i => selected (r i).bound (x i).n)
    (fun _ => selected_le ..)
  have digits := w.bank.scanDigit w.curve l low
  obtain ⟨exp,next⟩ := l.strip h p.time a.modulus
  exact w.bank.component w.curve digits l exp (p.down fun i => (Strip.bounds ..).1)
    (w.bank.pointMul w.curve next a.first) (w.bank.pointMul w.curve next a.second)

theorem address (a : FrameE e r x)
    (v : ∀ i, Valid (r i).F.p (r i).bits (r i).bound (r i).bits (x i))
    (h : NatE e k) (le : ∀ i, k i ≤ (r i).bits) :
    FrameE e r (fun i => walk (r i).bound (r i).bits (x i) (k i)) := by
  let f := fun i => walk (r i).bound (r i).bits (x i)
  refine Build.steps h (w.length.time.down le) (fun i j => frameData (i:=r i) (f i j)) a ?_ ?_
  · intro κ d u g j lt
    exact size (w.trans g) (fun z => f (u z) (j z))
      (fun z => ((v (u z)).index ((lt z).le.trans (le (u z)))).size)
  · intro κ d u g j hj _ old
    have prev : FrameE d (fun z => r (u z)) (fun z => f (u z) (j z)) := old
    have l := w.trans g
    exact prev.step l (l.size.sub hj) (l.length.down fun _ => Nat.sub_le ..)

end FrameE
end ECDLP.RAM

