import Review.formal.GaussRAMSearchHandler
import Review.formal.GaussKernelClock

/-!
# A fixed program for exact shortest-vector search under a visit bound

The external bound caps the number of visits. The program has no
access to the actual count. While an interval can be very long, the
stored counter and all live coefficient lists have polynomial length.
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

open DLog.GramShortest (first normSq vector consider bounds search)
open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.RationalGeometry (inverse)
open ECDLP.Gauss.Stack

open ECDLP.Gauss.Quotient.Recursion.SearchStack

theorem QMatE.searchSeed (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    Build e (fun i => SearchCode.code.active (initial (G i))) :=
  (NatE.lit e 0).pair (((v.squares h p).pair ((v.radius h p).pair (CoeffE.nil e))).pair
    (CoeffE.ofFn (ZVecE.first h p) h))

theorem QMatE.search {G : ∀ i, QMat (n i+1)}
    (v : QMatE e G) (h : NatE e (fun i => n i + 1)) (p : Poly e.s (fun i => n i + 1))
    (r : ∀ i, DLog.GramMatrix.Valid (G i)) (m : NatE e b) (t : Subexp e.s b)
    (cap : ∀ i, DLog.QuasiNodes.nodes (G i) ≤ b i) :
    ZVecE e (fun i => DLog.GramShortest.search (G i)) := by
  obtain ⟨a,u,d,g,w⟩ := v.window h p r
  have handlers := SearchCode.handlers v h p w
  have fuel := (NatE.lit e 4).mul m
  have time := (Bound.lit e.s.exp 4).mul t
  let y := fun i => (fullReport (G i)).best
  have run := fun i => (within (w i)).up (Nat.mul_le_mul_left 4 (cap i)) le_rfl
  have o : CoeffE e y := handlers.run (x:=fun i => initial (G i)) (y:=y)
    (v.searchSeed h p) fuel time p (SearchCode.field_poly p d g) (fun i => SearchCode.sizes (w i)) run
  have eq : ∀ i, (y i).length = n i+1 := fun i => Incumbent.length (run i).result
  exact VecE.congr (o.vec eq) (fun i => (w i).traversal.1)

open ECDLP.Gauss.Quotient.Recursion.KernelStack

theorem NatE.quota (h : NatE e N) (p : Poly e.s N) :
    NatE e (fun i => KernelStack.quota (N i)) :=
  ((NatE.lit e 32).mul h.next).pow h p

theorem quota_time (p : SmallDim s N) : Subexp s (fun i => quota (N i)) :=
  Poly.raise ((Bound.lit s.poly 32).mul (p.poly.add (Bound.lit _ 1))) p

theorem NatE.kernelClock (h : NatE e N) (p : Poly e.s N) :
    NatE e (fun i => KernelStack.clock (N i)) :=
  (h.quota p).mul (((NatE.lit e 3).mul (((NatE.lit e 4).mul h).add
    (NatE.lit e 4))).add (NatE.lit e 5))

theorem kernelClock_time (p : SmallDim s N) : Subexp s (fun i => KernelStack.clock (N i)) := by
  have w : Poly s (fun i => jobs (N i)) := by
    have := p.poly
    unfold jobs rounds
    psize
  exact (quota_time p).mul w.time

end ECDLP.RAM
