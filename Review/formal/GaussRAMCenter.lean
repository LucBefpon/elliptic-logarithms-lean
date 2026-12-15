import Review.formal.GaussRAMDirect

/-!
# Uniform centers and squared lengths for arbitrary assigned suffixes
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


theorem QMatE.front (v : QMatE e G) (t : NatE e m) (p : Poly e.s m) (q : ∀ i, m i ≤ n i) :
    QMatE e (fun i => PrefixGram.front (G i) (q i)) := by
  apply MatE.generate t t p p
  intro κ f ρ y j k w z
  exact (v.lift y).get (fun i => Fin.castLE (q (ρ i)) (j i))
    (fun i => Fin.castLE (q (ρ i)) (k i)) w z

theorem QMatE.weight (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (j : ∀ i, Fin (n i)) (t : NatE e (fun i => (j i).val)) :
    RatE e (fun i => PrefixGram.weight (G i) (j i)) := by
  let m := fun i => n i - ((j i).val+1)
  have r : ∀ i, m i+1 ≤ n i := by intro i; dsimp only [m]; omega
  have u : NatE e m := h.sub t.next
  have z := QMatE.fastInverse (v.front u.next (p.down r) r) u.next (p.down r)
  exact RatE.inv (z.get (fun i => Fin.last (m i)) (fun i => Fin.last (m i)) u u)

theorem QMatE.squares (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    TypedListE e encQ (fun i => blockSq (G i)) := by
  have t : QVecE e (fun i => PrefixGram.weight (G i)) := by
    apply VecE.generate h p
    intro κ f ρ y j u
    exact QMatE.weight (v.lift y) (h.lift y) (y.poly p) j u
  exact t.toList.congr (fun i => congrArg (listData encQ) (PrefixGram.weights (G i)).symm)

theorem QMatE.rhs {x : ∀ i, Fin (l i) → ℤ}
    (v : QMatE e G) (z : ZVecE e x)
    (h : NatE e m) (p : Poly e.s m) (k : NatE e l) (q : Poly e.s l)
    (r : ∀ i, m i+l i=n i) :
    QVecE e (fun i => PrefixGram.rhs (G i) 0 (x i) (r i)) := by
  let T := fun i => (G i).submatrix (PrefixGram.leftIdx (r i)) (PrefixGram.rightIdx (r i))
  have w : QMatE e T := by
    apply MatE.generate h k p q
    intro κ f ρ y i j a b
    exact (v.lift y).get (fun t => PrefixGram.leftIdx (r (ρ t)) (i t))
      (fun t => PrefixGram.rightIdx (r (ρ t)) (j t)) a (NatE.add (h.lift y) b)
  apply VecE.congr (w.mulVec (z.toQ k q) h k p q)
  intro i
  funext j
  simp only [PrefixGram.rhs,Pi.zero_apply,zero_add]
  rfl

theorem QMatE.centerAt {x : ∀ i, Fin (l i) → ℤ}
    (v : QMatE e G) (z : ZVecE e x)
    (h : NatE e m) (p : Poly e.s m) (k : NatE e l) (q : Poly e.s l)
    (r : ∀ i, m i+1+l i=n i) :
    RatE e (fun i => PrefixGram.centerAt (G i) 0 (x i) (r i)) := by
  have t := p.add (Bound.lit _ 1)
  have y := v.front h.next t (fun i => (Nat.le_add_right _ _).trans_eq (r i))
  have b := (QMatE.fastInverse y h.next t).mulVec (v.rhs z h.next t k q r)
    h.next h.next t t
  exact RatE.neg (b.get (fun i => Fin.last (m i)) h)

theorem QMatE.center {z : ι → List ℤ}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (w : CoeffE e z) (r : ∀ i, (z i).length < n i) :
    RatE e (fun i => Recursion.center (G i) (z i)) := by
  let m := fun i => n i - ((z i).length + 1)
  have y : ∀ i, m i+1+(z i).length=n i := by
    intro i
    have := r i
    dsimp only [m]
    omega
  have s := w.vec (fun _ => rfl)
  have k := h.sub w.length.next
  apply (v.centerAt s k (p.down (fun _ => Nat.sub_le _ _)) w.length
    (p.down (fun i => (r i).le)) y).congr
  intro i
  rw [← PrefixGram.direct,ofFn_vector rfl]
  rfl

end ECDLP.RAM
