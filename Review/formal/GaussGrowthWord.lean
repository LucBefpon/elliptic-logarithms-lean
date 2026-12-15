import Review.formal.GaussGrowthFrame

/-!
# Polynomial binary exponents for the selected transformation

Packet input size and frame entry size may have distinct polynomials.
The bit bounds apply to every prefix, every reciprocal pivot, and the
result after unimodular reindexing.
-/

namespace ECDLP.Gauss.Growth

open ECDLP.Parameters

variable {ι : Type*}

open ECDLP.Gauss.Quotient
open ECDLP.Gauss.Quotient.Recursion
open ECDLP.Gauss.Quotient.Ambient

variable {s : Scale ι} {d b N a e : ι → ℕ}


local macro "poly_bound" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))


variable {u v : ι → ℕ}

theorem Poly.frame (p : Poly s d) (q : Poly s a) :
    Poly s (fun i => frameBits (d i) (a i)) := by
  unfold frameBits
  poly_bound

theorem Poly.moves (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => moveCount (d i) (b i)) := by
  unfold moveCount detBits
  poly_bound

theorem Poly.shear (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => shearBits (d i) (b i)) := by
  unfold shearBits detBits
  poly_bound

theorem Poly.tag (p : Poly s d) (q : Poly s a) :
    Poly s (fun i => QPacket.commonBits (d i) (a i)) := by
  unfold QPacket.commonBits QPacket.count
  poly_bound

theorem Poly.encoder (p : Poly s e) (q : Poly s b) (r : Poly s a) :
    Poly s (fun i => encodingBits (e i) (b i) (a i)) := by
  unfold encodingBits phaseBits planeBits scalarBits
  poly_bound

theorem Poly.graph (p : Poly s d) (q : Poly s a) (r : Poly s u) (w : Poly s N) :
    Poly s (fun i => graphBits (d i) (QPacket.commonBits (d i) (a i)) (1+a i) (u i) (N i)) := by
  have := p.tag q
  unfold graphBits detBits blockBits growthBits
  poly_bound

theorem Poly.prefix (p : Poly s d) (q : Poly s a) (r : Poly s u) (w : Poly s N) :
    Poly s (fun i => QPacket.prefixBits (d i) (a i) (u i) (N i)) := by
  unfold QPacket.prefixBits
  apply (p.tag q).encoder (p.graph q r w)
  unfold Quotient.centerBits centerGrowthBits
  poly_bound

theorem Poly.pivot (p : Poly s d) (q : Poly s a) (r : Poly s u) (w : Poly s N) :
    Poly s (fun i => QPacket.pivotBits (d i) (a i) (u i) (N i)) := by
  have := p.graph q r w
  unfold QPacket.pivotBits planeBits scalarBits
  poly_bound

theorem Poly.reindex (p : Poly s d) (t : Poly s b) (r : Poly s u) (w : Poly s N) :
    Poly s (fun i => reindexBits (d i) (b i) (u i) (N i)) := by
  unfold reindexBits cofactorBits wordBits growthBits
  poly_bound

theorem Poly.result (p : Poly s d) (q : Poly s a) (t : Poly s b) (r : Poly s u) (w : Poly s N) :
    Poly s (fun i => QPacket.resultBits (d i) (a i) (b i) (u i) (N i)) := by
  have x := p.graph q r w
  have y := p.reindex t r w
  unfold QPacket.resultBits
  apply (p.tag q).encoder
  · unfold finalMatrixBits conjugateBits
    poly_bound
  · unfold finalCenterBits basisCenterBits Quotient.centerBits centerGrowthBits wordBits growthBits
    poly_bound

theorem Poly.selected (p : Poly s d) (q : Poly s a) (t : Poly s b) :
    Poly s (fun i => QPacket.selectedBits (d i) (a i) (b i)) :=
  p.result q t (p.shear t) (p.moves t)

theorem Poly.lengths (p : Poly s d) (t : Poly s b) {B : ι → ℕ}
    (h : ∀ i, Fits (B i) (b i)) (F : ∀ i, Frame (Fin (d i)))
    (g : ∀ i, (F i).Isotropic) (u : ∀ i, (F i).Primitive) (v : ∀ i, (F i).Bounded (B i)) :
    Poly s (fun i => ((F i).select (B i)).length) :=
  (p.moves t).down (fun i => (Frame.select_spec (g i) (u i) (v i)).1.trans ((h i).moves _))

theorem SmallDim.charged (p : SmallDim s d) (q : Poly s b) (t : Poly s a)
    {B : ι → ℕ} (h : ∀ i, Fits (B i) (a i)) (F : ∀ i, Frame (Fin (d i)))
    (z : Poly s v) :
    Subexp s (fun i => (totalCap (d i) (b i) + ((F i).selectWithCost (B i)).probes)*v i) :=
  ((p.routines q).add (p.probes t h F)).mul z.time

end ECDLP.Gauss.Growth
