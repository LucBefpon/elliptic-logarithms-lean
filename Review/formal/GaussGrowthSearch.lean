import Review.formal.GaussPaidSearch

/-!
# Uniform polynomial prices and space for binary search

These bounds are independent of the visited tree size except for the
explicit linear factor in the time theorem.
-/

namespace ECDLP.Gauss.Growth

open ECDLP.Parameters

variable {ι : Type*}

open ECDLP.Gauss.Quotient
open ECDLP.Gauss.Quotient.Recursion
open ECDLP.Gauss.Quotient.Ambient

variable {s : Scale ι} {d b N a e : ι → ℕ}

open ECDLP.Gauss.Quotient.Recursion.Binary
variable {k : ι → ℕ}

local macro "poly_bound" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))


theorem Poly.scanPrice (t : Poly s k) : Poly s (fun i => scanCap (k i)) := by
  unfold scanCap
  poly_bound

theorem Poly.framePrice (t : Poly s k) : Poly s (fun i => frameCap (k i)) := by
  unfold frameCap
  poly_bound

theorem Poly.ratPrice (t : Poly s k) : Poly s (fun i => rationalCap (k i)) :=
  t.binary.down (fun _ => Nat.le_add_right _ _)

theorem Poly.dotPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => dotCap (N i) (k i)) := by
  have := t.ratPrice
  unfold dotCap
  poly_bound

theorem Poly.detPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => determinantCap (N i) (k i)) := by
  have l := t.ratPrice
  have b := t.framePrice
  unfold determinantCap stageCap schurCap
  poly_bound

theorem Poly.invPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => invCap (N i) (k i)) := by
  have a := h.detPrice t
  have l := t.ratPrice
  have b := t.framePrice
  have n := h.framePrice
  unfold invCap adjCap
  poly_bound

theorem Poly.centerPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => centerCap (N i) (k i)) := by
  have a := h.invPrice t
  have b := h.dotPrice t
  have r := t.framePrice
  unfold centerCap centerBase updateCap
  poly_bound

theorem Poly.weightPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => weightCap (N i) (k i)) := by
  have a := h.invPrice t
  have b := t.binary
  unfold weightCap
  poly_bound

theorem Poly.leafPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => leafCap (N i) (k i)) := by
  have a := h.dotPrice t
  have b := t.framePrice
  have d := t.scanPrice
  unfold leafCap lessCap normCapVec
  have p : Poly s (fun i => frameCap (k i + k i + 1)) := by unfold frameCap; poly_bound
  poly_bound

theorem Poly.intervalPrice (t : Poly s k) :
    Poly s (fun i => intervalCap (k i)) := by
  have a := t.framePrice
  have b := t.scanPrice
  have d := t.ratPrice
  unfold intervalCap scaleCap
  poly_bound

theorem Poly.nodePrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => visitCap (N i) (k i)) := by
  have a := h.leafPrice t
  have b := h.centerPrice t
  have d := t.intervalPrice
  have e := t.ratPrice
  have f := t.framePrice
  have l : Poly s (fun i => bookkeeping (N i) (k i)) := by
    unfold bookkeeping frameCap
    poly_bound
  unfold visitCap edgeCap amountCap
  poly_bound

theorem Poly.searchPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => searchUnit (N i) (k i)) := (h.weightPrice t).add (h.nodePrice t)

theorem Poly.searchSpace (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => searchLive (N i) (k i)) :=
  (h.weightPrice t).add ((h.add (Bound.lit s.poly 2)).mul (h.nodePrice t))

theorem Poly.elimWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.elimWidth (N i) (a i) (e i)) := by
  unfold Binary.elimWidth schurWidth blockDenBits determinantBits minorBits cofactorBits
  poly_bound

theorem Poly.centerWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) (g : Poly s b) :
    Poly s (fun i => Binary.centerWidth (N i) (a i) (e i) (b i)) := by
  have m := h.elimWidth p q
  have u := h.holder p q
  unfold Binary.centerWidth dotWidth
  poly_bound

theorem Poly.localWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.localWidth (N i) (a i) (e i)) := by
  have m := h.holder p q
  have u := h.coefficients p q
  have z := h.residuals p q
  unfold Binary.localWidth Recursion.centerBits centerDenBits squareBits
  poly_bound

theorem Poly.searchWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.searchWidth (N i) (a i) (e i)) := by
  have m := h.holder p q
  have l := h.elimWidth p q
  have u := h.coefficients p q
  have x := h.centerWidth p q u
  have y := h.localWidth p q
  unfold Binary.searchWidth weightWidth squareBits pathWidth expressionWidth Binary.expand
    leafWidth normWidth dotWidth
  poly_bound

theorem Poly.search_cost (h : Poly s N) (t : Poly s k) {n : ι → ℕ}
    {G : ∀ i, DLog.RationalGeometry.QMat (n i+1)}
    (w : ∀ i, Window (G i) (N i) (a i) (e i))
    (p : ∀ i, Binary.searchWidth (N i) (a i) (e i) ≤ k i)
    (v : Subexp s (fun i => DLog.QuasiNodes.nodes (G i))) :
    Subexp s (fun i => (paidSearch (N i) (k i) (G i)).spent) ∧
    Poly s (fun i => (paidSearch (N i) (k i) (G i)).live) := by
  have r := fun i => paid_search (w i) (p i)
  exact ⟨(((Bound.lit s.exp 1).add v).mul (h.searchPrice t).time).down (fun i => (r i).unit),
    (h.searchSpace t).down (fun i => (r i).live)⟩

end ECDLP.Gauss.Growth
