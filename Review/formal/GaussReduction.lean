import Review.formal.GaussGrowthSelection
import Review.formal.NumericalReduction

/-!
# Closed numerical reduction interface

The implementation computes the initial frame, searches for scalar
moves, and evaluates the chosen word on the original frame. Its charge
is in the arithmetic-column model. Storage across the three stages
is conservatively added, allowing all preceding output tables to be
retained. We also use this total as a bound on a single active word.
-/

namespace ECDLP.Numerics.Cost

open Matrix ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open ECDLP.Gauss.Quotient.Recursion.Binary
open scoped Matrix
variable {d b c k B : ℕ} {w : Vec d} {M : SymInput d}

def routeWidth (d c b : ℕ) := max (frameWidth d c) (selectWidth d b)

def routeEval (d b k : ℕ) := moveCount d b*moveCap d k

def routeTime (d c b k : ℕ) := frameTime d c k+selectTime d b k+routeEval d b k
def routeSpace (d c b k : ℕ) := frameSpace d c k+selectSpace d b k+routeEval d b k

def binaryRouteAt (k : ℕ) (w : Vec d) (M : SymInput d) (B : ℕ) : Run (Route d) :=
  let f := paidFrame k w M
  let l := paidSelect k f.frame B
  let q := paidEval k f.frame l.word
  let t := f.bill.spent+l.bill.spent+q.columns
  let s := f.bill.live+l.bill.live+q.columns
  ⟨⟨f.frame,l.word,q.out.pᵀ⟩,t,s,s⟩

def binaryRoute (w : Vec d) (M : SymInput d) (B c b : ℕ) :=
  binaryRouteAt (routeWidth d c b) w M B

def binaryPrice (d c b : ℕ) : Price :=
  let k := routeWidth d c b
  ⟨routeTime d c b k,routeSpace d c b k,routeSpace d c b k⟩

theorem cached_properties (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) :
    (Ambient.cachedFrame w M).Isotropic ∧ (Ambient.cachedFrame w M).Primitive := by
  rw [Ambient.cachedFrame_eq,Ambient.frame]
  have y := ECDLP.Gauss.Quotient.correct d (Ambient.regular hw hm)
  exact ⟨Ambient.extract_iso rfl y,Ambient.extract_prim y⟩

set_option maxHeartbeats 850000 in
theorem binary_route_at (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Ambient.Input w M (2^c))
    (f : Fits B b) (g : (Ambient.cachedFrame w M).Bounded B) (p : routeWidth d c b ≤ k) :
    ECDLP.Numerics.Cost.Paid (binaryRouteAt k w M B) (route w M B)
      (routeTime d c b k) (routeSpace d c b k) (routeSpace d c b k) := by
  obtain ⟨u,v⟩ := cached_properties hw hm
  have q := (le_max_right _ _).trans p
  obtain ⟨x,t₁,s₁⟩ := paid_frame h hw hm ((le_max_left _ _).trans p)
  obtain ⟨y,t₂,s₂⟩ := select_spec u v g f q
  have r := choice_room ((le_max_left _ _).trans q)
  obtain ⟨z,c₀⟩ := eval_spec (Path.selected u v g f) r.product
  have a := (Frame.select_spec u v g).1.trans (f.moves d)
  have t₃ := c₀.trans (Nat.mul_le_mul_right _ a)
  have s := Nat.add_le_add (Nat.add_le_add s₁ s₂) t₃
  simp only [binaryRouteAt,x,y,z,route,Frame.eval_eq]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃,s,s⟩

theorem binary_route (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Ambient.Input w M (2^c))
    (f : Fits B b) (g : (Ambient.cachedFrame w M).Bounded B) :
    let p := binaryPrice d c b
    ECDLP.Numerics.Cost.Paid (binaryRoute w M B c b) (route w M B) p.time p.space p.word :=
  binary_route_at hw hm h f g le_rfl

theorem route_growth {ι : Type*} {s : Scale ι} {d c b : ι → ℕ}
    (h : SmallDim s d) (v : Poly s c) (w : Poly s b) :
    Reasonable s (fun i => binaryPrice (d i) (c i) (b i)) := by
  have k : Poly s (fun i => routeWidth (d i) (c i) (b i)) :=
    (h.poly.frameWidth v).max (h.poly.selectWidth w)
  have y := (h.poly.moves w).mul (h.poly.movePrice k)
  have t := ((h.frameTime v k).add (h.selectTime w k)).add (Poly.time y)
  have u := ((h.poly.frameSpace v k).add (h.poly.selectSpace w k)).add y
  exact ⟨t,u,u⟩

def binaryReduction : Reduction where
  run := binaryRoute
  price := binaryPrice
  correct := binary_route
  growth := route_growth

end ECDLP.Numerics.Cost
