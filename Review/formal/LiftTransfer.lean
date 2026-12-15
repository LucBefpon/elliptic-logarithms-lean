import Review.formal.LiftChart
import Review.formal.LiftCRT

/-!
# Transfer from auxiliary coefficient queries to a finite input

The domain is an arbitrary finite box. It appears as a finite type in
the specifications, never in the reconstruction routine. Each auxiliary
scalar query refers only to the unscaled marked sum.
-/
namespace ECDLP.Clear
open MathProofs.EllipticThreshold.ThetaMarker
open ECDLP.Tate Polynomial
set_option autoImplicit false
noncomputable section

variable {I Y R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    {cut b H k l d : ℕ}

structure Request (I Y : Type) (k l d : ℕ) where
  T : Tree
  g : I → ℤ
  x : Y → ℕ → I → ℤ
  dig : T.Bounded (2^l-1)
  dep : T.depthOK d
  short : T.leaves ≤ 2*d
  fit : ∀ y, ∀ u ∈ Marker.code T, ∀ z ∈ u, Fits k g (x y) z

namespace Request
variable (r : Request I Y k l d)
def term (M : Model I R) (y : Y) := total (M.gate r.g (r.x y)) r.T

theorem forms {J : Type} {S : J → Type} [∀ j, CommRing (S j)]
    (pick : Lattice.Picker I) (M : (j : J) → Model I (S j)) :
    ∃ P : Y → Form (Key I), (∀ y, (P y).mass ≤ Model.budget I k l d) ∧
      ∀ j y, (P y).eval (M j).env =
        (common pick (M j).env)^(2^Model.bill I k l d) * r.term (M j) y :=
  joint pick M r.T _ _ r.dig (by have : 0 < 2^l := Nat.two_pow_pos _;omega) r.dep r.short r.fit
end Request

abbrev Charts (I : Type) [DecidableEq I] (cut b H : ℕ) :=
  ∀ e : Entry cut b, e.F → Chart I e.F H

inductive Site (I : Type) (cut b : ℕ)
  | target
  | aux (e : Entry cut b) (z : e.F) (s : I → Bool)

namespace Site

def ring (R : Type) (H : ℕ) : Site I cut b → Type
  | .target => R
  | .aux e _ _ => Jet e.F H

instance inst (t : Site I cut b) : CommRing (ring R H t) :=
  match t with
  | .target => inferInstanceAs (CommRing R)
  | .aux e _ _ => inferInstanceAs (CommRing (Jet e.F H))

def model (M : Model I R) (a : Charts I cut b H) :
    (t : Site I cut b) → Model I (ring R H t)
  | .target => M
  | .aux e z s => (a e z).model s

end Site

abbrev BoxFeeds (I : Type) (cut b : ℕ) :=
  ∀ e : Entry cut b, e.F → (I → Bool) → ℕ → e.F

def transfer (p : ℕ) (α : R) (pick : Lattice.Picker I) (power : ℕ)
    (a : Charts I cut b H) (box : BoxFeeds I cut b) :=
  Entry.evaluate p α (fun e z => (a e z).finish pick power (box e z))

variable [Fintype Y]

def ExactFeeds (r : Request I Y k l d) (a : Charts I cut b H) (box : BoxFeeds I cut b) :=
  ∀ e z s j, j ≤ H → box e z s j =
    Jet.coeff (∑ y, r.term ((a e z).model s) y) j

structure Room (I : Type) [Fintype I] (cut b H k l d c n : ℕ) : Prop where
  height : Measure.rate 2 (Fintype.card I)*Model.budget I k l d ≤ H
  coefficients : c+Measure.rate n (Fintype.card I)*Model.budget I k l d ≤ b
  lift : b+1 ≤ cut
  sample : branchBound (Fintype.card I) H (2^Model.bill I k l d)+1 ≤ cut

theorem transfer_eq (p : ℕ) [CharP R p] (α : R)
    (pick : Lattice.Picker I) (r : Request I Y k l d)
    (M : Model I R) (a : Charts I cut b H) (E : Key I → ℤ[X]) {c n : ℕ}
    (room : Room I cut b H k l d c n)
    (count : Fintype.card Y ≤ 2^c) (slim : ∀ i, Slim n (E i))
    (on : Key.On M.env) (lift : eval₂RingHom (Int.castRingHom R) α ∘ E = M.env)
    (ends : ∀ e z, e.reduction z ∘ E = (a e z).endpoint)
    {box : BoxFeeds I cut b} (spec : ExactFeeds r a box) :
    transfer p α pick (2^Model.bill I k l d) a box =
      common pick M.env ^ (2^Model.bill I k l d) * ∑ y, r.term M y := by
  obtain ⟨P,mass,val⟩ := r.forms pick (Site.model M a)
  let U := bundle Finset.univ E P
  have size : Slim b U := (small_lift (s := Finset.univ) count mass slim).up room.coefficients
  have obs (e : Entry cut b) (z : e.F) :
      (a e z).finish pick (2^Model.bill I k l d) (box e z) = e.reduction z U := by
    have fit : branchBound (Fintype.card I) H (2^Model.bill I k l d) < Fintype.card e.F-1 := by
      rw [ZMod.card]
      have := room.sample
      have := e.lo
      omega
    unfold U
    rw [map_bundle,ends]
    exact (a e z).finish_eq pick _ _ P (fun s => r.term ((a e z).model s)) mass
      (fun s => val (.aux e z s)) room.height fit (spec e z)
  rw [transfer, Entry.evaluate_eq p α _ size room.lift obs]
  unfold U
  rw [map_bundle,lift,bundle,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => (Key.target on _).trans (val .target y)

theorem transfer_zero (M : Model I R) (pick : Lattice.Picker I)
    (power : ℕ) (x y : R) (e : x = common pick M.env ^ power * y) :
    x ≠ 0 ↔ y ≠ 0 := by
  rw [e]
  exact not_congr (((common_unit pick M).pow power).mul_right_eq_zero)

end
end ECDLP.Clear
