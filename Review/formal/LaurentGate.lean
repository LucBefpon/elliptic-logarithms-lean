import Review.formal.LaurentOdd
import Review.formal.LaurentJoined
import Review.formal.ClearMarker

/-!
# A uniform four-rectangle expansion for every local gate
Bounds and external coefficients have no dependence on the digit vector.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Tate Finset

variable {I R : Type} [CommRing R]

def rect (H : ℕ) (z : Marker.Gate) (b : Fin 4) :=
  match z with
  | .step _ f =>
      if b.val < 2 then Rect.center H (2*(f.m/2)+1) else Rect.side H
  | _ => Rect.wild H

def gate (g : I → ℤ) (x : ℕ → I → ℤ) (z : Marker.Gate) (b : Fin 4) : Slots → Word I :=
  match z with
  | .step i f =>
      if b.val < 2 then center (x i) (f.m/2) b.val else side (x i) (f.m/2) (b==3)
  | .delta i j => joined g (x i-x j+(g+g)) g
  | .left i j => joined g (x i+(g+g)) (x j-g)
  | .right i j => joined g (x j-(g+g)) (x i+g)

def scalar (c r : R) (z : Marker.Gate) (b : Fin 4) : R :=
  match z with
  | .step _ _ => if b = 3 then -c else c
  | .right _ _ => if b = 0 then -(r^2*c^4) else 0
  | _ => if b = 0 then r^2*c^4 else 0

theorem gate_integral (g : I → ℤ) (x : ℕ → I → ℤ) (z : Marker.Gate) (b : Fin 4)
    {H : ℕ} {s : Slots} (h : s ∈ (rect H z b).points) : integral (gate g x z b s) := by
  cases z with
  | step i f =>
    unfold gate
    dsimp only
    split
    · exact center_integral .. 
    · rename_i hb
      rw [rect,ite_eq_right hb] at h
      exact side_integral _ _ _ _ _ h
  | delta | left | right => exact joined_integral ..

variable [Fintype I] [DecidableEq I]
  {t : Tate.Trunc R} {A : t.Anchors} {W : WeierstrassCurve.Affine R} {d : Curve.Data I R}
  {U : I → Tate.Char R} {s r z k : R} (h : Curve.Alignment A W d U s r z k)
  (inv : R → R) (u : ∀ a, IsUnit a → a*inv a=1) (rank : I → ℕ)
  (g : I → ℤ) (x : ℕ → I → ℤ)

theorem joined_read (v w : I → ℤ) :
    Reads.B (h.net inv u rank) g v * Reads.E (h.net inv u rank) w =
    r^2*t.c^4 * ∑ a ∈ (Rect.wild t.H).points,
      (datum t U (h.matrix inv u rank)).term (joined g v w a) := by
  rw [joined_sum]
  unfold Curve.Alignment.net
  rw [A.model_B (Lattice.monomial_laws U) (Lattice.diagonal_laws _),
    A.model_E (Lattice.monomial_laws U) (Lattice.diagonal_laws _)]

theorem gate_eq (a : Marker.Gate) :
    Clear.read (h.net inv u rank) (Curve.cubic W) g x a =
      ∑ b : Fin 4, scalar t.c r a b * ∑ y ∈ (rect t.H a b).points,
        (datum t U (h.matrix inv u rank)).term (gate g x a b y) := by
  cases a with
  | step i f =>
    rw [Clear.read,h.curve,Curve.Alignment.net,A.model_O (Lattice.monomial_laws U)
      (Lattice.diagonal_laws _) h.inv _ _ _ (Lattice.bilinear_unit _ _ _),t.regular_boxes]
    let m := f.m/2
    let v := datum t U (h.matrix inv u rank)
    let a := fun e => ∑ y ∈ (Rect.center t.H (2*m+1)).points, v.term (center (x i) m e y)
    let b := fun e => ∑ y ∈ (Rect.side t.H).points, v.term (side (x i) m e y)
    have e : (∑ j : Fin 4, scalar t.c r (.step i f) j *
        ∑ y ∈ (rect t.H (.step i f) j).points, v.term (gate g x (.step i f) j y)) =
        t.c * (a 0 + a 1 + (b false - b true)) := by
      rw [Fin.sum_univ_four]
      change t.c*a 0 + t.c*a 1 + t.c*b false + -t.c*b true = _
      ring
    rw [e]
    unfold a b v
    rw [center_sum,center_sum,side_sum]
    unfold common m
    ring
  | delta i j =>
    rw [Clear.read,Reads.delta,joined_read]
    simp [scalar,rect,gate]
  | left i j =>
    rw [Clear.read,Reads.left,joined_read]
    simp [scalar,rect,gate]
  | right i j =>
    rw [Clear.read,Reads.right,neg_mul,joined_read]
    simp [scalar,rect,gate]

end ECDLP.Laurent
