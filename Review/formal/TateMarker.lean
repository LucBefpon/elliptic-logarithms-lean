import Review.formal.TatePublic
import Review.formal.MarkerGates

/-!
# The finite marker, including the bounded change of index

The high-rank argument for each scalar j only has to project to jv in
the rank-two integer lattice. It need not itself equal j times the
argument for one. This distinction permits digit convolution.
-/
namespace ECDLP.Tate
set_option autoImplicit false
open MathProofs.EllipticThreshold.ThetaMarker
variable {I K G H J : Type} [Field K] [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

namespace Resolved
variable {C : Cubic K} {k : G → Coordinate K} {p : G →+ H}
  {c : H → H → K} {w F : G → K} (a : Resolved C k p c w F)
include a

theorem support (g v : G) (T : Tree) (char : (T.order:K)≠0)
    (kill : T.order • p (v+v)=0) (hg : p (g+g)≠0) (hd : p (g+g+(g+g))≠0) :
    (Reads.marker k C g v).num T ≠ 0 ↔ p (v+v)=0 := by
  constructor
  · intro nz
    by_contra z
    apply nz
    apply Marker.miss (a.walk g v)
    · rw [one_smul,Ne,a.F_zero]
      exact z
    · rw [a.F_zero,map_nsmul,kill]
  · intro z
    exact Marker.hit (a.hit g v z hg hd) T char

end Resolved
namespace Reads

def coded (k : G → Coordinate K) (C : Cubic K) (g : G) (x : Nat → G) : Marker K where
  step i m := O k C (x i) m
  delta i j := delta k g (x i) (x j)
  left i j := left k g (x i) (x j)
  right i j := right k g (x i) (x j)

variable (k : G → Coordinate K) (C : Cubic K) (A : J →+ G) (g : J) (v : G)
  (x : Nat → J) {n D : Nat} (e : ∀ j, j≤n → A (x j)=j • v)
include e

theorem gate_eq (z : Marker.Gate) (h : z.fits n D) :
    (coded (fun y => k (A y)) C g x).read z = (marker k C (A g) v).read z := by
  cases z with
  | step j f =>
    simp only [Marker.read,coded,marker,O_pull,e j h.1]
  | delta i j =>
    have b : i+j≤n := h
    simp only [Marker.read,coded,marker,delta_pull,e i (by omega),e j (by omega)]
  | left i j =>
    have b : i+j≤n := h
    simp only [Marker.read,coded,marker,left_pull,e i (by omega),e j (by omega)]
  | right i j =>
    have b : i+j≤n := h
    simp only [Marker.read,coded,marker,right_pull,e i (by omega),e j (by omega)]

theorem poly_eq (T : Tree) (le : T.order ≤ n) (bd : T.Bounded D) :
    (coded (fun y => k (A y)) C g x).poly (Marker.code T) = (marker k C (A g) v).num T := by
  rw [←Marker.code_eq]
  unfold Marker.poly
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  unfold Marker.mon
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  exact gate_eq k C A g v x e z (Marker.code_fit T le bd u hu z hz)
end Reads

namespace Curve
open WeierstrassCurve.Affine RankTwo
variable [DecidableEq K] [DecidableEq I] {W : WeierstrassCurve.Affine K} {P Q : W.Point}

/-- This arithmetic test uses the public rank-two lookup, the signed
recipe circuit, and the expanded addition tree. No logarithm is given. -/
def test (W : WeierstrassCurve.Affine K) (d : Data I K)
    (t : ∀ v : I → Int, Lattice.Recipe I v) (g : I → Int) (x : Nat → I → Int) (T : Tree) : K :=
  (Reads.coded (evaluate W d t) (cubic W) g x).poly (Marker.code T)

theorem test_support (h : Input P Q) (A : (I → Int) →+ Index)
    (safe : ∀ v, Lattice.Small v → represent P Q (A v)≠0)
    (t : ∀ v : I → Int, Lattice.Recipe I v) (g : I → Int) (x : Nat → I → Int)
    (T : Tree) {D : Nat} (bd : T.Bounded D) (char : (T.order:K)≠0)
    (v : Index) (proj : ∀ j, j≤T.order → A (x j)=j • v)
    (kill : T.order • represent P Q (v+v)=0)
    (hg : represent P Q (A g + A g)≠0)
    (hd : represent P Q (A g + A g + (A g + A g))≠0) :
    test W (publicData P Q A) t g x T ≠ 0 ↔ represent P Q (v+v)=0 := by
  obtain ⟨_,_,a,_⟩ := lookup_eq h
  have eq := funext (evaluate_eq h A safe t)
  rw [test,eq,Reads.poly_eq _ _ _ _ _ _ proj _ le_rfl bd]
  exact a.support _ _ T char kill hg hd

end Curve
end ECDLP.Tate
