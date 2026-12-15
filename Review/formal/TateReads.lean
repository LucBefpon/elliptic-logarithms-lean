import Review.formal.TateScale
import Review.formal.Marker
import Mathlib.Tactic.Abel

/-!
# The three reads of a homogeneous Kummer family

The odd quotient, signed product and doubled denominator suffice for every
local marker gate. On the auxiliary chart these have Laurent descriptions
even when any of the large arguments is a zero.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {K G H : Type} [CommRing K] [AddCommGroup G]

namespace Reads
variable (k : G → Coordinate K)

/-- A doubled denominator. -/
def E (v : G) := (k (v+v)).e

/-- A signed product, with no choice of a square root. -/
def B (g v : G) := (k (v+g)).det (k (v-g))

/-- The regular odd multiplication gate at twice the index. -/
def O (C : Cubic K) (v : G) (m : Nat) := C.odd (k (v+v)) m

/-- Cleared coefficients at arbitrary children, which need not be encoded
as scalar multiples in a particular lattice basis. -/
def delta (g x y : G) := B k g (x-y+(g+g))*E k g

def left (g x y : G) := B k g (x+(g+g))*E k (y-g)

def right (g x y : G) := -B k g (y-(g+g))*E k (x+g)

def marker (C : Cubic K) (g v : G) : Marker K where
  step i m := O k C (i • v) m
  delta i j := delta k g (i • v) (j • v)
  left i j := left k g (i • v) (j • v)
  right i j := right k g (i • v) (j • v)

variable {k} {H : Type} [AddCommGroup H]
omit [CommRing K] in
theorem E_pull (a : H →+ G) (x : H) :
    E (fun z => k (a z)) x = E k (a x) := by simp only [E,map_add]

theorem B_pull (a : H →+ G) (g x : H) :
    B (fun z => k (a z)) g x = B k (a g) (a x) := by simp only [B,map_add,map_sub]

theorem O_pull (a : H →+ G) (C : Cubic K) (x : H) (m : Nat) :
    O (fun z => k (a z)) C x m = O k C (a x) m := by simp only [O,map_add]

theorem delta_pull (a : H →+ G) (g x y : H) :
    delta (fun z => k (a z)) g x y = delta k (a g) (a x) (a y) := by
  simp only [delta,E_pull,B_pull,map_add,map_sub]

theorem left_pull (a : H →+ G) (g x y : H) :
    left (fun z => k (a z)) g x y = left k (a g) (a x) (a y) := by
  simp only [left,E_pull,B_pull,map_add,map_sub]

theorem right_pull (a : H →+ G) (g x y : H) :
    right (fun z => k (a z)) g x y = right k (a g) (a x) (a y) := by
  simp only [right,E_pull,B_pull,map_add,map_sub]

end Reads

namespace Trunc.Anchors
variable {t : Trunc K} (A : t.Anchors) {U : G → Char K} {L : G → K}

/-- The chart after the affine change and the quadratic normalization. -/
def model (U : G → Char K) (L : G → K) (r z : K) (v : G) :=
  ((A.coord (U v)).change r z).scale (L v)

variable (u : UnitsAt U) (l : Quadratic L) {s r : K} (h : s*r=1) (z : K)
include u l

include h in
theorem model_family :
    Family (A.curve.change s z) (A.model U L r z) :=
  ((A.family u).change z h).scale l

theorem model_E (v : G) :
    Reads.E (A.model U L r z) v = L v^4 * (r*t.half ((U v).scale 2)^2) := by
  rw [Reads.E,model,l.double,u.add]
  rw [show (U v).scale 2=U v*U v by
    simpa only [Char.scale_single] using (U v).scale_twice 1]
  rfl

theorem model_B (g v : G) :
    Reads.B (A.model U L r z) g v =
      L v^2*L g^2*r*(t.half ((U v).scale 2)*t.half ((U g).scale 2)) := by
  rw [Reads.B,model,model,u.add,u.sub,A.signed_read,l.add]
  rw [show (U v).scale 2=U v*U v by
    simpa only [Char.scale_single] using (U v).scale_twice 1,
    show (U g).scale 2=U g*U g by
      simpa only [Char.scale_single] using (U g).scale_twice 1]

include h in
theorem model_O (v : G) (m : Nat) (hu : IsUnit (L v)) :
    Reads.O (A.model U L r z) (A.curve.change s z) v m =
      L v^(4*Cubic.g m) * ((U v) (2*(1-((2*m+1:Nat):Int))) *
        t.regular ((U v).scale 4) (2*m+1)) := by
  rw [Reads.O,model,u.add,l.double]
  obtain ⟨a,ha⟩ := hu.pow 4
  have inv : L v^4 * (↑a⁻¹:K) = 1 := by rw [←ha,Units.mul_inv]
  rw [A.odd_ratio _ h _ inv,←pow_mul,
    ←show (U v).scale 2=U v*U v by
      simpa only [Char.scale_single] using (U v).scale_twice 1,Trunc.ratio]
  have power : ((U v).scale 2).scale 2=(U v).scale 4 := by
    apply Char.ext
    intro i
    simp only [Char.scale,←mul_assoc]
    rfl
  rw [power]
  rfl
end Trunc.Anchors
end ECDLP.Tate
