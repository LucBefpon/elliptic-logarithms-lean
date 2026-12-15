import Review.formal.ClearPublic

/-!
# Fusing the fraction interpreter with evaluation

A morphism of budget interpretations commutes with each formula builder.
This lets one compute numeric numerator and denominator pairs as the
recipe is traversed. No list of symbolic numerator factors is required.
-/
namespace ECDLP.Clear.Budget
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice
variable {R I : Type} [CommRing R]

structure Hom (B U : Budget R) where
  map : ∀ {n x}, B.C n x → U.C n x
  cast : ∀ {n x y} (e : x=y) (a : B.C n x), map (B.cast e a) = U.cast e (map a)
  up : ∀ {n m x} (a : B.C n x) (h : n ≤ m), map (B.up a h) = U.up (map a) h
  lit : ∀ {n} (c : Fin 5), map (B.lit (n := n) c) = U.lit c
  neg : ∀ {n x} (a : B.C n x), map (B.neg a) = U.neg (map a)
  add : ∀ {n x y} (a : B.C n x) (b : B.C n y), map (B.add a b) = U.add (map a) (map b)
  mul : ∀ {n x y} (a : B.C n x) (b : B.C n y), map (B.mul a b) = U.mul (map a) (map b)

namespace Hom
variable {B U : Budget R} (φ : Hom B U) {n m : ℕ} {x y z : R}
   {D : Tate.Cubic R} {p q r d c t : Coordinate R}

def point (a : B.Pair n p) : U.Pair n p := ⟨φ.map a.e,φ.map a.h⟩

def coefs (u : B.Coefs n D) : U.Coefs n D := ⟨φ.map u.l,φ.map u.m,φ.map u.n',φ.map u.r⟩

theorem point_cast (e : p=q) (a : B.Pair n p) : φ.point (a.cast e) = (φ.point a).cast e := by
  simp only [point,Pair.cast,φ.cast]

theorem point_up (a : B.Pair n p) (h : n ≤ m) : φ.point (a.up h) = (φ.point a).up h := by
  simp only [point,Pair.up,φ.up]

theorem coefs_up (a : B.Coefs n D) (h : n ≤ m) : φ.coefs (a.up h) = (φ.coefs a).up h := by
  simp only [coefs,Coefs.up,φ.up]

theorem det (a : B.Pair n p) (b : B.Pair n q) :
    φ.map (a.det b) = (φ.point a).det (φ.point b) := by
  simp -index only [point,Pair.det,Coordinate.det,sub,φ.neg,φ.cast,φ.add,φ.mul]

theorem double (u : B.Coefs n D) (p : B.Pair n p) :
    φ.point (u.dbl p) = (φ.coefs u).dbl (φ.point p) := by
  simp -index only [point,coefs,Coefs.dbl,Coefs.norm,Tate.Cubic.dbl,Tate.Cubic.norm,
    four,two,plus,times,minus,sub,sq,cube,fourth,φ.lit,φ.cast,φ.up,φ.add,φ.neg,φ.mul]

set_option maxHeartbeats 800000 in
theorem add_pair (u : B.Coefs n D) (a : B.Pair n p) (b : B.Pair n q) (l : B.Pair n d)
    (i : B.C n x) :
    φ.point (u.addition a b l i) = (φ.coefs u).addition (φ.point a) (φ.point b)
      (φ.point l) (φ.map i) := by
  simp -index only [point,coefs,Coefs.addition,Coefs.mixed,Pair.det,
    Tate.Cubic.addition,Tate.Cubic.mixed,Coordinate.det,
    two,times,minus,sub,sq]
  repeat first
    | simp -index only [φ.lit,φ.cast,φ.up,φ.add,φ.neg,φ.mul]
    | erw [φ.cast]

theorem join (a : B.Pair n p) (b : B.Pair n q) (v : B.Pair n r) (ab : B.Pair n d)
    (av : B.Pair n c) (bv : B.Pair n t) (ic : B.C (n+4) x) (ig : B.C (n+4) y) (it : B.C n z) :
    φ.point (a.join b v ab av bv ic ig it) =
      (φ.point a).join (φ.point b) (φ.point v) (φ.point ab) (φ.point av)
        (φ.point bv) (φ.map ic) (φ.map ig) (φ.map it) := by
  simp -index only [point,Pair.join,Pair.det,Coordinate.join,Coordinate.det,times,minus,sub]
  repeat first | erw [φ.cast] | erw [φ.up] | erw [φ.add] | erw [φ.neg] | erw [φ.mul]

variable [DecidableEq I] {inv : R → R} {k : (I → ℤ) → Coordinate R}

structure ReadyMap (φ : Hom B U) (a : B.ReadyAt n D k inv) (b : U.ReadyAt n D k inv) : Prop where
  coefs : φ.coefs a.coefs = b.coefs
  single : ∀ i, φ.point (a.single i) = b.single i
  pair : ∀ i j ne, φ.point (a.pair i j ne) = b.pair i j ne
  ie : ∀ {v : I → ℤ} {m : ℕ} (h : Small v) (x : B.C m (k v).e),
    φ.map (a.ie h x) = b.ie h (φ.map x)
  idet : ∀ {v w : I → ℤ} {m : ℕ} (h : Small (v+w)) (l : Small (v-w))
    (x : B.C m ((k v).det (k w))), φ.map (a.idet h l x) = b.idet h l (φ.map x)

theorem map_e (a : B.Pair n p) : φ.map a.e = (φ.point a).e := rfl

theorem base : φ.point (n := n) (p := .zero) ⟨B.zero,B.one⟩ = ⟨U.zero,U.one⟩ := by
  simp -index only [point,Coordinate.zero,zero,one,φ.cast,φ.lit]

theorem recipe {a : B.ReadyAt n D k inv} {b : U.ReadyAt n D k inv}
    (e : ReadyMap φ a b) (f : Family D k) (u : ∀ r, IsUnit r → r*inv r=1)
    (s : Admissible k) {v : I → ℤ} (t : Recipe I v) (l : ℕ) (h : t.depth ≤ l) :
    φ.point (a.recipe f u s t l h) = b.recipe f u s t l h := by
  induction t generalizing l with
  | zero =>
    rw [ReadyAt.recipe,ReadyAt.recipe,point_cast,base]
  | single =>
    rw [ReadyAt.recipe,ReadyAt.recipe,point_up,e.single]
  | pair =>
    rw [ReadyAt.recipe,ReadyAt.recipe,point_up,e.pair]
  | neg _ ih =>
    rw [ReadyAt.recipe,ReadyAt.recipe,point_cast,ih]
  | double _ ih =>
    rw [ReadyAt.recipe,ReadyAt.recipe,point_cast,point_up,double,coefs_up,e.coefs,ih]
  | add _ _ _ _ a' b' c' =>
    rw [ReadyAt.recipe,ReadyAt.recipe]
    simp only [φ.point_cast,φ.point_up,φ.add_pair,φ.coefs_up,e.coefs,e.ie,φ.map_e,a',b',c']
  | triple _ _ _ _ _ _ _ _ _ _ _ _ p' q' v' d' c' t' l' =>
    rw [ReadyAt.recipe,ReadyAt.recipe]
    simp only [φ.point_cast,φ.point_up,φ.join,e.ie,e.idet,φ.map_e,φ.det,p',q',v',d',c',t',l']

end Hom
end ECDLP.Clear.Budget
