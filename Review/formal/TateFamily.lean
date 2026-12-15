import Review.formal.TateChange

/-!
# A common interface for the two realizations
The pair identities below are the entire algebra used to construct the
integral lifts. In particular the three-subset rule can be transported
under quadratic scales that have no chosen square roots.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R G : Type} [CommRing R]

namespace Coordinate
/-- The order of the arguments is P,Q,R,P+Q,P+R,Q+R,Q−R,P+Q+R. -/
structure Triple (p q r pq pr qr dm v : Coordinate R) : Prop where
  first : v.e * p.det dm = (pq.det r)*(pr.det q)
  second : (v.det q)*(p.det r) = (pq.det qr)*pr.e

namespace Triple
variable {p q r pq pr qr dm v : Coordinate R} (h : Triple p q r pq pr qr dm v)
include h

theorem change (s t : R) :
    Triple (p.change s t) (q.change s t) (r.change s t) (pq.change s t)
      (pr.change s t) (qr.change s t) (dm.change s t) (v.change s t) := by
  have a := h.first
  have b := h.second
  constructor <;> simp only [change_det] <;> simp only [Coordinate.change] <;> grobner

theorem scale {x y z xy xz yz ym w : R}
    (left : w*x*ym=xy*z*xz*y) (right : w*y*x*z=xy*yz*xz) :
    Triple (p.scale x) (q.scale y) (r.scale z) (pq.scale xy)
      (pr.scale xz) (qr.scale yz) (dm.scale ym) (v.scale w) := by
  have a := h.first
  have b := h.second
  constructor <;> simp only [det_scale] <;> simp only [Coordinate.scale] <;> grobner

end Triple

/-- A rational read of a triple. The denominators are supplied with the
small supported vectors, independently of any later large index. -/
def join (_p q r pq pr qr : Coordinate R) (ic ig it : R) : Coordinate R :=
  let e := pq.det r * pr.det q * ic
  ⟨e,(e*q.h-pq.det qr*pr.e*ig)*it⟩

theorem Triple.join_eq {p q r pq pr qr dm v : Coordinate R}
    (h : Triple p q r pq pr qr dm v) {ic ig it : R}
    (hc : p.det dm*ic=1) (hg : p.det r*ig=1) (ht : q.e*it=1) :
    join p q r pq pr qr ic ig it = v := by
  have e : pq.det r*pr.det q*ic=v.e := by rw [←h.first,Semiring.mul_assoc,hc,Semiring.mul_one]
  have a : pq.det qr*pr.e*ig=v.det q := by rw [←h.second,Semiring.mul_assoc,hg,Semiring.mul_one]
  apply ext
  · exact e
  · dsimp only [join]
    rw [e,a,det]
    grobner

end Coordinate

section Lattice
variable [Zero G] [Add G] [Sub G] [Neg G]

structure Family (C : Cubic R) (k : G → Coordinate R) : Prop where
  zero : k 0=Coordinate.zero
  even : ∀ v, k (-v) = k v
  double : ∀ v, k (v+v) = C.dbl (k v)
  addition : ∀ p q, C.Relation (k p) (k q) (k (p-q)) (k (p+q))
  triple : ∀ p q r, Coordinate.Triple (k p) (k q) (k r) (k (p+q)) (k (p+r))
      (k (q+r)) (k (q-r)) (k (p+q+r))

/-- Multiplicative laws satisfied by a product of units to homogeneous
quadratic powers. Only these identities are needed to rescale a family. -/
structure Quadratic (L : G → R) : Prop where
  origin : L 0=1
  even : ∀ p, L (-p)=L p
  double : ∀ p, L (p+p)=L p^4
  add : ∀ p q, L (p+q)*L (p-q)=L p^2*L q^2
  left : ∀ p q r, L (p+q+r)*L p*L (q-r)=L (p+q)*L r*L (p+r)*L q
  right : ∀ p q r, L (p+q+r)*L q*L p*L r=L (p+q)*L (q+r)*L (p+r)

namespace Family
variable {C : Cubic R} {k : G → Coordinate R} (f : Family C k)
include f

theorem change {s r : R} (t : R) (inv : s*r=1) :
    Family (C.change s t) (fun v => (k v).change r t) where
  zero := by rw [f.zero,Coordinate.change_zero]
  even v := by rw [f.even]
  double v := by rw [f.double,C.change_dbl _ t inv]
  addition p q := (f.addition p q).change t inv
  triple p q r := (f.triple p q r).change _ _

theorem scale {L : G → R} (h : Quadratic L) :
    Family C (fun v => (k v).scale (L v)) where
  zero := by rw [f.zero,h.origin,Coordinate.scale_zero]
  even v := by rw [f.even,h.even]
  double v := by rw [f.double,h.double,C.scale_dbl]
  addition p q := (f.addition p q).scale (h.add _ _)
  triple p q r := (f.triple p q r).scale (h.left _ _ _) (h.right _ _ _)

theorem pull {A : Type} [Zero A] [Add A] [Sub A] [Neg A] (ι : A → G)
    (h₀ : ι 0=0) (hn : ∀ p, ι (-p) = -ι p)
    (ha : ∀ p q, ι (p+q)=ι p+ι q) (hs : ∀ p q, ι (p-q)=ι p-ι q) :
    Family C (fun v => k (ι v)) where
  zero := by rw [h₀,f.zero]
  even v := by rw [hn,f.even]
  double v := by rw [ha,f.double]
  addition p q := by rw [ha,hs]; exact f.addition _ _
  triple p q r := by simp only [ha,hs]; exact f.triple _ _ _

theorem sequence (ι : Nat → G) (h₀ : ι 0=0)
    (he : ∀ j, ι (2*j)=ι j+ι j)
    (ho : ∀ j, ι (2*j+1)=ι (j+1)+ι j)
    (hs : ∀ j, ι (j+1)-ι j=ι 1) :
    C.Sequence (fun j => k (ι j)) where
  initial := by rw [h₀,f.zero]
  even j := by rw [he,f.double]
  next j := by rw [ho,←hs j]; exact f.addition _ _
end Family

/-- Multiplicative image of an additive lattice. -/
structure UnitsAt (U : G → Char R) : Prop where
  origin : U 0=trivialChar
  even : ∀ p, U (-p)=(U p).rev
  add : ∀ p q, U (p+q)=U p*U q
  sub : ∀ p q, U (p-q)=U p*(U q).rev

namespace Trunc.Anchors
variable {t : Trunc R} (A : t.Anchors)

theorem coord_triple (p q r : Char R) :
    Coordinate.Triple (A.coord p) (A.coord q) (A.coord r) (A.coord (p*q))
      (A.coord (p*r)) (A.coord (q*r)) (A.coord (q*r.rev)) (A.coord (p*q*r)) := by
  have m : p*(q*r.rev).rev=p*r*q.rev := by rw [Char.reciprocal,Char.mul_assoc]
  have n : p*q*(q*r).rev=p*r.rev := by
    apply Char.ext
    intro i
    simp only [Char.mul_val,Char.rev_val]
    have := q.inv i
    grobner
  have k : p*q*r*q.rev=p*r := by
    apply Char.ext
    intro i
    simp only [Char.mul_val,Char.rev_val]
    have := q.inv i
    grobner
  have a : p*q*r*q=p*q*(q*r) := by rw [Char.mul_comm q r,←Char.mul_assoc]
  constructor
  · simp only [A.coord_det,Trunc.D]
    simp only [coord,Trunc.E2]
    rw [m,←Char.mul_assoc p q r.rev,Char.interchange p r q]
    grobner
  · simp only [A.coord_det,Trunc.D]
    simp only [coord,Trunc.E2]
    rw [n,k,a]
    grobner

theorem family {U : G → Char R} (h : UnitsAt U) :
    Family A.curve (fun v => A.coord (U v)) where
  zero := by rw [h.origin,A.coord_zero]
  even v := by rw [h.even,A.coord_rev]
  double v := by rw [h.add,A.coord_double]
  addition p q := by rw [h.add,h.sub]; exact A.coord_rel _ _
  triple p q r := by simp only [h.add,h.sub]; exact A.coord_triple _ _ _

end Trunc.Anchors
end Lattice
end ECDLP.Tate
