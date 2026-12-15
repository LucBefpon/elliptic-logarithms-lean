import Review.formal.ClearBudget
import Review.formal.TateEvaluate

/-!
# Depth of the fixed Kummer circuits
All the estimates hold either for integral fractions or for the common
scale. In particular the odd gate does not require another inversion.
-/
namespace ECDLP.Clear.Budget
set_option autoImplicit false
open ECDLP.Tate
variable {R : Type} [CommRing R] (B : Budget R) {n m : ℕ} {x y : R}

def plus (a : B.C n x) (b : B.C m y) : B.C (max n m+1) (x+y) :=
  B.add (B.up a (le_max_left ..)) (B.up b (le_max_right ..))

def times (a : B.C n x) (b : B.C m y) : B.C (max n m+1) (x*y) :=
  B.mul (B.up a (le_max_left ..)) (B.up b (le_max_right ..))

def minus (a : B.C n x) (b : B.C m y) : B.C (max n m+1) (x-y) :=
  B.sub (B.up a (le_max_left ..)) (B.up b (le_max_right ..))

structure Coefs (n : ℕ) (D : Cubic R) where
  l : B.C n D.lam
  m : B.C n D.mu
  n' : B.C n D.nu
  r : B.C n D.rho

structure Pair (n : ℕ) (p : Coordinate R) where
  e : B.C n p.e
  h : B.C n p.h

variable {B} {D : Cubic R} {p q r d c t : Coordinate R}

def Coefs.up (h : B.Coefs n D) (u : n ≤ m) : B.Coefs m D :=
  ⟨B.up h.l u,B.up h.m u,B.up h.n' u,B.up h.r u⟩

def Pair.cast (e : q = p) (h : B.Pair n q) : B.Pair n p :=
  ⟨B.cast (congrArg Coordinate.e e) h.e, B.cast (congrArg Coordinate.h e) h.h⟩

def Pair.up (h : B.Pair n p) (u : n ≤ m) : B.Pair m p :=
  ⟨B.up h.e u,B.up h.h u⟩

def Pair.det (a : B.Pair n p) (b : B.Pair n q) : B.C (n+2) (p.det q) :=
  B.sub (B.mul a.e b.h) (B.mul a.h b.e)

def Pair.expand (a : B.Pair n p) (b : B.C n x) : B.Pair (n+1) (p.expand x) :=
  ⟨B.mul b a.e, B.up a.h (Nat.le_succ _)⟩

def Coefs.norm (u : B.Coefs n D) (a : B.Pair n p) : B.C (n+6) (D.norm p) :=
  let z := B.times (B.four (n := n)) (B.cube a.h)
  let l := B.times (B.times u.l (B.sq a.h)) a.e
  let f := B.times (B.mul (B.mul B.two u.m) (B.up a.h (Nat.le_succ _))) (B.sq a.e)
  let g := B.times u.n' (B.cube a.e)
  B.up (B.minus (B.minus (B.minus z l) f) g) (by omega)

def Coefs.dbl (u : B.Coefs n D) (a : B.Pair n p) : B.Pair (n+7) (D.dbl p) :=
  let z := B.fourth a.h
  let f := B.times (B.times u.m (B.sq a.h)) (B.sq a.e)
  let g := B.times (B.times (B.mul B.two u.n') a.h) (B.cube a.e)
  let t := B.times u.r (B.fourth a.e)
  ⟨B.up (B.times a.e (u.norm a)) (by omega),
   B.up (B.plus (B.plus (B.plus z f) g) t) (by omega)⟩

def Coefs.mixed (u : B.Coefs n D) (a : B.Pair n p) (b : B.Pair n q) :
    B.C (n+7) (D.mixed p q) :=
  let z := B.times (B.times (B.mul B.two a.h) b.h)
    (B.add (B.mul a.h b.e) (B.mul b.h a.e))
  let l := B.times (B.times (B.times (B.mul u.l a.h) b.h) a.e) b.e
  let f := B.times u.m (B.add (B.mul (B.mul a.h a.e) (B.sq b.e))
    (B.mul (B.mul b.h b.e) (B.sq a.e)))
  let g := B.times (B.times u.n' (B.sq a.e)) (B.sq b.e)
  B.up (B.minus (B.minus (B.minus z l) f) g) (by omega)

def Coefs.addition (u : B.Coefs n D) (a : B.Pair n p) (b : B.Pair n q)
    (v : B.Pair n d) (i : B.C n x) : B.Pair (n+9) (D.addition p q d x) :=
  let e := B.times (B.sq (a.det b)) i
  ⟨B.up e (by omega),B.up (B.times (B.minus (u.mixed a b) (B.times e v.h)) i) (by omega)⟩

def Pair.join {z : R} (_a : B.Pair n p) (b : B.Pair n q) (v : B.Pair n r)
    (ab : B.Pair n d) (av : B.Pair n c) (bv : B.Pair n t)
    (ic : B.C (n+4) x) (ig : B.C (n+4) y) (it : B.C n z) :
    B.Pair (n+8) (Coordinate.join p q r d c t x y z) :=
  let e := B.times (B.mul (ab.det v) (av.det b)) ic
  let u := B.times (B.times (ab.det bv) av.e) ig
  ⟨B.up e (by omega),B.up (B.times (B.minus (B.times e b.h) u) it) (by omega)⟩

def Coefs.climbEven (u : B.Coefs n D) (a : B.Pair n p) (s : B.C n x) :
    B.Pair (n+8) (D.climbEven x p) :=
  let U := u.up (Nat.le_succ _)
  ⟨B.up (B.times a.e (U.norm (a.expand s))) (by omega),(U.dbl (a.expand s)).h⟩

def Coefs.mixedReduced (u : B.Coefs n D) (s : B.C n x)
    (a : B.Pair n p) (b : B.Pair n q) : B.C (n+8) (D.mixedReduced x p q) :=
  let z := B.times (B.times (B.mul B.two a.h) b.h)
    (B.add (B.mul a.h b.e) (B.mul b.h a.e))
  let l := B.times (B.times (B.times (B.times (B.mul s u.l) a.h) b.h) a.e) b.e
  let f := B.times (B.times (B.sq s) u.m) (B.add (B.mul (B.mul a.h a.e) (B.sq b.e))
    (B.mul (B.mul b.h b.e) (B.sq a.e)))
  let g := B.times (B.times (B.times (B.cube s) u.n') (B.sq a.e)) (B.sq b.e)
  B.up (B.minus (B.minus (B.minus z l) f) g) (by omega)

def Coefs.climbOdd (u : B.Coefs n D) (v : B.Pair n d) (a : B.Pair n p)
    (b : B.Pair n q) : B.Pair (n+9) (D.climbOdd d p q) :=
  let e := B.sq (a.det b)
  ⟨B.up e (by omega),B.up (B.minus (u.mixedReduced v.e a b) (B.times e v.h)) (by omega)⟩

end ECDLP.Clear.Budget
