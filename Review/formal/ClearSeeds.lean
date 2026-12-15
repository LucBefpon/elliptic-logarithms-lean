import Review.formal.ClearRecursion
import Review.formal.TateSeeds

/-!
# The input variables for the integral polynomial
All coordinates are ordinary Weierstrass coordinates. In particular the
input ordinate is not doubled, even though later Laurent formulas use
the doubled ordinate over an auxiliary characteristic.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice WeierstrassCurve

inductive Key (I : Type)
  | a₁ | a₂ | a₃ | a₄ | a₆
  | X (i : I) | Y (i : I) | c (i : I) | cp (i j : I)
  deriving DecidableEq

variable {I R : Type} [CommRing R]

def input (W : Affine R) (data : Curve.Data I R) : Key I → R
  | .a₁ => W.a₁
  | .a₂ => W.a₂
  | .a₃ => W.a₃
  | .a₄ => W.a₄
  | .a₆ => W.a₆
  | .X i => data.X i
  | .Y i => data.Y i
  | .c i => data.c i
  | .cp i j => data.cp i j

variable [DecidableEq I]

structure Model (I R : Type) [CommRing R] [DecidableEq I] where
  W : Affine R
  data : Curve.Data I R
  safe : data.Safe
  k : (I → ℤ) → Coordinate R
  inv : R → R
  valid : ∀ r, IsUnit r → r*inv r=1
  family : Family (Curve.cubic W) k
  admiss : Admissible k
  agree : Matches (data.seeds W inv) k

namespace Model
variable (M : Model I R) {B : Budget R}

abbrev env := input M.W M.data

def coefs (a : ∀ i, B.C 0 (M.env i)) : B.Coefs 8 (Curve.cubic M.W) :=
  let x := a .a₁
  let y := a .a₂
  let z := a .a₃
  let d := a .a₄
  let e := a .a₆
  let l := B.add (B.sq x) (B.mul B.four y)
  let m := B.add (B.mul B.two d) (B.mul x z)
  let t := B.add (B.sq z) (B.mul B.four e)
  let p := B.plus (B.times (B.sq x) e) (B.times (B.mul B.four y) e)
  let q := B.minus p (B.times (B.mul x z) d)
  let r := B.minus (B.plus q (B.times y (B.sq z))) (B.sq d)
  ⟨B.up (B.neg l) (by decide), B.up (B.neg m) (by decide),
    B.up (B.neg t) (by decide),B.up (B.neg r) (by decide)⟩

def single (a : ∀ i, B.C 0 (M.env i)) (i : I) : B.Pair 8 (M.k (basis i)) := by
  apply Budget.Pair.cast (M.agree.single _)
  exact ⟨B.up (a (.c i)) (by decide),B.up (B.mul (a (.c i)) (a (.X i))) (by decide)⟩

def gap (i j : I) := (M.data.X i-M.data.X j)^2

theorem gap_unit {i j : I} (h : i≠j) : IsUnit (M.gap i j) := (M.safe.gap i j h).pow _

def gap_rep (a : ∀ i, B.C 0 (M.env i)) (i j : I) : B.C 2 (M.gap i j) :=
  B.sq (B.sub (a (.X i)) (a (.X j)))

def pair (a : ∀ i, B.C 0 (M.env i)) (i j : I) (ne : i≠j)
    (q : B.C 2 (M.inv (M.gap i j))) : B.Pair 8 (M.k (basis i+basis j)) := by
  apply Budget.Pair.cast (M.agree.pair _ _ ne)
  let v := B.sub (a (.Y i)) (a (.Y j))
  let u := B.sub (a (.X i)) (a (.X j))
  let l := B.plus (B.sq v) (B.times (B.times (a .a₁) v) u)
  let r := B.times (B.plus (B.add (a .a₂) (a (.X i))) (a (.X j))) (B.sq u)
  let c := a (.cp i j)
  exact ⟨B.up c (by decide), B.up (B.times (B.times c (B.minus l r)) q) (by decide)⟩

def fractions : (Frac.budget M.env).ReadyAt 8 (Curve.cubic M.W) M.k M.inv where
  coefs := M.coefs (B := Frac.budget M.env) Frac.atom
  single := M.single (B := Frac.budget M.env) Frac.atom
  pair i j ne :=
    let d : Frac M.env 2 (M.gap i j) := M.gap_rep (B := Frac.budget M.env) Frac.atom i j
    M.pair (B := Frac.budget M.env) Frac.atom _ _ ne
      (d.flip (M.valid _ (M.gap_unit ne)))
  ie sm d := Frac.flip d (M.valid _ (M.admiss _ sm))
  idet s t d := Frac.up (Frac.flip d (M.valid _ (M.admiss.det M.family s t))) (by omega)

def frac {v : I → ℤ} (k : ℕ) (t : Ready v k) : Frac M.env (8+9*k) (M.k v).e :=
  (M.fractions.recipe M.family M.valid M.admiss t.val k t.property).e

end Model
end ECDLP.Clear
