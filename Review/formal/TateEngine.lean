import Review.formal.TateScalarInverse

/-!
# A common cost alphabet for one and two jet variables
A grade is fifty scalar ranks. This accommodates every basic operation
on either layer, including product interpolation, unit inversion and a
complete one-variable equation solve. Calls at grade n have scalar rank
at most 50n.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset
noncomputable section

structure Engine (R : Type) [CommRing R] (H : Nat) where
  C : Nat → R → Type
  cast : ∀ {n x y}, x=y → C n x → C n y
  up : ∀ {n m x}, C n x → n≤m → C m x
  lit : ∀ v : Fin 1025, C 0 (v.val:R)
  neg : ∀ {n x}, C n x → C (n+1) (-x)
  add : ∀ {n m x y}, C n x → C m y → C (max n m+1) (x+y)
  sub : ∀ {n m x y}, C n x → C m y → C (max n m+1) (x-y)
  mul : ∀ {n m x y}, C n x → C m y → C (max n m+1) (x*y)
  pow : ∀ {n l x}, C n x → l≤H+4 → C (n+1) (x^l)
  prod : ∀ {n l} {f : Nat → R}, l≤H+4 → (∀ j, j<l → C n (f j)) →
    C (n+1) (∏ j ∈ range l, f j)
  inverse : ∀ {n x y}, C n x → x*y=1 → C (n+1) y

def grade (n : Nat) := 50*n

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H : Nat}
    (room : Room K H)

def base : Engine (Jet K H) H where
  C n x := View K H (grade n) x
  cast := View.cast
  up a h := View.up a (Nat.mul_le_mul_left _ h)
  lit v := View.cast (map_natCast Jet.C v.val) (View.lit _)
  neg a := a.neg.up (by unfold grade; omega)
  add a b := (a.add b).up (by unfold grade; omega)
  sub a b := (a.sub b).up (by unfold grade; omega)
  mul a b := (a.mul room b).up (by unfold grade; omega)
  pow a h := (a.pow room h).up (by unfold grade; omega)
  prod h f := (View.product room h f).up (by unfold grade; omega)
  inverse a h := (a.inverse room h).up (by unfold grade; omega)

def outer : Engine (Jet (Jet K H) H) H where
  C n x := Tensor K H (grade n) x
  cast := Tensor.cast
  up a h := Tensor.up a (Nat.mul_le_mul_left _ h)
  lit v := Tensor.cast (map_natCast Jet.C v.val)
    (Tensor.C (View.cast (map_natCast Jet.C v.val) (View.lit _)))
  neg a := a.neg.up (by unfold grade; omega)
  add a b := (a.add b).up (by unfold grade; omega)
  sub a b := (a.sub b).up (by unfold grade; omega)
  mul a b := (a.mul room b).up (by unfold grade; omega)
  pow a h := (a.pow room h).up (by unfold grade; omega)
  prod h f := (Tensor.product room h f).up (by unfold grade; omega)
  inverse a h := (a.inverse room h).up (by unfold grade; omega)

variable {n : Nat} {x : Jet K H} {F : Jet (Jet K H) H}

def read (x : K) : (base room).C 0 (Jet.C x) := View.lit _

def first : (base room).C 0 Jet.X := View.X

def lift (a : (base room).C n x) : (outer room).C n (Jet.C x) := Tensor.C a

def second : (outer room).C 0 Jet.X := Tensor.X

def solve (a : (outer room).C n F) : (base room).C (n+1) (Path.argument F) :=
  (Tensor.argument room a).up (by unfold grade; omega)

def tail (a : (base room).C n x) : (base room).C n (Path.tail x) :=
  View.tail a

namespace Engine
variable {R : Type} [CommRing R] (e : Engine R H) {v : R}

def zero : e.C 0 0 := e.cast (by simp) (e.lit 0)
def one : e.C 0 1 := e.cast (by simp) (e.lit 1)
def two : e.C 0 2 := e.cast (by simp) (e.lit 2)
def three : e.C 0 3 := e.cast (by simp) (e.lit 3)
def four : e.C 0 4 := e.cast (by simp) (e.lit 4)

def sq (a : e.C n v) : e.C (n+1) (v^2) := e.pow a (by omega)
def cube (a : e.C n v) : e.C (n+1) (v^3) := e.pow a (by omega)

end Engine
end
end ECDLP.Tate.Schedule
