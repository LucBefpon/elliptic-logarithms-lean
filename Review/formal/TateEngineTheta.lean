import Review.formal.TateEngine
import Review.formal.TateAnchors

/-!
# Scalar schedules for truncated theta values
Only the value of a character at one is an input. All negative powers
use the certified inverse routine. No product stores the full array
of coefficients, even for the two-variable chart.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset
noncomputable section
variable {R : Type} [CommRing R] {H n m : Nat}

namespace Engine
variable (e : Engine R H) {p q : Char R}

def rev (a : e.C n (p 1)) : e.C (n+1) (p.rev 1) := e.inverse a (p.inv 1)

def times (a : e.C n (p 1)) (b : e.C m (q 1)) :
    e.C (max n m+1) ((p*q) 1) := e.mul a b

def scale2 (a : e.C n (p 1)) : e.C (n+1) ((p.scale 2) 1) :=
  e.cast (p.natPow 1 2) (e.sq a)

def delta (a : e.C n (p 1)) : e.C (n+2) p.delta :=
  e.up (e.sub a (e.rev a)) (by omega)

end Engine

theorem prod_eq (t : Trunc R) (u : R) (l : Nat) :
    t.prod u l=∏ j ∈ range l, (1-t.q^(j+1)*u) := by
  induction l with
  | zero => simp [Trunc.prod]
  | succ l ih => rw [Trunc.prod,prod_range_succ,ih]

theorem euler (t : Trunc R) (l : Nat) : t.prod 1 l=t.E l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Trunc.prod,Trunc.E,ih,mul_one]

structure Source (e : Engine R H) (n : Nat) (t : Trunc R) where
  prec : t.H=H
  nome : e.C n t.q

namespace Source
variable {e : Engine R H} {t : Trunc R} (z : Source e n t)
    {u : R} {p q s : Char R}

def up (h : n≤m) : Source e m t := ⟨z.prec,e.up z.nome h⟩

def product (a : e.C m u) : e.C (max n m+4) (t.prod u t.H) := by
  apply e.cast (prod_eq _ _ _).symm
  apply e.prod (by rw [z.prec]; omega)
  intro j hj
  have h : j+1≤H+4 := by rw [z.prec] at hj; omega
  exact e.up (e.sub e.one (e.mul (e.pow z.nome h) a)) (by omega)

def invE : e.C (n+5) (t.invE t.H) := by
  have a : e.C (n+4) (t.E t.H) :=
    e.cast (euler _ _) (e.up (z.product e.one) (by omega))
  exact e.inverse a (t.cancel_invE _)

def c : e.C (n+6) t.c := e.cube z.invE

def half (a : e.C n (p 1)) : e.C (n+9) (t.half p) := by
  apply e.cast (t.half_factor p).symm
  let b := e.scale2 a
  let l := z.product (e.rev b)
  let r := z.product b
  let u := e.mul (e.mul l r) (e.sq z.invE)
  exact e.up (e.mul (e.delta a) u) (by omega)

def E2 (a : e.C n (p 1)) : e.C (n+10) (t.E2 p) := e.sq (z.half a)

def D (a : e.C n (p 1)) (b : e.C n (q 1)) : e.C (n+12) (t.D p q) := by
  let y := z.up (Nat.le_add_right n 2)
  let l := y.half (e.up (e.times a b) (by omega))
  let r := y.half (e.up (e.times a (e.rev b)) (by omega))
  exact e.up (e.mul l r) (by omega)

def four (a : e.C n (p 1)) (b : e.C n (q 1)) (c : e.C n (s 1)) :
    e.C (n+15) (t.four p q s) := by
  let y := z.up (Nat.le_add_right n 2)
  let w := e.up c (Nat.le_add_right n 2)
  let l := y.D (e.up (e.times a b) (by omega)) w
  let r := y.D (e.up (e.times a (e.rev b)) (by omega)) w
  exact e.up (e.mul l r) (by omega)

end Source
end
end ECDLP.Tate.Schedule
