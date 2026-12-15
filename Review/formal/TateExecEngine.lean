import Review.formal.TateEngine
import Review.formal.TateExecInverse

/-!
# A forgetful map for the ranked jet calculus

The syntax operations have no arguments in a semantic ring. The map
from a certified engine preserves each constructor, even under a fold.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] {H n m l : ℕ}

structure Ops (A : Type) where
  lit : Fin 1025 → A
  neg : A → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  pow : A → ℕ → A
  prod : ∀ l : ℕ, (Fin l → A) → A
  inv : A → A

structure Forget (e : Engine R H) (u : Ops A) where
  out : ∀ {n x}, e.C n x → A
  cast : ∀ {n x y} (h : x=y) (a : e.C n x), out (e.cast h a) = out a
  up : ∀ {n m x} (a : e.C n x) (h : n≤m), out (e.up a h) = out a
  lit : ∀ v, out (e.lit v) = u.lit v
  neg : ∀ {n x} (a : e.C n x), out (e.neg a) = u.neg (out a)
  add : ∀ {n m x y} (a : e.C n x) (b : e.C m y), out (e.add a b) = u.add (out a) (out b)
  sub : ∀ {n m x y} (a : e.C n x) (b : e.C m y), out (e.sub a b) = u.sub (out a) (out b)
  mul : ∀ {n m x y} (a : e.C n x) (b : e.C m y), out (e.mul a b) = u.mul (out a) (out b)
  pow : ∀ {n l x} (a : e.C n x) (h : l≤H+4), out (e.pow a h) = u.pow (out a) l
  prod : ∀ {n l} {f : ℕ → R} (h : l≤H+4) (a : ∀ i, i<l → e.C n (f i)),
    out (e.prod h a) = u.prod l (fun i => out (a i i.isLt))
  inv : ∀ {n x y} (a : e.C n x) (h : x*y=1), out (e.inverse a h) = u.inv (out a)

def simple (q H : ℕ) : Ops (Stream K) where
  lit v := Stream.lit H v.val
  neg := Stream.neg H
  add := Stream.add H
  sub := Stream.sub H
  mul := Stream.mul H
  pow := Stream.pow q H
  prod := Stream.prod q H
  inv := Stream.inv q H

def nested (q H : ℕ) : Ops (Grid K) where
  lit v := Grid.lit H v.val
  neg := Grid.neg H
  add := Grid.add H
  sub := Grid.sub H
  mul := Grid.mul H
  pow := Grid.pow q H
  prod := Grid.prod q H
  inv := Grid.inv q H

variable [Fintype K] [DecidableEq K] (room : Room K H)

noncomputable def simpleMap : Forget (base room) (simple (K:=K) (Fintype.card K) H) where
  out a := get a
  cast _ _ := rfl
  up _ _ := rfl
  lit _ := get_lit _
  neg a := get_neg a
  add a b := get_add a b
  sub a b := get_sub a b
  mul a b := get_mul room a b
  pow a h := get_pow room a h
  prod h a := get_prod room h a
  inv a h := get_inverse room a h

noncomputable def nestedMap : Forget (outer room) (nested (K:=K) (Fintype.card K) H) where
  out a := box a
  cast _ _ := rfl
  up _ _ := rfl
  lit v := by
    change box (Tensor.C (View.cast (map_natCast Jet.C v.val) (View.lit _))) = Grid.lit H _
    unfold Grid.lit
    erw [box_C,get_cast,get_lit]
  neg a := box_neg a
  add a b := box_add a b
  sub a b := box_sub a b
  mul a b := box_mul room a b
  pow a h := box_pow room a h
  prod h a := box_prod room h a
  inv a h := box_inverse room a h

theorem raw_read (x : K) : (simpleMap room).out (read room x) = Stream.lit H x := get_lit _
theorem raw_first : (simpleMap room).out (first room) = Stream.X H := get_X

theorem raw_lift {x : Jet K H} (a : (base room).C n x) :
    (nestedMap room).out (lift room a) = Grid.C H ((simpleMap room).out a) := box_C a

theorem raw_second : (nestedMap room).out (second room) = Grid.X H := box_X

theorem raw_solve {x : Jet (Jet K H) H} (a : (outer room).C n x) :
    (simpleMap room).out (solve room a) = Grid.argument (Fintype.card K) H ((nestedMap room).out a) :=
  get_argument room a

theorem raw_tail {x : Jet K H} (a : (base room).C n x) :
    (simpleMap room).out (tail room a) = Stream.tail H ((simpleMap room).out a) := get_tail a

namespace Forget
variable {e : Engine R H} {u : Ops A} (c : Forget e u) {v : R}

theorem zero : c.out e.zero = u.lit 0 := (c.cast _ _).trans (c.lit _)
theorem one : c.out e.one = u.lit 1 := (c.cast _ _).trans (c.lit _)
theorem two : c.out e.two = u.lit 2 := (c.cast _ _).trans (c.lit _)
theorem three : c.out e.three = u.lit 3 := (c.cast _ _).trans (c.lit _)
theorem four : c.out e.four = u.lit 4 := (c.cast _ _).trans (c.lit _)

theorem sq (a : e.C n v) : c.out (e.sq a) = u.pow (c.out a) 2 := c.pow a _
theorem cube (a : e.C n v) : c.out (e.cube a) = u.pow (c.out a) 3 := c.pow a _

end Forget
end ECDLP.Tate.Schedule.Exec
