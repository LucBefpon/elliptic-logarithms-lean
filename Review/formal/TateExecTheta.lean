import Review.formal.TateEngineTheta
import Review.formal.TateExecEngine

/-!
# Erasing the semantic arguments from finite theta products
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {A R : Type} [CommRing R] {H m n : ℕ}

namespace Ops
variable (u : Ops A) (H : ℕ) (z : A)

def product (x : A) : A :=
  u.prod H fun j => u.sub (u.lit 1) (u.mul (u.pow z (j.val+1)) x)

def eulerInv : A := u.inv (u.product H z (u.lit 1))
def c : A := u.pow (u.eulerInv H z) 3
def half (x : A) : A :=
  let b := u.pow x 2
  let l := u.product H z (u.inv b)
  let r := u.product H z b
  let v := u.mul (u.mul l r) (u.pow (u.eulerInv H z) 2)
  u.mul (u.sub x (u.inv x)) v

def E2 (x : A) := u.pow (u.half H z x) 2

def D (x y : A) : A := u.mul (u.half H z (u.mul x y)) (u.half H z (u.mul x (u.inv y)))

def four (x y w : A) : A := u.mul (u.D H z (u.mul x y) w) (u.D H z (u.mul x (u.inv y)) w)

end Ops

namespace Forget
variable {e : Engine R H} {u : Ops A} (c : Forget e u)
    {p q s : Char R} {t : Trunc R} (z : Source e n t)

theorem rev (a : e.C n (p 1)) : c.out (e.rev a) = u.inv (c.out a) := c.inv _ _

theorem times (a : e.C n (p 1)) (b : e.C m (q 1)) :
    c.out (e.times a b) = u.mul (c.out a) (c.out b) := c.mul _ _

theorem scale2 (a : e.C n (p 1)) : c.out (e.scale2 a) = u.pow (c.out a) 2 :=
  (c.cast _ _).trans (c.sq _)

theorem delta (a : e.C n (p 1)) : c.out (e.delta a) = u.sub (c.out a) (u.inv (c.out a)) := by
  unfold Engine.delta
  erw [c.up,c.sub,c.rev]

theorem source_up (h : n≤m) : c.out (z.up h).nome = c.out z.nome := c.up _ _

theorem product {v : R} (a : e.C m v) :
    c.out (z.product a) = u.product H (c.out z.nome) (c.out a) := by
  unfold Source.product Ops.product
  erw [c.cast,c.prod]
  simp only [c.up,c.sub,c.one,c.mul,c.pow]
  exact congrArg (fun l => u.prod l fun j =>
    u.sub (u.lit 1) (u.mul (u.pow (c.out z.nome) (j.val+1)) (c.out a))) z.prec

theorem eulerInv : c.out z.invE = u.eulerInv H (c.out z.nome) := by
  unfold Source.invE Ops.eulerInv
  erw [c.inv,c.cast,c.up,c.product,c.one]

theorem normalization : c.out z.c = u.c H (c.out z.nome) := by
  unfold Source.c Ops.c
  erw [c.cube,c.eulerInv]

theorem half (a : e.C n (p 1)) :
    c.out (z.half a) = u.half H (c.out z.nome) (c.out a) := by
  unfold Source.half Ops.half
  dsimp only
  erw [c.cast,c.up,c.mul,c.delta,c.mul,c.mul,c.product,c.product,c.rev,c.scale2,c.sq,c.eulerInv]

theorem E2 (a : e.C n (p 1)) : c.out (z.E2 a) = u.E2 H (c.out z.nome) (c.out a) := by
  unfold Source.E2 Ops.E2
  erw [c.sq,c.half]

theorem D (a : e.C n (p 1)) (b : e.C n (q 1)) :
    c.out (z.D a b) = u.D H (c.out z.nome) (c.out a) (c.out b) := by
  unfold Source.D Ops.D
  dsimp only
  erw [c.up,c.mul,c.half,c.half,c.source_up,c.up,c.up,c.times,c.times,c.rev]

theorem corners (a : e.C n (p 1)) (b : e.C n (q 1)) (g : e.C n (s 1)) :
    c.out (z.four a b g) = u.four H (c.out z.nome) (c.out a) (c.out b) (c.out g) := by
  unfold Source.four Ops.four
  dsimp only
  erw [c.up,c.mul,c.D,c.D,c.source_up,c.up,c.up,c.up,c.times,c.times,c.rev]

end Forget
end ECDLP.Tate.Schedule.Exec
