import Review.formal.TateEnginePoint
import Review.formal.TateModel

/-!
# Arithmetic input and sign-weight schedules
The same lift supplies the clearing environmental variables and each
branch weight. No linear-system solve over the sign choices is used.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open ECDLP.Clear
noncomputable section
variable {I K : Type} [Field K] [Fintype K] [DecidableEq K] {H m : Nat}
    {room : Room K H} {p : Path.Stage K H} {a : I → Path.Node K}

structure Branch (room : Room K H) (p : Path.Stage K H) (a : I → Path.Node K)
    extends Start room p where
  initial : ∀ i, Scalar K 1 (a i).h

def branch (room : Room K H) (g : Kˣ) (pos : 1≤H) (bound : 8*2^m<orderOf g)
    (rank : I → Nat) (lt : ∀ i, rank i<m) (W : WeierstrassCurve.Affine K)
    (i : K) (u : 12*i=1) :
    Branch room (Path.make g H pos (Path.room6 g bound) W i u) (Path.nodes g bound rank lt) :=
  ⟨beginPath room g pos (Path.room6 _ bound) W i u, fun j => node g bound _ (lt j)⟩

namespace Branch
variable (b : Branch room p a) (d : Curve.Data I K) (sign : I → Bool)

def weightPath (room : Room K H) (x : K) : (base room).C 3 (Path.weight H x) :=
  let e := base room
  e.add e.one (e.mul (first room) (e.sub (read room x) e.one))

def input (k : Key I) :
    (base room).C 154 (Clear.input p.target (p.data a d sign) k) := by
  let e := base room
  cases k with
  | a₁ => exact e.up (Target.a₁ room p) (by decide)
  | a₂ => exact e.up (Target.a₂ room p) (by decide)
  | a₃ => exact e.up (Target.a₃ room p) (by decide)
  | a₄ => exact e.up (Target.a₄ room p) (by decide)
  | a₆ => exact e.up (Target.a₆ room p) (by decide)
  | X i => exact e.up (Initial.X room p (b.initial i) (d.X i)) (by decide)
  | Y i => exact b.Y (b.initial i) (d.X i) (sign i)
  | c i => exact e.up (weightPath room (d.c i)) (by decide)
  | cp i j => exact e.up (weightPath room (d.cp i j)) (by decide)

def targetY (room : Room K H) (p : Path.Stage K H) (a : I → Path.Node K)
    (d : Curve.Data I K) (i : I) : (base room).C 0 (p.base a d (.Y i)) := by
  rw [p.base_eq]
  exact read room (d.Y i)

def weight (i : I) :
    (base room).C 156 ((p.signs a d i).w (sign i)) := by
  let e := base room
  let w := b.initial i
  let y := targetY room p a d i
  let denom := e.inverse (b.T w (d.X i) true) (Path.inv_eq _ (p.T_unit _ _ true))
  cases sign i
  · exact e.mul (e.sub (b.Y w (d.X i) true) y) denom
  exact e.mul (e.sub y (b.Y w (d.X i) false)) denom

def argument (i : I) : (base room).C 138 (p.args a d.X sign i 1) :=
  b.arg (b.initial i) (d.X i) (sign i)

variable [Fintype I] [DecidableEq I] (ha : Path.Independent a)
    (sym : ∀ i j, d.cp i j=d.cp j i) (rank : I → Nat) (inj : Function.Injective rank)

def env (k : Key I) : (base room).C 154 ((p.model a d sign ha sym rank inj).env k) :=
  b.input d sign k

end Branch
end
end ECDLP.Tate.Schedule
