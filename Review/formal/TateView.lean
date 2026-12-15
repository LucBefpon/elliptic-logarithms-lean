import Review.formal.TateSeries

/-!
# Scalar access to a single jet variable
A View is a program family indexed by the requested coefficient. Its
definition bounds every individual call, including reads beyond order H.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {H n m j l : Nat} {x y : Jet K H}

def View (K : Type) [Field K] [Fintype K] [DecidableEq K] (H n : Nat) (x : Jet K H) :=
  ∀ j, Scalar K n (Jet.coeff x j)

namespace View

def cast (h : x=y) (a : View K H n x) : View K H n y := fun j =>
  (a j).cast (congrArg (fun v => Jet.coeff v j) h)

def up (a : View K H n x) (h : n≤m) : View K H m x := fun j => (a j).up h

def low (a : ∀ j, j≤H → Scalar K n (Jet.coeff x j)) : View K H n x :=
  fun j => if h : j≤H then a j h else
    Scalar.cast (Series.high _ (by omega)).symm ((Scalar.read 0).up (Nat.zero_le _))

def C {r : K} (a : Scalar K n r) : View K H n (Jet.C r) :=
  low fun j hj => by
    rw [Series.constant _ hj]
    split
    · exact a
    exact (Scalar.read 0).up (Nat.zero_le _)

def X : View K H 0 Jet.X :=
  low fun j hj => by
    rw [Series.variableX hj]
    split <;> exact Scalar.read _

def lit (r : K) : View K H 0 (Jet.C r) := C (Scalar.read _)

def one : View K H 0 1 := cast (map_one Jet.C) (lit 1)
def zero : View K H 0 0 := cast (map_zero Jet.C) (lit 0)

def constant (a : View K H n x) : Scalar K n (Jet.const x) :=
  (a 0).cast (Jet.coeff_zero _)

def tail (a : View K H n x) : View K H n (Path.tail x) :=
  low fun j hj => by
    rw [Path.tail,Jet.coeff_mk _ hj,coeff_divX]
    exact a (j+1)

def neg (a : View K H n x) : View K H (n+1) (-x) :=
  low fun j hj => Scalar.cast (Series.neg _ hj).symm (a j).neg

def add (a : View K H n x) (b : View K H m y) : View K H (max n m+1) (x+y) :=
  low fun j hj => Scalar.cast (Series.add _ _ hj).symm ((a j).add (b j))

def sub (a : View K H n x) (b : View K H m y) : View K H (max n m+1) (x-y) :=
  low fun j hj => Scalar.cast (Series.sub _ _ hj).symm ((a j).sub (b j))

def mul (room : Room K H) (a : View K H n x) (b : View K H m y) :
    View K H (max n m+2) (x*y) :=
  low fun j hj => Scalar.cast (Series.mul _ _ hj).symm
    (Scalar.sum (m:=j+1) (by have := room.loops; omega) (fun i _ => (a i).mul (b (j-i))))

def sum {f : Nat → Jet K H} (h : l≤Fintype.card K) (a : ∀ i, i<l → View K H n (f i)) :
    View K H (n+1) (∑ i ∈ range l, f i) :=
  low fun j hj => Scalar.cast (Series.sum _ _ hj).symm (Scalar.sum h (fun i hi => a i hi j))

def scan {f : Kˣ → Jet K H} (a : ∀ i, View K H n (f i)) :
    View K H (n+1) (∑ i, f i) :=
  low fun j hj => Scalar.cast (Series.sum _ _ hj).symm (Scalar.scan (fun i => a i j))

def value (room : Room K H) (a : View K H n x) (u : K) :
    Scalar K (n+3) ((Jet.rep x).eval u) :=
  Scalar.cast (Inversion.label_eq _ _) (Scalar.label (by have := room.loops; omega) a u)

def product (room : Room K H) {f : Nat → Jet K H} (h : l≤H+4)
    (a : ∀ i, i<l → View K H n (f i)) :
    View K H (n+8) (∏ i ∈ range l, f i) :=
  low fun j hj => by
    rw [Series.product (RingHom.id K) room _ h hj]
    exact Scalar.extract (f:=fun u => ∏ i ∈ range l, (Jet.rep (f i)).eval u)
      (fun u => Scalar.prod (h.trans room.loops) (fun i hi => (a i hi).value room u)) j

def pow (room : Room K H) (a : View K H n x) (h : l≤H+4) :
    View K H (n+8) (x^l) :=
  cast (by rw [prod_const,card_range])
    (product room (f:=fun _ => x) h (fun _ _ => a))

def geometric (room : Room K H) (a : View K H n x) :
    View K H (n+9) (Inversion.geometric H x) :=
  sum (l:=H+1) (by have := room.loops; omega)
    (fun i hi => a.pow room (l:=i) (by omega))

def inv (room : Room K H) (a : View K H n x) : View K H (n+15) (Path.inv x) := by
  let b : View K H (n+1) (Jet.C (Jet.const x)⁻¹) := C a.constant.inv
  exact (b.mul room ((one.sub (b.mul room a)).geometric room)).up (by omega)

def inverse (room : Room K H) (a : View K H n x) (h : x*y=1) : View K H (n+15) y := by
  have u := IsUnit.of_mul_eq_one y h
  exact cast (u.mul_left_cancel ((Path.inv_eq _ u).trans h.symm)) (a.inv room)

end View
end
end ECDLP.Tate.Schedule
