import Review.formal.TateView

/-!
# Scalar access to a nested jet
A second variable uses a second interpolation scan, retaining only
its current label, running accumulator and the inner working storage.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {H n m j l : Nat} {x y : Jet (Jet K H) H}

def Tensor (K : Type) [Field K] [Fintype K] [DecidableEq K] (H n : Nat)
    (x : Jet (Jet K H) H) :=
  ∀ j, View K H n (Jet.coeff x j)

namespace Tensor
local instance inner : Nontrivial (Jet K H) := Series.nontrivial

def cast (h : x=y) (a : Tensor K H n x) : Tensor K H n y :=
  fun j => View.cast (congrArg (fun v => Jet.coeff v j) h) (a j)

def up (a : Tensor K H n x) (h : n≤m) : Tensor K H m x := fun j => (a j).up h

def low (a : ∀ j, j≤H → View K H n (Jet.coeff x j)) : Tensor K H n x :=
  fun j => if h : j≤H then a j h else
    View.cast (Series.high _ (by omega)).symm (View.zero.up (Nat.zero_le _))

def C {r : Jet K H} (a : View K H n r) : Tensor K H n (Jet.C r) :=
  low fun j hj => by
    rw [Series.constant _ hj]
    split
    · exact a
    exact View.zero.up (Nat.zero_le _)

def X : Tensor K H 0 Jet.X :=
  low fun j hj => by
    rw [Series.variableX hj]
    split
    · exact View.one
    exact View.zero

def one : Tensor K H 0 1 := cast (map_one Jet.C) (C View.one)

def constant (a : Tensor K H n x) : View K H n (Jet.const x) :=
  View.cast (Jet.coeff_zero _) (a 0)

def neg (a : Tensor K H n x) : Tensor K H (n+1) (-x) :=
  low fun j hj => View.cast (Series.neg _ hj).symm (a j).neg

def add (a : Tensor K H n x) (b : Tensor K H m y) : Tensor K H (max n m+1) (x+y) :=
  low fun j hj => View.cast (Series.add _ _ hj).symm ((a j).add (b j))

def sub (a : Tensor K H n x) (b : Tensor K H m y) : Tensor K H (max n m+1) (x-y) :=
  low fun j hj => View.cast (Series.sub _ _ hj).symm ((a j).sub (b j))

def mul (room : Room K H) (a : Tensor K H n x) (b : Tensor K H m y) :
    Tensor K H (max n m+3) (x*y) :=
  low fun j hj => View.cast (Series.mul _ _ hj).symm
    (View.sum (l:=j+1) (by have := room.loops; omega) (fun i _ => (a i).mul room (b (j-i))))

def sum {f : Nat → Jet (Jet K H) H} (h : l≤Fintype.card K)
    (a : ∀ i, i<l → Tensor K H n (f i)) :
    Tensor K H (n+1) (∑ i ∈ range l, f i) :=
  low fun j hj => View.cast (Series.sum _ _ hj).symm (View.sum h (fun i hi => a i hi j))

def value (room : Room K H) (a : Tensor K H n x) (u : K) :
    View K H (n+4) ((Jet.rep x).eval (Jet.C u)) :=
  View.cast (Series.value _ _).symm <| View.sum (l:=H+1) (by have := room.loops; omega)
    (fun i hi => ((a i).mul room (View.cast (map_pow Jet.C u i)
      (View.C ((Scalar.read u).pow (j:=i) (by have := room.loops; omega))))).up (by omega))

def recover (room : Room K H) {f : K → Jet K H} (a : ∀ u, View K H n (f u)) (j : Nat) :
    View K H (n+5) (Inversion.recover Jet.C j f) :=
  by
    let r := Fintype.card K-1-j
    let g : Kˣ → Jet K H := fun u => Jet.C ((u:K)^r) * f u
    have t (u : Kˣ) : View K H (n+3) (g u) :=
      ((View.C ((Scalar.read (u:K)).pow (j:=r) (by unfold r; omega))).mul room (a u)).up (by omega)
    exact (View.scan (f:=g) t).neg

def product (room : Room K H) {f : Nat → Jet (Jet K H) H} (h : l≤H+4)
    (a : ∀ i, i<l → Tensor K H n (f i)) :
    Tensor K H (n+17) (∏ i ∈ range l, f i) :=
  low fun j hj => by
    rw [Series.product Jet.C room _ h hj]
    exact recover room (fun u => View.product room h (fun i hi => (a i hi).value room u)) j

def pow (room : Room K H) (a : Tensor K H n x) (h : l≤H+4) :
    Tensor K H (n+17) (x^l) :=
  cast (by rw [prod_const,card_range])
    (product room (f:=fun _ => x) h (fun _ _ => a))

def geometric (room : Room K H) (a : Tensor K H n x) :
    Tensor K H (n+18) (Inversion.geometric H x) :=
  sum (l:=H+1) (by have := room.loops; omega)
    (fun i hi => a.pow room (l:=i) (by omega))

def inv (room : Room K H) (a : Tensor K H n x) :
    Tensor K H (n+41) (Path.outerInv x) := by
  let b : Tensor K H (n+15) (Jet.C (Path.inv (Jet.const x))) := C (a.constant.inv room)
  exact (b.mul room ((one.sub (b.mul room a)).geometric room)).up (by omega)

def inverse (room : Room K H) (a : Tensor K H n x) (h : x*y=1) :
    Tensor K H (n+41) y := by
  have u := IsUnit.of_mul_eq_one y h
  exact cast (u.mul_left_cancel ((Path.outerInv_eq _ u).trans h.symm)) (a.inv room)

end Tensor
end
end ECDLP.Tate.Schedule
