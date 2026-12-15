import Review.formal.TateTensor

/-!
# A ranked scalar schedule for nilpotent inversion
The reciprocal is evaluated at the current field label. The normalization
uses a second call to the same sampled moment and a bounded geometric
sum. The rank increment of a complete implicit solve is at most 42,
independent of the precision and field.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H n : Nat}

namespace Scalar
variable (room : Room K H) {a : Nat → K} {i : K}
  (c : ∀ j, Scalar K n (a j)) (b : Scalar K n i)

def reciprocalAt (x : K) : Scalar K (n+8) (Inversion.reciprocalAt H a i x) := by
  have h : H+1≤Fintype.card K := by have := room.loops; omega
  let d : Scalar K (n+3) (∑ j ∈ range (H+1), a (j+1)*x^j) :=
    sum h (fun j hj => ((c (j+1)).mul ((read x).pow (j:=j) (by omega))).up (by omega))
  exact (b.mul (((read 1).sub (b.mul d)).geometric h)).up (by omega)

def sampledS (G : K → K) (g : ∀ x, Scalar K 0 (G x)) :
    Scalar K (n+16) (Inversion.sampledS (RingHom.id K) H a i G) := by
  have h : H+1≤Fintype.card K := by have := room.loops; omega
  apply sum h
  intro j hj
  let l : Scalar K (n+2) ((-a 0)^j) := (c 0).neg.pow (by omega)
  let r : Scalar K (n+14) (Interpolation.recover j
      (fun x => G x * Inversion.reciprocalAt H a i x^j)) :=
    extract (fun x => ((g x).mul ((reciprocalAt room c b x).pow (j:=j) (by omega))).up
      (by omega)) j
  exact (l.mul r).up (by omega)

def sampled : Scalar K (n+20) (Inversion.sampled (RingHom.id K) H a i) := by
  have h : H+1≤Fintype.card K := by have := room.loops; omega
  let l := sampledS room c b id read
  let r := sampledS room c b (fun _ => 1) (fun _ => read 1)
  exact (l.mul (((read 1).sub r).geometric h)).up (by omega)

def stream {a : Nat → Nat → K} {i : Nat → K}
    (c : ∀ j l, Scalar K n (a j l)) (b : ∀ j, Scalar K n (i j)) (j : Nat) :
    Scalar K (n+27) (Inversion.stream H a i j) := by
  have h : H+1≤Fintype.card K := by have := room.loops; omega
  unfold Inversion.stream
  exact extract (fun x => sampled room (fun k => label h (c k) x) (label h b x)) j

end Scalar
namespace Tensor
variable (room : Room K H) {F : Jet (Jet K H) H}

def revert (a : Tensor K H n F) {i : Jet K H} (b : View K H n i) :
    View K H (n+27) (Inversion.revert F i) :=
  View.low fun j hj => Scalar.cast (Inversion.stream_eq F i room.inner room.outer hj)
    (Scalar.stream room a b j)

def argument (a : Tensor K H n F) : View K H (n+42) (Path.argument F) :=
  revert room (a.up (Nat.le_add_right n 15)) ((a 1).inv room)

end Tensor
end
end ECDLP.Tate.Schedule
