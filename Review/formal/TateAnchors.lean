import Review.formal.TateGenerator

/-!
# Two deterministic anchors in the universal outer jet ring
The same generator as for the starting nodes can be used, and overlap
with a node causes no difficulty.
-/
namespace ECDLP.Tate.Path
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
variable {K : Type} [Field K] (g : Kˣ) {m H : Nat}

def carrier (H : Nat) : Char (Jet (Jet K H) H) :=
  ((Char.powers g).map Jet.C).map Jet.C

theorem carrier_unit {j : Int} (z : j≠0) (lt : j.natAbs<orderOf g) :
    IsUnit (1-carrier g H j) := by
  apply Jet.unit
  apply Jet.unit
  simp only [map_sub,map_one,carrier,←Char.map_val,Jet.const_C]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (short g z lt).symm)

def source (H : Nat) (room : 6<orderOf g) : (universal K H).Anchors where
  a := carrier g H
  b := (carrier g H).scale 2
  ia := outerInv ((universal K H).E2 (carrier g H))
  ib := outerInv ((universal K H).E2 ((carrier g H).scale 2))
  id := outerInv ((universal K H).D (carrier g H) ((carrier g H).scale 2))
  unitA := outerInv_eq _ (Trunc.E2_unit _ _ (carrier_unit g (by decide) (by omega)))
  unitB := outerInv_eq _ (Trunc.E2_unit _ _ (carrier_unit g (j:=4) (by decide) (by omega)))
  unitD := by
    apply outerInv_eq
    apply Trunc.D_unit
    · rw [Char.mul_val]
      change IsUnit (1-carrier g H 2*carrier g H 4)
      rw [←Char.add]
      exact carrier_unit _ (by decide) (by omega)
    · rw [Char.mul_val,Char.rev_val]
      change IsUnit (1-carrier g H 2*carrier g H (-4))
      rw [←Char.add]
      exact carrier_unit _ (by decide) (by omega)

def make (H : Nat) (pos : 1≤H) (room : 6<orderOf g) (W : Affine K)
    (i : K) (u : 12*i=1) : Stage K H where
  W := W
  i := i
  u := u
  positive := pos
  source := source g H room

theorem room6 (h : 8*2^m<orderOf g) : 6<orderOf g := by
  have : 0<(2:Nat)^m := pow_pos (by decide) _
  omega

end
end ECDLP.Tate.Path
