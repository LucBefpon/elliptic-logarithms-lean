import Review.formal.TateTransferNode
import Review.formal.LiftChart

/-!
# Enumerating all transfer ranges from one counter
A sign is read as a binary digit and a signed support mask as a ternary
digit. The other branch of Places encodes an ordered pair in row-major
order. Only an explicit numbering of the input axes is required.
-/
namespace ECDLP.Tate.Schedule.Transfer
set_option autoImplicit false
open ECDLP.Clear
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K]
    {H power : Nat}

abbrev Enumeration (I : Type) [Fintype I] := Fin (Fintype.card I) ≃ I

namespace Enumeration
variable (u : Enumeration I)

def places : Enumeration (Places I) :=
  let v : Fin (3^Fintype.card I) ≃ (I → Fin 3) :=
    finFunctionFinEquiv.symm.trans (Equiv.arrowCongr u (Equiv.refl _))
  let p : Fin (Fintype.card I*Fintype.card I) ≃ (I×I) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr u u)
  (finCongr (by simp [Places])).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr v p))

def signs : Enumeration (I → Bool) :=
  (finCongr (show Fintype.card (I → Bool)=2^Fintype.card I by simp)).trans
    (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr u finTwoEquiv))

theorem digit {r m : Nat} (j : Fin (r^m)) (i : Fin m) :
    (finFunctionFinEquiv.symm j i).val=j.val/r^i.val%r := rfl

end Enumeration

structure Capacity (I K : Type) [Fintype I] [DecidableEq I] [Fintype K] (H power : Nat) :
    Prop where
  inner : H+1≤Fintype.card K
  axes : Fintype.card I≤Fintype.card K
  signs : Fintype.card (I → Bool)≤Fintype.card K
  places : Fintype.card (Places I)≤Fintype.card K
  power : power≤Fintype.card K
  scale : scaleBound (Fintype.card I)≤Fintype.card K

namespace Capacity
omit [Field K] in
theorem make (pos : 0<H) (pw : 0<power)
    (big : branchBound (Fintype.card I) H power<Fintype.card K-1) :
    Capacity I K H power := by
  unfold branchBound at big
  have sp : 0<scaleBound (Fintype.card I) := Nat.two_pow_pos _
  have a := Nat.le_mul_of_pos_right (Fintype.card I) pos
  have b := Nat.le_mul_of_pos_left (scaleBound (Fintype.card I)*H) pw
  have c := Nat.le_mul_of_pos_right (scaleBound (Fintype.card I)) pos
  have d := Nat.le_mul_of_pos_right power (Nat.mul_pos sp pos)
  have s : scaleBound (Fintype.card I)≤Fintype.card K := by omega
  refine ⟨by omega,by omega,?_,?_,by omega,s⟩
  · simp only [Fintype.card_fun,Fintype.card_bool]
    exact (Nat.pow_le_pow_right (by decide : 0<2)
      (show Fintype.card I≤20*Fintype.card I+54 by omega)).trans s
  exact (places_card I).trans ((Nat.pow_le_pow_right (by decide : 0<2)
    (show 2*Fintype.card I+1≤20*Fintype.card I+54 by omega)).trans s)

omit [Field K] in
theorem narrow (h : Capacity I K H power) :
    4^Fraction.depth I≤radix K^3 := by
  have r : scaleBound (Fintype.card I)≤radix K :=
    h.scale.trans (by unfold radix; omega)
  apply le_trans _ (Nat.pow_le_pow_left r 3)
  unfold scaleBound Fraction.depth Model.base
  rw [show 4=(2:Nat)^2 by decide,←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Capacity
end ECDLP.Tate.Schedule.Transfer
