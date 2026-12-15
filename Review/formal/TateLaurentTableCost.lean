import Review.formal.TateLaurentTable

/-!
# Time and workspace of numerical input preparation
For each entry recompute only a constant number of polarization probes.
The auxiliary table has d²+d+1 signed numerators over one denominator
and two integer vectors specifying the box. The external charge covers
one fully tabulated numerical call as well as any scalar read.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Probe
set_option autoImplicit false
open Integer Finset Laurent
variable {d N j a T : Nat} {F : Vec (Fin d) → Int}

def store (d : Nat) := cells d+2*d+16

theorem store_mono {m : Nat} (h : d≤m) : store d≤store m := by
  unfold store cells
  have := Nat.mul_le_mul h h
  omega

variable (r : Probes N F) (hj : j≤N) (ha : a≤N) (len : T≤N)

def elapsed (t : Nat) :=
  t+2*d*(t+1)+4+∑ i, ((slot r hj ha len i).elapsed t+4)

def peak (s : Nat) :=
  store d + max s (univ.sup fun i => (slot r hj ha len i).peak s)

def magnitude := univ.sup fun i => (slot r hj ha len i).magnitude

theorem elapsed_le (h : d≤N) (t : Nat) (ht : 1≤t) :
    elapsed r hj ha len t≤fan N^24*t := by
  have l := Nat.le_mul_of_pos_left t
    (show 0<fan N^22 by exact Nat.pow_pos Register.fan_pos)
  let u := fan N^22*t
  have p : 1≤u := ht.trans l
  have e (i : Fin (cells d)) (_ : i ∈ univ) : (slot r hj ha len i).elapsed t+4≤5*u := by
    have a : (slot r hj ha len i).elapsed t≤u :=
      (packetEntry r hj ha len ((address d).symm i)).time t ht
    omega
  have k := sum_le_card_nsmul _ _ _ e
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at k
  have w : 5+4*d+5*cells d≤fan N^2 := by
    unfold cells fan
    nlinarith [Nat.mul_le_mul h h]
  have y : t+1≤2*u := by omega
  calc
    _ ≤ u+2*d*(2*u)+4*u+cells d*(5*u) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l (Nat.mul_le_mul_left _ y))
        (by omega)) k
    _ = (5+4*d+5*cells d)*u := by ring
    _ ≤ fan N^2*u := Nat.mul_le_mul_right _ w
    _ = _ := by unfold u; rw [←mul_assoc,←pow_add]

theorem peak_le (s : Nat) (hs : 1≤s) :
    peak r hj ha len s≤s+132+store d := by
  have e : (univ.sup fun i => (slot r hj ha len i).peak s) ≤ s+6*22 :=
    Finset.sup_le fun i _ => (packetEntry r hj ha len ((address d).symm i)).live s hs
  unfold peak
  omega

set_option exponentiation.threshold 8192 in
theorem mag_le : magnitude r hj ha len ≤ size N 0^7200 :=
  Finset.sup_le fun i _ => (packetEntry r hj ha len ((address d).symm i)).mag

end ECDLP.Tate.Schedule.LaurentReader.Probe
