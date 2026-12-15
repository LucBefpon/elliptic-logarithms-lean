import Review.formal.TateLaurentBits
import Review.formal.GaussGrowth

/-!
# Uniform growth of the auxiliary prime scan
All precision choices precede the auxiliary-prime search. The exponential
in the support rank and the polynomial in the search range are bounded
separately. Neither bound charges an exponential in the field bit size.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Growth
set_option autoImplicit false
open Clear Clear.Radix Parameters GroupReduction.RadixBox Gauss.Growth

def price (b m : Nat) := 8+9*(m+2+precision b)+9*level b+3+3*dim b+2*dim b

def exponent (b m : Nat) := 20*m+55+2*price b m

def scan (b m : Nat) :=
  let mass := 2^exponent b m
  let H := Measure.rate 2 m*mass+1
  let bits := cardBits b+Measure.rate b m*mass
  let raw := 16+8*2^m+H+(H+4)*H+H*(H*H)+Inversion.outerBound H
  let cut := raw+bits+branchBound m H (2^price b m)+Laurent.allowance m H+4
  SignedCRT.span cut bits

theorem single_scan (b : Nat) : (single b Laurent.allowance).scans=scan b (2*dim b) := by
  simp only [Plan.scans,Plan.cut,Plan.raw,Plan.bits,Plan.H,Plan.B,Plan.power,Model.budget,
    Model.height,Model.bill,Model.gateCost,Model.cost,single,Axis,Fintype.card_fin]
  rfl

theorem pair_scan (b : Nat) : (pair b Laurent.allowance).scans=scan b (4*dim b) := by
  simp only [Plan.scans,Plan.cut,Plan.raw,Plan.bits,Plan.H,Plan.B,Plan.power,Model.budget,
    Model.height,Model.bill,Model.gateCost,Model.cost,pair,Axes,Axis,Fintype.card_sum,
    Fintype.card_fin,show 2*dim b+2*dim b=4*dim b by omega]
  rfl

variable {ι : Type*} {s : Scale ι} {m : ι → Nat}

theorem dim_width {b : Nat} (hb : 0<b) : dim b≤2*width b :=
  (Nat.le_mul_of_pos_right _ (show 0<bits b from Nat.succ_pos _)).trans (dimension hb)

theorem large {b m : Nat} (hb : 0<b) (hm : m≤4*dim b) :
    exponent b m≤1140*width b := by
  have := dim_width hb
  have := width_pos b
  unfold exponent price precision level
  omega

set_option exponentiation.threshold 1200 in
theorem power (h : ∀ i, m i≤4*dim (s.bits i)) {r : ι → Nat}
    (u : ∀ i, r i≤exponent (s.bits i) (m i)) : Subexp s (fun i => 2^r i) := by
  refine ⟨1140,fun i => ?_⟩
  change _ ≤ (2^s.clock i)^1140
  rw [←pow_mul,Nat.mul_comm _ 1140]
  exact Nat.pow_le_pow_right (by decide) ((u i).trans ((large (s.positive i) (h i)).trans (Nat.mul_le_mul_left _ (s.paced i))))

theorem allowance {H : ι → Nat} (a : Subexp s m) (h : Subexp s H) :
    Subexp s (fun i => Laurent.allowance (m i) (H i)) := by
  let n := Bound.lit s.exp
  have k := (n 2).add (a.add (a.mul a))
  have c := ((h.add (n 4)).pow 11).add (n 1)
  exact (((h.mul ((n 6).mul h)).add
    ((k.mul (c.mul h)).add (c.add (k.mul (((n 2).mul c).mul h))))).add h).add (n 1)

theorem rate {f : ι → Nat} (a : Subexp s m) (v : Subexp s f) :
    Subexp s (fun i => Measure.rate (f i) (m i)) := by
  let n := Bound.lit s.exp
  exact (n 4).add (((n 4).mul v).add (((n 2).mul
    (((n 2).mul ((n 8).mul (v.add (n 1)))).add (n 1))).mul a))

theorem outer {H : ι → Nat} (v : Subexp s H) :
    Subexp s (fun i => Inversion.outerBound (H i)) := by
  have i := (v.mul v).add (v.mul (v.add (v.mul (v.add v))))
  exact i.add (v.mul i)

end ECDLP.Tate.Schedule.LaurentReader.Growth
