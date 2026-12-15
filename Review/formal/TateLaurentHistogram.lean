import Review.formal.TateLaurentOutput
import Review.formal.TateCRTFold

/-!
# Signed numerator and histogram register bounds
An accurate Fourier numerator is bounded even when the Laurent
representative vanishes at the label or an oracle argument is outside
the useful branch. The box-size parameter affects the bit lengths only.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Finset Integer
variable {N P q H d T : Nat} {I : Type} [Fintype I]

def work (q : Nat) := 2*(q*q+q*(q*(2*q)))+q+8

theorem work_le : work q ≤ (q+8)^4 := by
  unfold work
  nlinarith [Nat.zero_le (q^4), Nat.zero_le (q^3), Nat.zero_le (q^2)]

theorem small : q≤work q := by unfold work; omega

theorem period_le [Fact q.Prime] (fit : Fit I (ZMod q) H) :
    Laurent.period I H q≤work q := by
  have k := fit.keys
  have m := fit.cap
  rw [ZMod.card] at k m
  unfold Laurent.period Laurent.labels Deform.bound work
  rw [card_univ]
  have b := Nat.mul_le_mul (Nat.sub_le q 1) m
  have c := Nat.mul_le_mul k (Nat.mul_le_mul (Nat.sub_le q 1) (Nat.mul_le_mul_left 2 m))
  omega

def span (d H : Nat) := 16*((2*H+3)^d+1)

theorem numerator {o : FourierBox.Oracle} (ok : FourierBox.Accurate o)
    (lo B : Laurent.Vec (Fin d)) (sides : ∀ i, 0<B i ∧ B i≤2*(H:Int)+3)
    (pos : 0<T) (F : Laurent.Vec (Fin d) → Int) (j a : Nat) :
    (o lo B T F j a).natAbs ≤ span d H := by
  let r := Polar.phase F T j a
  let S := Poisson.box lo B
  have card : S.card≤(2*H+3)^d := by
    unfold S Poisson.box
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : Fin d, (2*H+3) := by
        apply Finset.prod_le_prod
        intro i _
        have := sides i
        rw [Poisson.strip,Int.card_Ico]
        omega
      _ = _ := by simp
  have lim : ‖∑ y ∈ S, r.twist y‖ ≤ (S.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [Quadratic.unit_twist]
  have h := abs_le.mp (ok lo B T F j a pos (fun i => (sides i).1))
  have b := abs_le.mp ((Complex.abs_re_le_norm _).trans lim)
  have c : (S.card:ℝ) ≤ (((2*H+3)^d:Nat):ℝ) := by exact_mod_cast card
  change _ ∧ _ at h
  have l : |(o lo B T F j a:ℝ)| ≤ 16*((((2*H+3)^d:Nat):ℝ)+1) := by
    unfold r S at b
    unfold S at c
    rw [abs_le]
    constructor <;> linarith
  have l' : |o lo B T F j a| ≤ (span d H:Int) := by
    unfold span
    exact_mod_cast l
  have := abs_le.mp l'
  omega

def histogram (term : Nat → Int) (len : T≤N) (bound : ∀ a<T, (term a).natAbs≤P) :
    Register N P 4 14 (Histogram.extract T 16 term) := by
  let z := Register.sum (p:=P) (f:=term) (d:=0) (k:=1) len fun i hi =>
    Register.read (term i) (by unfold Integer.size; have := bound i hi; omega)
  let two : Register N P 0 1 2 := Register.lit _ (by unfold Integer.size; omega)
  let sixteen : Register N P 0 1 16 := Register.lit _ (by unfold Integer.size; omega)
  let t := Register.nat (p:=P) T len
  unfold Histogram.extract
  rw [Histogram.gather_eq, zero_add]
  exact ((two.mul z).add (sixteen.mul t)).div ((two.mul sixteen).mul t)

end ECDLP.Tate.Schedule.LaurentReader
