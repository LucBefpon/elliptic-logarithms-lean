import Review.formal.GaussTheta

/-!
# A uniform coordinate bound for the final Gaussian

The squared length of every saved primal column is at most envelope ι.
The dual energy controls each squared coordinate with that same factor.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix
open scoped Matrix

def envelope (ι : Type) [Fintype ι] : ℝ := ((Fintype.card ι : ℝ)+1)^2 * 2

variable {ι : Type} [Fintype ι]

def AxisDecay (s : Packet ι) : Prop := ∀ (x : ι → ℝ) (i : ι),
  (x i)^2 ≤ envelope ι * (x ⬝ᵥ s.H.map re *ᵥ x)

def Decay (s : Packet ι) : Prop := ∀ x : ι → ℝ,
  (∑ i, (x i)^2) ≤ (Fintype.card ι : ℝ) * envelope ι * (x ⬝ᵥ s.H.map re *ᵥ x)

theorem AxisDecay.decay {s : Packet ι} (h : s.AxisDecay) : s.Decay := by
  intro x
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h x i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem envelope_pos (ι : Type) [Fintype ι] : 0 < envelope ι := by
  unfold envelope
  positivity

end ECDLP.Gauss.Packet

