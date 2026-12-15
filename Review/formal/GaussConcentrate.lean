import Review.formal.GaussShort
import Review.formal.GaussNormalize

/-!
# A short horizontal axis after a symplectic transformation

For this geometric argument an arbitrary finite word suffices. An
efficient transform of a completed frame is furnished by Packet.reduce.
-/

noncomputable section
namespace ECDLP.Gauss
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Frame
theorem undo (F : Frame ι) (m : Move ι) :
    ∃ l : List (Move ι), (F.walk l).move m = F := by
  cases m with
  | one i =>
    refine ⟨[.one i,.one i,.one i],?_⟩
    have p : ((((F.rotate i).rotate i).rotate i).rotate i).p = F.p := by
      ext j k
      by_cases e : j=i
      · simp [Frame.rotate,e]
      · simp [Frame.rotate]
    have q : ((((F.rotate i).rotate i).rotate i).rotate i).q = F.q := by
      ext j k
      by_cases e : j=i
      · simp [Frame.rotate,e]
      · simp [Frame.rotate]
    exact congrArg₂ Frame.mk p q
  | all => exact ⟨[.all,.all,.all], by simp [Frame.move]⟩
  | shear K hk =>
    refine ⟨[.shear (-K) (by rw [transpose_neg,hk])],?_⟩
    simp [Frame.move]

theorem preimage {G : Frame ι} (hi : G.Isotropic) (hp : G.Primitive) (l : List (Move ι)) :
    ∃ F : Frame ι, F.Isotropic ∧ F.Primitive ∧ F.walk l = G := by
  induction l with
  | nil => exact ⟨G,hi,hp,rfl⟩
  | cons m l ih =>
    obtain ⟨F,hF,pF,e⟩ := ih
    obtain ⟨r,hr⟩ := F.undo m
    exact ⟨F.walk r,hF.walk r,pF.walk r,by rw [walk_cons, hr,e]⟩
end Frame

namespace Metric
theorem single_axis (H : Matrix ι ι ℂ) (i : ι) (k : ℝ) :
    lengthSq H (Pi.single i k) 0 = k^2 * (H.map re)⁻¹ i i := by
  simp only [lengthSq, mulVec_zero, add_zero, zero_dotProduct, single_dotProduct]
  rw [show ((H.map re)⁻¹ *ᵥ Pi.single i k) i = (H.map re)⁻¹ i i * k from
    dotProduct_single _ k i]
  ring

theorem horiz (H : Matrix ι ι ℂ) {F : Frame ι} {i c : ι}
    (hq : ∀ j, F.q j c = 0) (hp : ∀ j, j ≠ i → F.p j c = 0) :
    gram H F c c = (F.p i c:ℝ)^2 * (H.map re)⁻¹ i i := by
  have a : (fun j => (F.p j c:ℝ)) = Pi.single i (F.p i c:ℝ) := by
    funext j
    by_cases e : j=i
    · simp [e]
    · simp [e,hp j e]
  have b : (fun j => (F.q j c:ℝ)) = 0 := by funext j; simp [hq]
  rw [gram_axis, a,b,single_axis]
end Metric

namespace Packet
variable {s : Packet ι}

theorem short_axis (hs : s.Valid) (c : ι) :
    ∃ (l : List (Move ι)) (i : ι),
      0 < ((s.transform l).2.H.map re)⁻¹ i i ∧
      ((s.transform l).2.H.map re)⁻¹ i i ≤ 2*(Fintype.card ι:ℝ) := by
  obtain ⟨F,lo,hi⟩ := Metric.short hs c
  obtain ⟨l,i,hq,hp⟩ := F.concentrate c
  have k := keeps_transform hs F l
  rw [← k.invariant, Metric.horiz _ hq hp] at lo hi
  let a := (F.walk l).p i c
  have non : a ≠ 0 := by
    intro e
    unfold a at e
    simp [e] at lo
  have lb : 1 ≤ (a:ℝ)^2 := by
    have abs : 1 ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs non
    nlinarith [sq_abs (a:ℝ)]
  have pos := pos_of_mul_pos_right lo (sq_nonneg _)
  exact ⟨l,i,pos, (le_mul_of_one_le_left pos.le lb).trans hi⟩

end Packet
end ECDLP.Gauss

