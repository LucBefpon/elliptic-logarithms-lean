import Review.formal.NumericalInput

/-! Isolate the packet proof from the potentially large frame calculation. -/
namespace ECDLP.Numerics
set_option autoImplicit false
open ECDLP.Gauss DLog.RationalInput DLog.Precision
open Complex Matrix

variable {d : ℕ}

def evaluateFrame (s : QPacket (Fin d)) (F : Frame (Fin d)) (B : ℕ) (a : ℕ → ℚ) (t : ℕ) :=
  let r := s.finish F (F.select B)
  block r.2 r.1 a (gain s) t

theorem frame_error (s : QPacket (Fin d)) (F : Frame (Fin d)) (B : ℕ) (a : ℕ → ℚ) (t : ℕ)
    (v : s.val.Valid) (g : s.val.Good F) (b : F.Bounded B)
    {A : ℂ} (ha : ‖A‖ ≤ 1) (ea : ∀ m, ‖A - (a m:ℂ)‖ ≤ eps m) :
    |(A*s.val.theta).re - (evaluateFrame s F B a t:ℝ)| ≤ eps t := by
  obtain ⟨_,_,sc,q,u,_,f,eq,_,dec,_⟩ := Packet.selected v g b
  obtain ⟨a₀,err⟩ := s.finish_eq v sc u
  have amp := gain_bound s v q u
  rw [←a₀] at f eq dec
  rw [eq]
  exact block_error _ f dec _ a _ t ha amp err ea

theorem frame_error_control (s : QPacket (Fin d)) (F : Frame (Fin d)) (K : ℕ) (a : ℕ → ℚ) (t : ℕ)
    (v : s.val.Valid) (g : s.val.Good F) (h : s.val.Controls K)
    {A : ℂ} (ha : ‖A‖ ≤ 1) (ea : ∀ m, ‖A - (a m:ℂ)‖ ≤ eps m) :
    |(A*s.val.theta).re - (evaluateFrame s F (Packet.cap d K) a t:ℝ)| ≤ eps t := by
  have b := Packet.bounded_frame v g h
  rw [Fintype.card_fin] at b
  exact frame_error _ _ _ _ _ v g b ha ea

end ECDLP.Numerics
