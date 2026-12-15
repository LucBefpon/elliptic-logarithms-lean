import Review.formal.NumericalPublic
import Review.formal.TateLazyController

/-!
# Coverage of the table charge in the actual signed-register program
Each exposed frequency uses only the table and the two vectors. This
proof links the metered result to the transmitted signed integer, and
not just to a new accuracy predicate.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss.Growth
variable (D : Reduction)

def callback (b : ℕ) : Tate.Schedule.LaurentReader.Price :=
  let q := publicPrice D b
  ⟨q.time+1,q.space+1,Nat.succ_pos _,Nat.succ_pos _⟩

theorem callback_growth {ι : Type} (s : Scale ι) :
    Subexp s (fun i => Tate.Schedule.LaurentReader.duration (s.bits i) (callback D (s.bits i))) ∧
    Poly s (fun i => Tate.Schedule.LaurentReader.hold (s.bits i) (callback D (s.bits i))) ∧
    Poly s (fun i => (publicPrice D (s.bits i)).word) := by
  have r := growth_public D s
  exact ⟨Tate.Schedule.LaurentReader.Growth.duration (z:=fun i => callback D (s.bits i))
      (r.time.add (Bound.lit _ 1)),
    Tate.Schedule.LaurentReader.Growth.hold (z:=fun i => callback D (s.bits i))
      (r.space.add (Bound.lit _ 1)),r.word⟩
end ECDLP.Numerics.Cost

namespace ECDLP.Tate.Schedule.LaurentReader.Batch
set_option autoImplicit false
open Laurent Numerics Numerics.Cost FourierBox
noncomputable section
variable {w : Budget} {I : Type} [Fintype I] {q H n R : Nat} [Fact q.Prime]
  {u : Job I w.dim} {V : Inputs I (ZMod q) H}
  (c : Batch w sharp V u n R) (s : ZMod q) (a : Gates)
  (ha : a ∈ Marker.code u.tree) (b : Choice a) {j k : Nat}
  (hj : j≤labels I H q) (hk : k<period I H q)
  (D : Reduction) (B : ℕ)

def actual := publicRun D B (lower H a b u.lo ∘ (layout w.dim a).symm)
  (length H a b u.B ∘ (layout w.dim a).symm)
  (Probe.phase (c.probes s a ha b) (c.index_bound hj) (c.freq_bound hk) (period_le c.fit))

theorem actual_paid (hd : w.dim = Parameters.dim B) (hl : w.scans ≤ limit B)
    (ht : (callback D B).time ≤ w.time) (hs : (callback D B).space ≤ w.space) :
    Paid (actual c s a ha b hj hk D B) (c.transmit s a ha b hj hk).val
      (w.cost 7815) (w.space+31285) (publicPrice D B).word := by
  have h := c.admissible s a ha b hj hk
  conv at h => arg 1; rw [hd]
  have e := public_paid D h hl
  have t : (publicPrice D B).time ≤ w.cost 7815 :=
    (Nat.le_succ _).trans (ht.trans (w.time_le _))
  have z : (publicPrice D B).space ≤ w.space+31285 :=
    (Nat.le_succ _).trans (hs.trans (Nat.le_add_right _ _))
  apply Paid.output (Paid.up e t z le_rfl)
  rw [(c.transmit s a ha b hj hk).ok,Probe.phase_eq]
  rfl

end
end ECDLP.Tate.Schedule.LaurentReader.Batch
