import Review.formal.TateLaurentBatch

/-!
# A complete signed numerator call
The numerical oracle sees the vectors and the table at the current two
histogram indices. Every transmitted integer has magnitude at most twice
the chosen work bound. The answer can have many more bits.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Batch
set_option autoImplicit false
open Integer Laurent FourierBox
noncomputable section
variable {w : Budget} {I : Type} [Fintype I] {q H n D : Nat} [Fact q.Prime]
  {g : TableOracle} {u : Job I w.dim} {V : Inputs I (ZMod q) H}
  (c : Batch w g V u n D) (s : ZMod q)
  (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a)

def samples := V.stream (asOracle g) (layout w.dim a) (lower H a b u.lo)
    (length H a b u.B) (u.expr a b) s

include c ha in
theorem box (i : Fin (w.dim+a.length*4)) :
    |(lower H a b u.lo ∘ (layout w.dim a).symm) i|≤(work w.scans:Int) ∧
    0 < (length H a b u.B ∘ (layout w.dim a).symm) i ∧
    (length H a b u.B ∘ (layout w.dim a).symm) i ≤ (work w.scans:Int) := by
  have e := (c.valid.small a ha).shape c.valid.size b ((layout w.dim a).symm i)
  have := c.range
  have := c.lim
  have := five (q:=w.scans)
  simp only [Function.comp_apply]
  omega

include c ha in
theorem signed (j k : Nat) :
    (samples (u:=u) (V:=V) (g:=g) s a b j k).natAbs ≤ span (w.dim+a.length*4) H :=
  numerator c.oracle _ _ (fun i => ((c.valid.small a ha).shape c.valid.size b
    ((layout w.dim a).symm i)).2) (T:=period I H q) (Nat.succ_pos _) _ _ _

include c ha in
theorem span_le : span (w.dim+a.length*4) H ≤ w.big :=
  (span_mono (c.shape a ha).1 ((show H≤q by have := c.range; omega).trans c.lim)).trans
    (Nat.le_add_left ..)

variable {j k : Nat} (hj : j≤labels I H q) (hk : k<period I H q)

include c hj in
theorem index_bound : j≤work q := by
  have h := period_le c.fit
  unfold period at h
  omega

include c hk in
theorem freq_bound : k≤work q := hk.le.trans (period_le c.fit)

def transmit :
    Run w 7839 (31417+w.reserve) (samples (u:=u) (V:=V) (g:=g) s a b j k) := by
  let r := c.probes s a ha b
  let m := c.index_bound hj
  let l := c.freq_bound hk
  let z := period_le c.fit
  let lo := lower H a b u.lo ∘ (layout w.dim a).symm
  let B := length H a b u.B ∘ (layout w.dim a).symm
  refine ⟨Probe.call r m l z g lo B,Probe.call_eq ..,
    Probe.elapsed r m l z (w.cost 7815),Probe.peak r m l z (w.space+31285),
    max (Probe.magnitude r m l z) (span (w.dim+a.length*4) H),?_,?_,?_⟩
  · exact (Probe.elapsed_le r m l z (c.shape a ha).2 _ (w.positive _)).trans
      (w.stack (work_mono c.lim) (n:=24) (m:=7815))
  · apply (Probe.peak_le r m l z _ (by omega)).trans
    have e := Probe.store_mono (c.shape a ha).1
    unfold Budget.reserve
    omega
  · refine max_le ((Probe.mag_le r m l z).trans
      (w.mass (work_mono c.lim) (Nat.zero_le _) le_rfl)) ?_
    have e := w.mass (Nat.zero_le _) (c.span_le a ha) (by decide : 1≤7200)
    rw [pow_one] at e
    unfold Integer.size at e
    omega

end
end ECDLP.Tate.Schedule.LaurentReader.Batch
