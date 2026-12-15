import Review.formal.TateLaurentTransmit

/-!
# Linking the charged numerator calls to a scalar histogram
Out-of-bounds query indices produce zero directly. Even a label at a
zero of a representative admits an eager complete sample run.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Integer Laurent FourierBox Finset
noncomputable section
variable {w : Budget} {I : Type} [Fintype I] {q H n D L : Nat} [Fact q.Prime]

theorem sum_congr (base : ZMod q) {f z : Nat → Nat → Int}
    (e : ∀ j≤L, ∀ k<2*L+1, f j k=z j k) :
    Deform.sampleSum L base 16 f=Deform.sampleSum L base 16 z := by
  simp only [Deform.sampleSum,Interpolation.loop_eq,zero_add,Histogram.extract,
    Histogram.gather_eq]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h : ∑ k ∈ range (2*L+1), f j k=∑ k ∈ range (2*L+1), z j k :=
    Finset.sum_congr rfl fun k hk =>
      e j (Nat.le_of_lt_succ (mem_range.mp hj)) k (mem_range.mp hk)
  rw [h]

namespace Batch
variable {g : TableOracle} {u : Job I w.dim} {V : Inputs I (ZMod q) H}
  (c : Batch w g V u n D) (s : ZMod q)
  (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a)

def packed (j k : Nat) :=
  if h : j≤labels I H q ∧ k<period I H q then (c.transmit s a ha b h.1 h.2).val else 0

theorem packed_eq (j : Nat) (hj : j≤labels I H q) (k : Nat) (hk : k<period I H q) :
    c.packed s a ha b j k=samples (u:=u) (V:=V) (g:=g) s a b j k := by
  rw [packed,dite_eq_left (And.intro hj hk),Run.ok]

def accumulator :
    Register (work q) (span (w.dim+a.length*4) H) 8 26
      (V.read (asOracle g) (layout w.dim a) (lower H a b u.lo) (length H a b u.B)
        (u.expr a b) s).val := by
  have lim := c.fit.keys
  rw [ZMod.card] at lim
  let z := fun i => (c.sample s i).val
  let r := gather small (period_le c.fit) (Run.generator w c.lim).val (c.packed s a ha b)
    fun j hj k hk => by
      rw [c.packed_eq _ _ _ _ j hj k hk]
      exact c.signed _ _ ha b _ _
  let t := tally (P:=span (w.dim+a.length*4) H) (keys c.enum) small (lim.trans small) z
  refine Register.cast ?_ (t.mark r)
  unfold Inputs.read Deform.read
  rw [Run.ok,sum_congr (Aux.base q) (c.packed_eq s a ha b)]
  have eq : z=fun i => (V.pos i).eval s := funext fun i => (c.sample s i).ok
  simp only [eq,tally_zero]
  by_cases hz : ∀ i ∈ univ, (V.pos i).eval s≠0
  · rw [ite_eq_left hz,ite_eq_left hz]; rfl
  rw [ite_eq_right hz,ite_eq_right hz]; simp

def scalar :
    Run w 7847 (31465+w.reserve)
      (V.read (asOracle g) (layout w.dim a) (lower H a b u.lo) (length H a b u.B)
        (u.expr a b) s) := by
  let r := Run.integer w 7839 (31417+w.reserve) (c.accumulator s a ha b)
    (work_mono c.lim) (c.span_le a ha) (by decide)
  refine ⟨(r.val:ZMod q),?_,r.time,r.space,r.mag,r.time_le,?_,r.mag_le⟩
  · rw [r.ok]; simp
  exact r.space_le.trans (by omega)

end Batch
end
end ECDLP.Tate.Schedule.LaurentReader
