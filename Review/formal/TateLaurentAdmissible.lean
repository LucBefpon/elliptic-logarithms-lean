import Review.formal.TateLaurentRadix

/-!
# Exact input restrictions for the numerical solver
The dimension limit refers to the public digit dimension, before four
coordinates per gate are appended. All transmitted rationals have the
same denominator. No positivity or nonsingularity of the matrix occurs.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Laurent FourierBox

structure Admissible (d N : Nat) {m : Nat} (lo B : Vec (Fin m)) (T : Nat)
    (p : ECDLP.Quadratic (Fin m)) : Prop where
  dim : m≤13*d
  positive : 0<T
  period : T≤work N
  box : ∀ i, |lo i|≤(work N:Int) ∧ 0<B i ∧ B i≤(work N:Int)
  numerator : ∀ x : Probe.Part (Fin m), ∃ y : Int, y.natAbs<2*T ∧ x.rational p=(y:ℚ)/T
  matrix : ∀ i j, 0≤p.A i j ∧ p.A i j<2
  linear : ∀ i, 0≤p.b i ∧ p.b i<1
  offset : 0≤p.c ∧ p.c<1

namespace Admissible
variable {d N M m : Nat} {lo B : Vec (Fin m)} {T : Nat}
  {p : ECDLP.Quadratic (Fin m)}

theorem mono (a : Admissible d N lo B T p) (h : N≤M) : Admissible d M lo B T p := by
  refine ⟨a.dim,a.positive,a.period.trans (work_mono h),?_,a.numerator,
    a.matrix,a.linear,a.offset⟩
  intro i
  have := a.box i
  have := work_mono h
  omega

end Admissible

namespace Batch
noncomputable section
variable {w : Budget} {I : Type} [Fintype I] {q H n D : Nat} [Fact q.Prime]
  {g : TableOracle} {u : Job I w.dim} {V : Inputs I (ZMod q) H}
  (c : Batch w g V u n D) (s : ZMod q) (a : Gates)
  (ha : a ∈ Marker.code u.tree) (b : Choice a) {j k : Nat}
  (hj : j≤labels I H q) (hk : k<period I H q)

theorem admissible :
    Admissible w.dim w.scans (lower H a b u.lo ∘ (layout w.dim a).symm)
      (length H a b u.B ∘ (layout w.dim a).symm) (period I H q)
      (Probe.phase (c.probes s a ha b) (c.index_bound hj) (c.freq_bound hk)
        (period_le c.fit)) := by
  rw [Probe.phase_eq]
  have pos : 0<period I H q := Nat.succ_pos _
  have v := Polar.small (Polar.twisted (Probe.form V s u a b) j k) pos
  exact ⟨(c.shape a ha).1,pos,(period_le c.fit).trans (work_mono c.lim),
    c.box a ha b,fun x => ⟨_,x.bound pos,x.value⟩,v.1,v.2.1,v.2.2⟩

end
end Batch
end ECDLP.Tate.Schedule.LaurentReader
