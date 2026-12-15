import Review.formal.GaussSelector
import Review.formal.GaussBitEnvelope

/-!
# The deterministic word satisfies the packet reduction interface

The rational lattice reduction and scalar word are functions of the
input. No existence oracle for either appears in the final theorem.
-/
namespace ECDLP.Gauss.Frame
open Matrix
open DLog.FastMatrix (integerDet integerDet_eq integerAdjugate integerAdjugate_eq tabulate tabulate_eq)
open scoped Matrix
variable {d : ℕ} {F : Frame (Fin d)}


def fuel (d B : ℕ) := (maxDet d B).log2+1
def lengthCap (d B : ℕ) := maxMoves d B + d
def probeCap (d B : ℕ) := (d+1)^d + fuel d B * (d+1)^2

def selectWithCost (F : Frame (Fin d)) (B : ℕ) : Choice d :=
  let a := probe nonsingular d F
  let k := (a.path.getD []).map Move.one
  let w := descentChoice (fuel d B) (F.eval k)
  ⟨k++w.word,a.probes+w.probes⟩

def select (F : Frame (Fin d)) (B : ℕ) := (F.selectWithCost B).word

theorem selectCost (F : Frame (Fin d)) (B : ℕ) :
    (F.selectWithCost B).probes ≤ probeCap d B :=
  Nat.add_le_add (probe_cost _ _ _) (descentCost _ _)

theorem select_spec (h : F.Isotropic) (hp : F.Primitive) {B : ℕ} (hb : F.Bounded B) :
    let l := F.select B
    l.length ≤ lengthCap d B ∧
      (∀ m ∈ l, Move.Small (maxShear d B) m) ∧
      (∀ m ∈ l, m ≠ Move.all) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det := by
  obtain ⟨lr,nz⟩ := firstRotations_spec h hp
  let r := F.firstRotations
  let t := fuel d B
  let k := r.map Move.one
  let G := F.walk k
  have hi : G.Isotropic := h.walk _
  have bnd : G.Height (maxDet d B) := by
    simpa only [Fintype.card_fin] using (hb.rotations r).height
  have ht : |G.q.det| < (2:ℤ)^t := by
    refine lt_of_le_of_lt bnd.1 ?_
    exact_mod_cast Nat.lt_log2_self (n:=maxDet d B)
  obtain ⟨lw,sw,hw⟩ := descent_spec hi nz bnd t ht
  let p := (descentChoice t G).word
  have scal : ScalarWord (maxShear d B) (k++p) := (scalar_rotations _ r).append sw
  have endw : (F.walk (k++p)).q = 0 := by rw [walk_append]; exact hw
  have sel : F.select B = k++p := by
    change k++(descentChoice t (F.eval k)).word = _
    rw [eval_eq]
  rw [sel]
  refine ⟨?_,fun m e => (scal m e).1,fun m e => (scal m e).2,endw,(hp.walk _).unit_of_zero endw⟩
  rw [List.length_append, show k.length = r.length from List.length_map _]
  change r.length + p.length ≤ d+3*t+d
  rw [Nat.add_assoc]
  exact Nat.add_le_add lr lw

end ECDLP.Gauss.Frame

namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {d : ℕ} {s : Packet (Fin d)} {F : Frame (Fin d)}

theorem selected (hs : s.Valid) (hf : s.Good F) {B : ℕ} (hb : F.Bounded B) :
    let l := F.select B
    l.length ≤ Frame.lengthCap d B ∧
      (∀ m ∈ l, Move.Small (Frame.maxShear d B) m) ∧
      (∀ m ∈ l, m ≠ Move.all) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
      (s.transform l).1 ≠ 0 ∧ (s.result F l).Valid ∧
      s.theta = (s.transform l).1 * (s.result F l).theta ∧
      (s.result F l).H.map re = (gram s.H F)⁻¹ ∧
      (s.result F l).AxisDecay ∧ (s.result F l).Decay := by
  let l := F.select B
  obtain ⟨ll,sl,sc,q,u⟩ := Frame.select_spec hf.1 hf.2.1 hb
  have k := keeps_transform hs F l
  let P := (F.walk l).p
  have ut : IsUnit (Pᵀ).det := by rw [det_transpose]; exact u
  have g : (s.transform l).2.H.map re = asR P * (gram s.H F)⁻¹ * (asR P)ᵀ := by
    rw [← k.invariant]
    exact gram_final k.valid.2 k.valid.1 q u
  have inv : (asR P)ᵀ * asR (Pᵀ)⁻¹ = 1 := by
    rw [show (asR P)ᵀ = asR Pᵀ by rw [asR,RingHom.mapMatrix_apply,
       RingHom.mapMatrix_apply,transpose_map], ← map_mul,mul_nonsing_inv _ ut,map_one]
  have inv' := congrArg transpose inv
  rw [transpose_mul,transpose_transpose,transpose_one] at inv'
  have e : (s.result F l).H.map re = (gram s.H F)⁻¹ := by
    rw [result, basis_re, g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv', one_mul,
      Matrix.mul_assoc, inv, mul_one]
  have v : (s.result F l).Valid := k.valid.basis ut
  have a := axis_decay hf v e
  exact ⟨ll,sl,sc,q,u,k.nonzero,v,k.exact_sum.trans (congrArg _ (theta_basis _ ut)),e,a,a.decay⟩

end ECDLP.Gauss.Packet

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}


open ECDLP.Gauss.Metric

def word (w : QV d) (M : QMat d) (A : ℕ) :=
  (frame w M).select (Packet.cap d A)

theorem selected {s : Packet (Fin d)} {w : QV d} {M : QMat d} {A : ℕ} (hs : s.Valid)
    (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Matches s w M) (ha : s.Controls A) :
    let B := Packet.cap d A
    let F := frame w M
    let l := word w M A
    s.Good F ∧ F.Bounded B ∧ nodes d (start w M) ≤ d * (32*(2*d+1))^(2*d) ∧
    (F.selectWithCost B).probes ≤ Frame.probeCap d B ∧
    l.length ≤ Frame.lengthCap d B ∧
    (∀ m ∈ l, Move.Small (Frame.maxShear d B) m) ∧ (∀ m ∈ l, m ≠ Move.all) ∧
    (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
    (s.transform l).1 ≠ 0 ∧ (s.result F l).Valid ∧
    s.theta = (s.transform l).1 * (s.result F l).theta ∧
    (s.result F l).H.map Complex.re = (gram s.H F)⁻¹ ∧
    (s.result F l).AxisDecay ∧ (s.result F l).Decay := by
  have hg := good hw hm h
  have hb := Packet.bounded_frame hs hg ha
  rw [Fintype.card_fin] at hb
  exact ⟨hg,hb,(construction d (regular hw hm)).2,Frame.selectCost _ _,Packet.selected hs hg hb⟩

end ECDLP.Gauss.Quotient.Ambient
