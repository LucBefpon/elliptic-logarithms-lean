import Review.formal.AuxGenerator
import Review.formal.LiftBasis
import Review.formal.TateSeries

/-!
# Explicit precision plan for the reduction
The final allowance is a bound supplied by the unscaled Laurent routine.
It may depend on the jet order, and is fixed before choosing a prime.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Tate

structure Plan (I : Type) [Fintype I] where
  k : ℕ
  l : ℕ
  d : ℕ
  c : ℕ
  n : ℕ
  extra : ℕ → ℕ
  pick : Lattice.Picker I
  rank : I → ℕ
  lt : ∀ i, rank i < Fintype.card I
  inj : Function.Injective rank

namespace Plan
variable {I : Type} [Fintype I] (p : Plan I)

def B := Model.budget I p.k p.l p.d
def power := 2^Model.bill I p.k p.l p.d
def H := Measure.rate 2 (Fintype.card I)*p.B+1
def bits := p.c+Measure.rate p.n (Fintype.card I)*p.B
def raw := 16+8*2^Fintype.card I+p.H+(p.H+4)*p.H+p.H*(p.H*p.H)+Inversion.outerBound p.H
def cut := p.raw+p.bits+branchBound (Fintype.card I) p.H p.power+p.extra p.H+4
def scans := SignedCRT.span p.cut p.bits
abbrev Prime := Entry p.cut p.bits

variable [DecidableEq I]

omit [DecidableEq I] in
theorem room : Room I p.cut p.bits p.H p.k p.l p.d p.c p.n := by
  constructor
  · exact Nat.le_succ _
  · exact le_rfl
  · unfold cut;omega
  · change branchBound _ _ p.power + 1 ≤ _
    unfold cut;omega

omit [DecidableEq I] in
theorem sample_room (e : p.Prime) :
    p.extra p.H < e.q-1 ∧ 12 < e.q ∧ 8*2^Fintype.card I < e.q-1 := by
  have h := e.lo
  unfold cut raw at h
  omega

omit [DecidableEq I] in
theorem stage_room (e : p.Prime) : Schedule.Room e.F p.H := by
  have h := e.lo
  unfold cut raw at h
  constructor <;> rw [ZMod.card] <;> omega

omit [DecidableEq I] in
theorem order (e : p.Prime) : 8*2^Fintype.card I < orderOf (Aux.generator e.q) := by
  rw [Aux.order]
  exact (p.sample_room e).2.2

omit [DecidableEq I] in
theorem invertible (e : p.Prime) : (12:e.F)*(12:e.F)⁻¹=1 := by
  apply mul_inv_cancel₀
  intro h
  have z : ((12:ℕ):e.F)=0 := by simpa using h
  have dvd := (CharP.cast_eq_zero_iff e.F e.q 12).mp z
  exact (p.sample_room e).2.1.not_ge (Nat.le_of_dvd (by decide) dvd)

noncomputable section

def nodes (e : p.Prime) : I → Path.Node e.F :=
  Path.nodes (Aux.generator e.q) (p.order e) p.rank p.lt

omit [DecidableEq I] in
theorem independent (e : p.Prime) : Path.Independent (p.nodes e) :=
  Path.independent _ (p.order e) p.rank p.lt p.inj

def stage (e : p.Prime) (W : WeierstrassCurve.Affine e.F) : Path.Stage e.F p.H :=
  Path.make (Aux.generator e.q) p.H (Nat.succ_pos _) (Path.room6 _ (p.order e))
    W _ (p.invertible e)

variable {R : Type} [CommRing R]

def reduce (L : BasisLift R p.n) (e : p.Prime) (x : e.F) := e.reduction x ∘ L.write

def curve (L : BasisLift R p.n) (e : p.Prime) (x : e.F)
    (W : WeierstrassCurve.Affine R) : WeierstrassCurve.Affine e.F :=
  let f := p.reduce L e x
  ⟨f W.a₁,f W.a₂,f W.a₃,f W.a₄,f W.a₆⟩

def data (L : BasisLift R p.n) (e : p.Prime) (x : e.F)
    (d : Curve.Data I R) : Curve.Data I e.F :=
  let f := p.reduce L e x
  ⟨f ∘ d.X,f ∘ d.Y,f ∘ d.c,fun i j => f (d.cp i j)⟩

def charts (L : BasisLift R p.n) (W : WeierstrassCurve.Affine R)
    (d : Curve.Data I R) (sym : ∀ i j, d.cp i j=d.cp j i) : Charts I p.cut p.bits p.H :=
  fun e x => Chart.fromStage (p.stage e (p.curve L e x W)) (p.nodes e) (p.data L e x d)
    (p.independent e) (fun i j => congrArg (p.reduce L e x) (sym i j)) p.rank p.inj

theorem endpoint (L : BasisLift R p.n) (W : WeierstrassCurve.Affine R)
    (d : Curve.Data I R) (sym : ∀ i j, d.cp i j=d.cp j i) (e : p.Prime) (z : e.F) :
    e.reduction z ∘ (L.write ∘ input W d) = (p.charts L W d sym e z).endpoint := by
  erw [charts,Chart.fromStage_eq]
  funext a
  cases a <;> rfl

end
end Plan
end ECDLP.Clear
