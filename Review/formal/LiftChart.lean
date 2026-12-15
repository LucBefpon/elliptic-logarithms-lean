import Review.formal.LiftBranch
import Review.formal.TateModel

/-!
# From a coefficient reader for each sign to the endpoint sample

The path has degree two. It joins the nodal input to completely arbitrary
lifted data. The full deformation polynomial is never constructed. Its
low coefficients suffice to evaluate it at one.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Polynomial Finset

variable {I K Y : Type} [Field K] [DecidableEq I] [Fintype I] {H : ℕ}

structure Chart (I K : Type) [Field K] [DecidableEq I] (H : ℕ) where
  path : Key I → K[X]
  low : ∀ i, (path i).natDegree ≤ 2
  signs : Key.Signs ((Jet.mk : K[X] →+* Jet K H) ∘ path)
  model : (I → Bool) → Model I (Jet K H)
  env : ∀ s, (model s).env = Key.branch signs s

namespace Chart
open Tate.Path
noncomputable section

def fromStage (p : Stage K H) (a : I → Node K) (d : Tate.Curve.Data I K)
    (ha : Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → ℕ) (inj : Function.Injective rank) : Chart I K H where
  path := p.path a d
  low := p.low a d
  signs := p.signs a d
  model := fun s => p.model a d s ha sym rank inj
  env := fun s => p.env a d s ha sym rank inj

variable (a : Chart I K H)

def endpoint := evalRingHom 1 ∘ a.path

theorem fromStage_eq (p : Stage K H) (d : Tate.Curve.Data I K) (x : I → Node K)
    (ha : Independent x) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → ℕ) (inj : Function.Injective rank) :
    (fromStage p x d ha sym rank inj).endpoint = input p.W d :=
  funext (p.endpoint x d)

def branchWeight (s : I → Bool) (i : I) := (a.signs i).w (s i)

variable (pick : Tate.Lattice.Picker I) (power : ℕ) (s : Finset Y)
  (P : Y → Form (Key I)) (f : (I → Bool) → Y → Jet K H)

theorem specializes
    (value : ∀ z y, (P y).eval (a.model z).env =
      common pick (a.model z).env ^ power * f z y) :
    (Jet.mk (bundle s a.path P) : Jet K H) =
      ∑ z, (∏ i, a.branchWeight z i) * common pick (a.model z).env ^ power * ∑ y ∈ s, f z y := by
  rw [map_bundle]
  unfold bundle
  simp_rw [fun y => Key.signs a.signs (P y)]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro y _
  rw [←a.env,value,mul_assoc]
  rfl

variable [Fintype K] [DecidableEq K]

def recoverOne (box : (I → Bool) → ℕ → K) (z : I → Bool) (j : ℕ) :=
  Interpolation.recover j (scalar pick power H
    (fun i => Jet.coeff (a.branchWeight z i))
    (fun i => Jet.coeff ((a.model z).env i)) (box z))

def finish (box : (I → Bool) → ℕ → K) :=
  ∑ j ∈ range (H+1), ∑ z, a.recoverOne pick power box z j

theorem finish_eq {B : ℕ} (mass : ∀ y, (P y).mass ≤ B)
    (value : ∀ z y, (P y).eval (a.model z).env =
      common pick (a.model z).env ^ power * f z y)
    (height : Measure.rate 2 (Fintype.card I)*B ≤ H)
    (room : branchBound (Fintype.card I) H power < Fintype.card K-1)
    {box : (I → Bool) → ℕ → K}
    (box_eq : ∀ z j, j ≤ H → box z j = Jet.coeff (∑ y ∈ s, f z y) j) :
    a.finish pick power box = bundle s a.endpoint P := by
  let T := bundle s a.path P
  have degree : T.natDegree ≤ H := (low_path mass a.low).trans height
  have e : bundle s a.endpoint P = ∑ j ∈ range (H+1), T.coeff j := by
    rw [endpoint,←map_bundle]
    change T.eval 1 = _
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] using
      congrArg (Polynomial.eval 1) (T.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le degree))
  rw [e,finish]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [←Jet.coeff_mk T hj',show (Jet.mk T : Jet K H) = _ from a.specializes pick power s P f value]
  simp only [Jet.coeff,Jet.rep,map_sum,finsetSum_coeff]
  refine sum_congr rfl ?_
  intro z _
  refine Eq.trans ?_ (scalar_correct pick power (a.branchWeight z) (a.model z).env
    (∑ y ∈ s, f z y) hj' room)
  unfold recoverOne
  apply congrArg (Interpolation.recover j)
  funext t
  unfold scalar Tate.Inversion.atLabel
  congr 1
  exact sum_congr rfl fun l hl => congrArg (· * t^l)
    (box_eq z l (Nat.le_of_lt_succ (mem_range.mp hl)))

end
end Chart
end ECDLP.Clear
