import Review.formal.TateTransferSample
import Review.formal.LiftPlan

/-!
# One interpolated auxiliary residue
This specializes the evaluator directly to the public precision plan.
The only undecorated reads are control labels, lifted public inputs,
the selected generator, and the requested unscaled box coefficients.
-/
namespace ECDLP.Tate.Schedule.Transfer
set_option autoImplicit false
open ECDLP.Clear
noncomputable section
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (p : Plan I) (enum : Enumeration I) (L : BasisLift R p.n)
    (W : WeierstrassCurve.Affine R) (d : Curve.Data I R)
    (sym : ∀ i j, d.cp i j=d.cp j i) (box : BoxFeeds I p.cut p.bits)

theorem capacity (e : p.Prime) : Capacity I e.F p.H p.power := by
  refine Capacity.make (Nat.succ_pos _) (Nat.two_pow_pos _) ?_
  rw [ZMod.card]
  have a := p.room.sample
  have b := e.lo
  unfold Plan.power
  omega

def atPoint (e : p.Prime) (x : e.F) : Inputs (p.charts L W d sym e x) :=
  inputs (branch (p.stage_room e) (Aux.generator e.q) (Nat.succ_pos _) (p.order e)
    p.rank p.lt (p.curve L e x W) _ (p.invertible e)) (p.data L e x d)
      (p.independent e) (fun i j => congrArg (p.reduce L e x) (sym i j)) p.rank p.inj

def values : Entry.Values p.cut p.bits := fun e x =>
  (p.charts L W d sym e x).finish p.pick p.power (box e x)

def query (e : p.Prime) (j : Nat) : Word e.F 7817 (Fraction.depth I) :=
  Word.extract j fun x =>
    (atPoint p L W d sym e x).finish enum (capacity p e) p.pick (box e x)

theorem query_eq (e : p.Prime) (j : Nat) :
    (query p enum L W d sym box e j).run=Interpolation.recover j (values p L W d sym box e) := by
  simp only [query,Word.run_extract,Inputs.finish_eq]
  rfl

def fieldBudget (N : Nat) := (8*(N+2))^7820

def live (I : Type) [Fintype I] := 4*(7817+Fraction.depth I)+1

set_option exponentiation.threshold 8192 in
theorem query_bounds (e : p.Prime) (j : Nat) (t s : Nat) (ht : 1≤t) :
    let a := (query p enum L W d sym box e j).code
    a.elapsed t ≤ fieldBudget p.scans*t ∧ a.peak s ≤ live I+s := by
  let a := query p enum L W d sym box e j
  have f : radix e.F≤8*(p.scans+2) := by
    unfold radix
    rw [ZMod.card]
    have : e.q<p.scans := e.hi
    omega
  have h : a.code.time≤fieldBudget p.scans := by
    apply a.time.trans
    apply le_trans (Nat.mul_le_mul_right _ (capacity p e).narrow)
    rw [←pow_add,show 3+7817=7820 by decide]
    unfold fieldBudget
    exact Nat.pow_le_pow_left f _
  exact ⟨(a.code.elapsed_le t ht).trans (Nat.mul_le_mul_right _ h),
    (a.code.peak_le s).trans (Nat.add_le_add_right a.space _)⟩

end
end ECDLP.Tate.Schedule.Transfer
