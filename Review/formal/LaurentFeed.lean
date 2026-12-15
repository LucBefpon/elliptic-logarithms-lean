import Review.formal.LaurentAssembly
import Review.formal.LiftBackend

/-!
# The streamed coefficients satisfy the finite transfer interface
-/
namespace ECDLP.Clear.Plan
set_option autoImplicit false
open Tate Tate.RankTwo Laurent Finset
noncomputable section

variable {I K : Type} [Fintype I] [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {d n D : ℕ} (p : Plan I)

theorem adequate : 2^p.k ≤ p.H ∧ 2^p.l ≤ p.H ∧ 3*p.d ≤ p.H := by
  have lower : p.B ≤ p.H := by
    unfold H
    have u : 0 < Measure.rate 2 (Fintype.card I) := by unfold Measure.rate;omega
    exact (Nat.le_mul_of_pos_left _ u).trans (Nat.le_succ _)
  have v {r : ℕ} (l : r ≤ Model.height I p.k p.l p.d) : 2^r ≤ p.H :=
    (Nat.pow_le_pow_right (by decide) l).trans lower
  exact ⟨v (by rw [Model.height_eq];omega),v (by rw [Model.height_eq];omega),
    (Nat.lt_two_pow_self (n := 3*p.d)).le.trans (v (by rw [Model.height_eq];omega))⟩

variable [DecidableEq I] (o : FourierBox.Oracle) (L : BasisLift K p.n)
    (P Q : W.Point) (A : (I → ℤ) →+ Index) (u : Job I d)

def inputBranch (e : p.Prime) (z : e.F) (s : I → Bool) : Inputs I e.F p.H :=
  Job.branch (p.stage e (p.curve L e z W)) (p.nodes e) (p.data L e z (Curve.publicData P Q A))
    s (p.independent e) (fun i j => congrArg (p.reduce L e z) (symmetric P Q A i j)) p.rank

def feed : BoxFeeds I p.cut p.bits :=
  fun e z s => u.output o (p.inputBranch L P Q A e z s)

theorem feeds (ok : FourierBox.Accurate o)
    (room : p.extra p.H = allowance (Fintype.card I) p.H) (h : u.Valid p.H n D)
    (r : Request I ↥(Poisson.box u.lo u.B) p.k p.l p.d)
    (ht : r.T = u.tree) (hg : r.g = u.g)
    (hx : ∀ y, r.x y = indices u.x y.val) :
    ExactFeeds r (p.table L P Q A) (p.feed o L P Q A u) := by
  intro e z s j hj
  have raw := (p.sample_room e).1
  rw [room] at raw
  erw [feed,inputBranch,Job.output_spec (q:=e.q) _ _ _ _ _ _ _ _ _ p.inj ok h raw hj]
  rw [sum_subtype _ (p:=fun v => v ∈ Poisson.box u.lo u.B) (fun _ => Iff.rfl)]
  apply congrArg (fun v => Jet.coeff v j)
  apply sum_congr rfl
  intro y _
  rw [Request.term,ht,hg,hx]
  rfl

end
end ECDLP.Clear.Plan
