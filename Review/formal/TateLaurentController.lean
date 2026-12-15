import Review.formal.TateLaurentAdmissible
import Review.formal.GroupWorkBounds

/-!
# Connecting the concrete box charges to the public group controller
The controller uses padded charges. Each reachable call is covered by
an actual evaluation with no runtime decision about its hypotheses.
Coverage also holds for arbitrary points, including nonmembers.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Clear Clear.Radix Laurent FourierBox Parameters GroupReduction GroupReduction.RadixBox
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {b p n D : Nat} {lo B : Digits b} {g : TableOracle}

def limit (b : Nat) := max (single b allowance).scans (pair b allowance).scans

def duration (b : Nat) (z : Price) := Integer.fan (work (limit b)) ^ 23519 * z.time

def hold (b : Nat) (z : Price) := z.space+100000*(dim b+1)^2

def paid (g : TableOracle) (L : BasisLift K b) (p : Nat) (W : WeierstrassCurve.Affine K)
    (z : Price) : Work.PaidBoxes b W :=
  Work.oracle (built (asOracle g) L p W) (duration b z) (hold b z)

/-- More information than mere agreement of two padded readers. -/
structure Covers {A : Type} {w : Budget} {grade spare : Nat} {x : A}
    (r : Run w grade spare x) (y : Work.Run A) : Prop where
  exact : y.value=r.val
  time : r.time≤y.time
  live : r.space≤y.live

theorem Covers.fits {A : Type} {w : Budget} {grade spare : Nat} {x : A}
    {r : Run w grade spare x} {y : Work.Run A} (c : Covers r y) :
    Work.Fits y x y.time y.live := ⟨c.exact.trans r.ok,le_rfl,le_rfl⟩

theorem spare_le {I : Type} [Fintype I] {d : Nat} (h : Fintype.card I≤4*d) :
    spare I d≤100000*(d+1)^2 := by
  unfold spare Probe.store Probe.cells Transfer.live Fraction.depth Model.base
  nlinarith

set_option exponentiation.threshold 24000 in
theorem covered {I A : Type} [Fintype I] {m : Plan I} {z : Price}
    {x : A} (r : Run (account m p z) 23519 (spare I (dim b)) x)
    (h : m.scans≤limit b) (hI : Fintype.card I≤4*dim b) :
    Covers r (Work.Run.atom x (duration b z) (hold b z)) := by
  refine ⟨r.ok.symm, r.time_le.trans ?_, r.space_le.trans ?_⟩
  · have f : Integer.fan (work m.scans) ≤ Integer.fan (work (limit b)) := by
      unfold Integer.fan
      have := work_mono h
      omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left f _)
  exact Nat.add_le_add_left (spare_le hI) _

variable (hb : 0<b) (a : RadixData b p n D) (h : ValidBox D lo B)
    (ok : Accurate (asOracle g)) (L : BasisLift K b) (hp : 0<p) (z : Price)

theorem paid_order (P : W.Point) (t : Nat) :
    Covers (order hb a h ok L hp z P t) ((paid g L p W z).order n D P t lo B) :=
  covered _ (le_max_left _ _) (by rw [Fintype.card_fin]; omega)

theorem paid_log (P Q : W.Point) (t : Nat) :
    Covers (logarithm hb a h ok L hp z P Q t) ((paid g L p W z).logarithm n D P Q t lo B) :=
  covered _ (le_max_right _ _) (by rw [Fintype.card_sum,Fintype.card_fin]; omega)

include hb hp ok in
theorem fits (W : WeierstrassCurve.Affine K) :
    Work.BoxFits p (duration b z) (hold b z) (paid g L p W z) (built (asOracle g) L p W) := by
  constructor
  · intro _ _ data _ P _ _ _ t _ _ _ good
    exact (paid_order hb data good ok L hp z P t).fits
  intro _ _ data _ P Q _ _ _ _ _ t _ _ _ good
  exact (paid_log hb data good ok L hp z P Q t).fits

end
end ECDLP.Tate.Schedule.LaurentReader
