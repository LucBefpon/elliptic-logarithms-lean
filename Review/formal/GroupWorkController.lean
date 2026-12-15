import Review.formal.GroupWorkResidual
import Review.formal.GroupWorkPeel
import Review.formal.GroupFinal

/-!
Controller theorem in the arithmetic model. It requires only a uniform
per-box cost including unsupported inputs, never a worst-case enumerator
of the points in a box. The auxiliary annihilator is priced separately.
-/
namespace ECDLP.GroupReduction.Work
open ECDLP.Parameters RadixBox Signed WeierstrassCurve

variable {K : Type} [Field K] [DecidableEq K] {W : Affine K} [W.IsElliptic]
  {p b q n t s : ℕ} {P Q : W.Point}

structure PaidBoxes (b : ℕ) (W : Affine K) where
  order : ℕ → ℕ → W.Point → Reader (dim b) (Run K)
  logarithm : ℕ → ℕ → W.Point → W.Point → Reader (dim b) (Run K)

def PaidBoxes.queries (A : PaidBoxes b W) : PaidBackend W.Point where
  order n D P := boxes D (A.order n D P)
  logarithm n D P Q := boxes D (A.logarithm n D P Q)

structure BoxFits (p t s : ℕ) (A : PaidBoxes b W) (B : BoxBackend b W) : Prop where
  order : ∀ n D, RadixData b p n D → Safe (horizon b) n D → ∀ U,
    n • U = 0 → U ≠ 0 → SingleFree (horizon b) D (half n U) →
    ∀ u ≤ n, ∀ lo L, ValidBox D lo L → Fits (A.order n D U u lo L) (B.order n D U u lo L) t s
  logarithm : ∀ n D, RadixData b p n D → Safe (horizon b) n D → ∀ U V,
    n • U = 0 → n • V = 0 → U ≠ 0 → V ≠ 0 →
    Free (horizon b) D (half n U) (half n V) →
    ∀ u ≤ n, ∀ lo L, ValidBox D lo L →
      Fits (A.logarithm n D U V u lo L) (B.logarithm n D U V u lo L) t s

variable {A : PaidBoxes b W} {B : BoxBackend b W}

omit [W.IsElliptic] in
lemma BoxFits.queries (budget : BoxFits p t s A B) :
    QueryFits b p (boxTime (dim b) t) (boxLive (dim b) s) A.queries B.queries := by
  constructor
  · intro n D data safe U hp pn free u hu
    exact boxes_bound ((Nat.two_pow_pos _).trans data.lower) u
      (budget.order n D data safe U hp pn free u hu)
  · intro n D data safe U V hp hq pn qn free u hu
    exact boxes_bound ((Nat.two_pow_pos _).trans data.lower) u
      (budget.logarithm n D data safe U V hp hq pn qn free u hu)

/-- A black box with prescribed prices. This makes no claim that a
particular concrete backend can be implemented for those prices. -/
def oracle (B : BoxBackend b W) (t s : ℕ) : PaidBoxes b W where
  order n D P u lo L := .atom (B.order n D P u lo L) t s
  logarithm n D P Q u lo L := .atom (B.logarithm n D P Q u lo L) t s

omit [W.IsElliptic] in
lemma oracle_fits (p : ℕ) (B : BoxBackend b W) (t s : ℕ) : BoxFits p t s (oracle B t s) B := by
  constructor <;> intros <;> exact Fits.atom ..

def controller (p n : ℕ) (decode : K → ℕ) (A : PaidBoxes b W) (P Q : W.Point) : Run Answer :=
  (stream b p (threshold b (horizon b)) n (longDigit W decode p)
    (residual b A.queries) P Q).frame (overhead b) (overhead b)

def controllerTime (b t : ℕ) := overhead b +
  ((b+1)*peelTime b (threshold b (horizon b)) + residualTime b (boxTime (dim b) t))
def controllerLive (b s : ℕ) := overhead b +
  ((b+1)*peelLive b + residualLive b (boxLive (dim b) s))

lemma controller_bound (hb : 0<b) (prime : p.Prime) (size : p ≤ 2^b)
    (pos : 0<n) (small : n ≤ 2^b) (hp : n • P = 0) (hq : n • Q = 0)
    (decode : K → ℕ) (budget : BoxFits p t s A B) :
    Fits (controller p n decode A P Q)
      (Guarded.solve b p n (Miller.longDigit W decode p) B.queries P Q)
      (controllerTime b t) (controllerLive b s) := by
  exact (stream_bound prime size pos small hp hq (fun _ => longFits W decode size)
    (fun _ pn sz away rough _ _ hu hv =>
      residual_bound hb budget.queries pn sz away rough hu hv)).frame _ _

/-- The timing is independent of the answers, even in the absence of an
agreement proof. The value comparison uses the very same backend. -/
lemma controller_after_schoof [Finite K] [CharP K p]
    (size : Nat.card K = q) (room : 2*(q+1) ≤ 2^b) (decode : K → ℕ)
    (budget : BoxFits p t s A B) (P Q : W.Point) :
    Fits (controller p (Trace.Dense.schoof W p q b) decode A P Q)
      (RadixBox.solve p q decode B P Q) (controllerTime b t) (controllerLive b s) := by
  obtain ⟨pos,small,kill⟩ := Trace.Dense.schoof_correct (p:=p) W size room
  have hb : 0 < b := by
    by_contra! h
    rw [show b=0 by omega,pow_zero] at room
    omega
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨prime,ps⟩ := Trace.characteristic_size K p
  exact controller_bound hb prime (by omega) pos small (kill P) (kill Q) decode budget

/-- Each call pays its own time. Storage for box evaluation is reused. -/
theorem controller_accounting (b t s : ℕ) :
    controllerTime b t = controllerTime b 0 + (4*b+2)*dim b*t ∧
    controllerLive b s = controllerLive b 0 + s := by
  unfold controllerTime residualTime finishTime seekTime boxTime
    controllerLive residualLive finishLive seekLive boxLive
  constructor <;> ring

end ECDLP.GroupReduction.Work
