import Review.formal.GroupWorkQueries
import Review.formal.GroupWorkMixed

/-!
The cost contracts cover all reached queries including those on
nonmembers. They need no correctness assumption on any returned bit.
-/
namespace ECDLP.GroupReduction.Work
open ECDLP.Parameters Signed

variable {G : Type*} [AddCommGroup G] {P Q : G} {b p n D t s : ℕ}

structure PaidBackend (G : Type*) where
  order : ℕ → ℕ → G → ℕ → Run Bool
  logarithm : ℕ → ℕ → G → G → ℕ → Run Bool

structure QueryFits (b p t s : ℕ) (paid : PaidBackend G) (plain : Backend G) : Prop where
  order : ∀ n D, RadixData b p n D → Safe (horizon b) n D → ∀ U,
    n • U = 0 → U ≠ 0 → SingleFree (horizon b) D (half n U) →
    ∀ u ≤ n, Fits (paid.order n D U u) (plain.orderQuery n D U u) t s
  logarithm : ∀ n D, RadixData b p n D → Safe (horizon b) n D → ∀ U V,
    n • U = 0 → n • V = 0 → U ≠ 0 → V ≠ 0 →
    Free (horizon b) D (half n U) (half n V) →
    ∀ u ≤ n, Fits (paid.logarithm n D U V u) (plain.logQuery n D U V u) t s

variable [DecidableEq G] {paid : PaidBackend G} {plain : Backend G}

def guard (order : ℕ) (P Q : G) : Option ℕ → Run (Option ℕ)
  | none => .atom none 1 1
  | some k => (verify order k P Q).frame 1 1

lemma guard_bound {order : ℕ} (small : order ≤ 2^b) (P Q : G) (out : Option ℕ) :
    Fits (guard order P Q out) (Guarded.check order P Q out) (8*b+14) (4*b+6) := by
  cases out with
  | none => exact (Fits.atom ..).weaken (by omega) (by omega)
  | some k =>
    rw [guard,Guarded.check]
    exact ((verify_bound k P Q small).frame 1 1).weaken (by omega) (by omega)

def finish (b n D : ℕ) (paid : PaidBackend G) (P Q : G) : Run Answer :=
  ((seek b n (paid.order n D P)).next fun x =>
    let order := x.getD 0 + 1
    (if Q=0 then Run.atom (some 0) 1 1
     else (mixed (horizon b) n order D P Q).next fun found =>
       match found with
       | some k => .atom (some k) 1 1
       | none => (seek b n (paid.logarithm n D P Q)).next (guard order P Q)).map
      (fun answer => ⟨order,answer⟩)).frame 12 16

def finishTime (b t : ℕ) := 2*seekTime b t + mixedTime b (horizon b) + 8*b+40
def finishLive (b s : ℕ) := seekLive b s + mixedLive b (horizon b) + 4*b+40

lemma finish_bound (budget : QueryFits b p t s paid plain)
    (data : RadixData b p n D) (safe : Safe (horizon b) n D)
    (hp : n • P = 0) (hq : n • Q = 0) (pn : P ≠ 0) :
    Fits (finish b n D paid P Q) (Guarded.finish b n D plain P Q)
      (finishTime b t) (finishLive b s) := by
  have co := two_unit data.rough
  have single := (safe.single data.positive hp pn).half data.positive co hp
  have first := seek_bound b (budget.order n D data safe P hp pn single)
  simp only [finish,Guarded.finish,readOrder]
  refine Fits.weaken (Fits.frame (Fits.next first
    (u:=mixedTime b (horizon b)+(seekTime b t+(8*b+14)))
    (v:=mixedLive b (horizon b)+(seekLive b s+(4*b+6))) ?_) 12 16)
    (by unfold finishTime; omega) (by unfold finishLive; omega)
  apply Fits.map
  split
  · exact (Fits.atom ..).weaken (by omega) (by omega)
  rename_i qn
  let ord := readOrder b n (plain.orderQuery n D P)
  have capacity : ord ≤ 2^b := order_bound b n _
  refine Fits.weaken (Fits.next (mixed_bound (horizon b) ord D data.positive data.size hp hq)
      (u:=seekTime b t+(8*b+14)) (v:=seekLive b s+(4*b+6)) ?_) le_rfl (by omega)
  change Fits (match mixedSearch (horizon b) n ord D P Q with
    | some k => Run.atom (some k) 1 1
    | none => (seek b n (paid.logarithm n D P Q)).next (guard ord P Q))
    (match mixedSearch (horizon b) n ord D P Q with
    | some k => some k
    | none => Guarded.check ord P Q (cappedSearch b n (plain.logQuery n D P Q))) _ _
  cases h : mixedSearch (horizon b) n ord D P Q with
  | some k => exact (Fits.atom ..).weaken (by omega) (by omega)
  | none =>
    have free := mixedSearch_certifies_halves safe data.positive co hp hq pn qn h
    have last := seek_bound b (budget.logarithm n D data safe P Q hp hq pn qn free)
    exact (Fits.next last (guard_bound capacity P Q _)).weaken le_rfl (by omega)

def residual (b : ℕ) (paid : PaidBackend G) (n : ℕ) (P Q : G) : Run Answer :=
  if P=0 then .atom ⟨1,if Q=0 then some 0 else none⟩ 6 6 else
  ((select b (horizon b) (2^width b+1) n).next fun chosen =>
    match chosen with
    | none => .atom ⟨0,none⟩ 1 2
    | some D => finish b n D paid P Q).frame (overhead b) (overhead b)

def residualTime (b t : ℕ) :=
  overhead b + (trials b (horizon b)*(testTime (horizon b)+6)+7) + finishTime b t
def residualLive (b s : ℕ) :=
  overhead b + (testLive (horizon b)+14) + finishLive b s

lemma residual_bound (hb : 0<b) (budget : QueryFits b p t s paid plain)
    (pos : 0<n) (size : n ≤ 2^b) (away : ¬p ∣ n) (rough : Rough (threshold b (horizon b)) n)
    (hp : n • P = 0) (hq : n • Q = 0) :
    Fits (residual b paid n P Q) (Guarded.residual b plain n P Q)
      (residualTime b t) (residualLive b s) := by
  rw [residual, Guarded.residual]
  split
  · exact (Fits.atom ..).weaken (by unfold residualTime; omega) (by unfold residualLive; omega)
  rename_i pn
  obtain ⟨a,h,data,safe⟩ := choose_data hb pos size away rough
  refine Fits.weaken (Fits.frame (Fits.next (select_bound ..)
    (u:=finishTime b t) (v:=finishLive b s) ?_) _ _)
    (by unfold residualTime; omega) (by unfold residualLive; omega)
  rw [h]
  exact finish_bound budget data safe hp hq pn

end ECDLP.GroupReduction.Work
