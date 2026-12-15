import Review.formal.GroupWorkFormula
import Review.formal.GroupWorkTask
import Review.formal.GroupTraceTrial

/-!
The charged symbolic affine operations use ring formulas on each branch.
Their erasure is the symbolic program proved in GroupTraceOps.
-/
namespace ECDLP.GroupReduction.Work.Symbolic
open Trace Formula WeierstrassCurve WeierstrassCurve.Affine

variable {A B : Type*} [CommRing A] {E : Engine A} {a m t n : ℕ}

def negOrd (W : Affine A) (x y : Formula A) : Formula A :=
  -y-ref W.a₁*x-ref W.a₃

def abscissa (W : Affine A) (x u d : A) : Formula A :=
  ref d*ref d + ref W.a₁*ref d - ref W.a₂ - ref x - ref u

def ordinate (W : Affine A) (x y u d : A) : Formula A :=
  negOrd W (abscissa W x u d) (ref d*(abscissa W x u d - ref x) + ref y)

def line (E : Engine A) (W : Affine A) (x y u : A) (slope : Formula A) : Bill (Raw A) :=
  (slope.run E).next fun d =>
    ((abscissa W x u d).run E).next fun h =>
    ((ordinate W x y u d).run E).map (Raw.xy h)

lemma line_bound (price : Prices E a m) (W : Affine A) (x y u d : A) {slope : Formula A}
    (eq : slope.value=d) (count : slope.nodes ≤ 64) :
    Within (line E W x y u slope) (Raw.line W x y u d) (192*(m+4)) := by
  have h := Formula.bound price (abscissa W x u d)
    (target:=W.addX x u d) (n:=64) (by simp [abscissa,addX,pow_two]) (by simp [abscissa])
  have v := Formula.bound price (ordinate W x y u d)
    (target:=W.addY x u y d) (n:=64)
    (by simp [ordinate,negOrd,abscissa,addY,negAddY,negY,addX,pow_two])
    (by simp [ordinate,negOrd,abscissa])
  exact (Within.next (Formula.bound price slope eq count)
    (Within.next h (v.map _))).weaken (by omega)

def probe (E : Engine A) (f : Formula A) (k : Option A → Task A B) : Task A B :=
  (Task.perform (f.run E)).bind fun x => .ask x k

lemma probe_bound (price : Prices E a m) {f : Formula A} {x : A}
    {k : Option A → Task A B} {g : Option A → Program A B}
    (eq : f.value=x) (count : f.nodes≤32)
    (next : ∀ z, Implements (k z) (g z) t n) :
    Implements (probe E f k) (.ask x g) (32*(m+4)+(t+8)) (n+1) :=
  Implements.thenCalc (Formula.bound price f eq count) (Implements.ask next)

def plus (E : Engine A) (W : Affine A) : Raw A → Raw A → Task A (Raw A)
  | .zero, q => .spend 4 (.done q)
  | p, .zero => .spend 4 (.done p)
  | .xy x y, .xy u v =>
    .spend 4 (probe E (ref x-ref u) fun
      | some s => .perform (line E W x y u ((ref y-ref v)*ref s))
      | none =>
        probe E (ref y-negOrd W (ref u) (ref v)) fun
          | none => .done .zero
          | some s =>
            .perform (line E W x y u
              ((3*(ref x*ref x)+2*ref W.a₂*ref x+ref W.a₄-ref W.a₁*ref y)*ref s)))

def equal (E : Engine A) : Raw A → Raw A → Task A Bool
  | .zero, .zero => .spend 4 (.done true)
  | .xy x y, .xy u v =>
    .spend 4 (probe E (ref x-ref u) fun
      | some _ => .done false
      | none =>
        probe E (ref y-ref v) fun
          | some _ => .done false
          | none => .done true)
  | _, _ => .spend 4 (.done false)

def pointTime (m : ℕ) := 512*(m+4)

lemma plus_bound (price : Prices E a m) (W : Affine A) (p q : Raw A) :
    Implements (plus E W p q) (Raw.plus W p q) (pointTime m) 2 := by
  cases p <;> cases q <;> simp only [plus,Raw.plus]
  all_goals try exact ((Implements.done _).spend 4).weaken (by unfold pointTime; omega) (by decide)
  refine Implements.weaken (Implements.spend
    (probe_bound price (t:=256*(m+4)) (n:=1) (by simp) (by simp) ?_) 4)
    (by unfold pointTime; omega) le_rfl
  rintro (_|s)
  · refine Implements.weaken (probe_bound price (t:=192*(m+4)) (n:=0)
      (by simp [negOrd,negY]) (by simp [negOrd]) ?_) (by omega) le_rfl
    rintro (_|s)
    · exact (Implements.done _).weaken (Nat.zero_le _) le_rfl
    · exact Implements.perform (line_bound price _ _ _ _ _ (by simp [pow_two]) (by simp))
  · exact (Implements.perform (line_bound price _ _ _ _ _ (by simp) (by simp))).weaken
      (by omega) (by decide)

lemma equal_bound (price : Prices E a m) (p q : Raw A) :
    Implements (equal E p q) (Raw.equal p q) (pointTime m) 2 := by
  cases p <;> cases q <;> simp only [equal,Raw.equal]
  all_goals try exact ((Implements.done _).spend 4).weaken (by unfold pointTime; omega) (by decide)
  refine Implements.weaken (Implements.spend
    (probe_bound price (t:=256*(m+4)) (n:=1) (by simp) (by simp) ?_) 4)
    (by unfold pointTime; omega) le_rfl
  rintro (_|s)
  · refine Implements.weaken (probe_bound price (t:=0) (n:=0) (by simp) (by simp) ?_)
      (by omega) le_rfl
    rintro (_|s) <;> exact Implements.done _
  · exact (Implements.done _).weaken (Nat.zero_le _) (by decide)

end ECDLP.GroupReduction.Work.Symbolic
