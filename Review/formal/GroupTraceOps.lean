import Review.formal.GroupTraceProgram
import Review.formal.GroupFrobenius

/-!
Symbolic affine point arithmetic. Each division is preceded by a query.
Specialization at the end of a path recovers all arithmetic on the
corresponding geometric points, in arbitrary characteristic.
-/
namespace ECDLP.GroupReduction.Trace
open WeierstrassCurve WeierstrassCurve.Affine

inductive Raw (A : Type*) where
  | zero : Raw A
  | xy : A → A → Raw A

namespace Raw
variable {A K L : Type*} [CommRing A]

def line (W : Affine A) (x y u m : A) : Raw A :=
  .xy (W.addX x u m) (W.addY x u y m)

def plus (W : Affine A) : Raw A → Raw A → Program A (Raw A)
  | .zero, q => .done q
  | p, .zero => .done p
  | .xy x y, .xy u v =>
    .ask (x-u) fun
      | some s => .done (line W x y u ((y-v)*s))
      | none =>
        .ask (y-W.negY u v) fun
          | none => .done .zero
          | some s =>
            .done (line W x y u ((3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)*s))

def equal : Raw A → Raw A → Program A Bool
  | .zero, .zero => .done true
  | .xy x y, .xy u v =>
    .ask (x-u) fun
      | some _ => .done false
      | none => .ask (y-v) fun
        | some _ => .done false
        | none => .done true
  | _, _ => .done false

lemma plus_depth (W : Affine A) (p q : Raw A) : (plus W p q).depth 2 := by
  cases p <;> cases q <;> simp [plus, Program.depth]
  rintro (_|_) <;> simp [Program.depth]
  rintro (_|_) <;> simp [Program.depth]

lemma equal_depth (p q : Raw A) : (equal p q).depth 2 := by
  cases p <;> cases q <;> simp [equal, Program.depth]
  rintro (_|_) <;> simp [Program.depth]
  rintro (_|_) <;> simp [Program.depth]

variable [Field K] [Field L] [Algebra K A] [Algebra K L]
  {φ : A →ₐ[K] L} {V : Affine L} {W : Affine A}

def Eval (φ : A →ₐ[K] L) (P : V.Point) (p : Raw A) : Prop :=
  match P,p with
  | .zero,.zero => True
  | .some a b _,.xy x y => φ x = a ∧ φ y = b
  | _,_ => False

lemma eval_zero {P : V.Point} (h : Eval φ P .zero) : P = 0 := by
  cases P with
  | zero => rfl
  | some => exact False.elim h

lemma eval_xy {P : V.Point} {x y : A} (h : Eval φ P (.xy x y)) :
    ∃ a, P = Point.some (φ x) (φ y) a := by
  cases P with
  | zero => exact False.elim h
  | some a b e =>
    obtain ⟨rfl, rfl⟩ := (show φ x = a ∧ φ y = b from h)
    exact ⟨e,rfl⟩

lemma line_eval {x y u m : A} {a b c d : L} (h : V.Nonsingular
    (V.addX a c d) (V.addY a c b d)) (curve : W.map φ.toRingHom = V)
    (hx : φ x = a) (hy : φ y = b) (hu : φ u = c) (hm : φ m = d) :
    Eval φ (Point.some _ _ h) (line W x y u m) := by
  subst V
  simp [Eval, line, addY, hx, hy, hu, hm]

lemma nz {a u : A} (valid : Program.Valid φ a (some u)) : φ a ≠ 0 :=
  left_ne_zero_of_mul (show φ a*φ u ≠ 0 from
    ne_of_eq_of_ne (show φ a*φ u=1 from valid) one_ne_zero)

lemma inv {a u : A} (valid : Program.Valid φ a (some u)) : φ u = (φ a)⁻¹ :=
  eq_inv_of_mul_eq_one_right valid

lemma zero_image {a : A} (valid : Program.Valid φ a none) : φ a = 0 := valid

variable [DecidableEq L]

lemma affine_plus {x y u v : A}
    (hx : V.Nonsingular (φ x) (φ y)) (hu : V.Nonsingular (φ u) (φ v))
    (curve : W.map φ.toRingHom = V) :
    (plus W (.xy x y) (.xy u v)).WP φ
      (Eval φ (Point.some _ _ hx + Point.some _ _ hu)) := by
  subst V
  let V := W.map φ.toRingHom
  have neg : φ (W.negY u v) = V.negY (φ u) (φ v) := by simp [V]
  rw [plus, Program.WP]
  rintro (_|s) valid
  · have eq : φ x = φ u := sub_eq_zero.mp (by rw [← map_sub]; exact zero_image valid)
    simp only [Program.WP]
    rintro (_|s) tangent
    · have e : φ y = V.negY (φ u) (φ v) := by
        rw [← neg, ← sub_eq_zero, ← map_sub]
        exact zero_image tangent
      rw [Point.add_of_Y_eq eq e]
      exact True.intro
    · have ne : φ y ≠ V.negY (φ u) (φ v) := by
        rw [← neg, ← sub_ne_zero, ← map_sub]
        exact nz tangent
      have same := (Y_eq_of_X_eq hx.left hu.left eq).resolve_right ne
      rw [Point.add_of_Y_ne ne]
      apply line_eval _ rfl rfl rfl rfl
      rw [slope_of_Y_ne eq ne, map_mul, inv tangent, map_sub, map_sub, neg, ← eq, ← same]
      simp [V, map_ofNat, div_eq_mul_inv]
  · have ne : φ x ≠ φ u := by rw [← sub_ne_zero, ← map_sub]; exact nz valid
    rw [Point.add_of_X_ne ne, Program.WP]
    apply line_eval _ rfl rfl rfl rfl
    rw [slope_of_X_ne ne, map_mul, inv valid, map_sub, map_sub, div_eq_mul_inv]

lemma plus_correct {P Q : V.Point} {p q : Raw A} (curve : W.map φ.toRingHom = V)
    (hp : Eval φ P p) (hq : Eval φ Q q) :
    (plus W p q).WP φ (Eval φ (P+Q)) := by
  cases p with
  | zero => rw [eval_zero hp, zero_add]; exact hq
  | xy x y =>
    cases q with
    | zero => rw [eval_zero hq, add_zero]; exact hp
    | xy u v =>
      obtain ⟨hx,rfl⟩ := eval_xy hp
      obtain ⟨hu,rfl⟩ := eval_xy hq
      exact affine_plus hx hu curve

omit [DecidableEq L] in
lemma equal_correct {P Q : V.Point} {p q : Raw A}
    (hp : Eval φ P p) (hq : Eval φ Q q) :
    (equal p q).WP φ (fun b => b = true ↔ P = Q) := by
  cases p with
  | zero =>
    rw [eval_zero hp]
    cases q with
    | zero => rw [eval_zero hq]; simp [equal, Program.WP]
    | xy u v => obtain ⟨a,rfl⟩ := eval_xy hq; simp [equal, Program.WP]
  | xy x y =>
    obtain ⟨a,rfl⟩ := eval_xy hp
    cases q with
    | zero => rw [eval_zero hq]; simp [equal, Program.WP]
    | xy u v =>
      obtain ⟨c,rfl⟩ := eval_xy hq
      rw [equal, Program.WP]
      rintro (_|s) valid
      · have eq : φ x = φ u := sub_eq_zero.mp (by rw [← map_sub]; exact zero_image valid)
        simp only [Program.WP]
        rintro (_|t) test
        · have e : φ y = φ v := sub_eq_zero.mp (by rw [← map_sub]; exact zero_image test)
          simp [Program.WP, eq, e]
        · have e : φ y ≠ φ v := by rw [← sub_ne_zero, ← map_sub]; exact nz test
          simp [Program.WP, e]
      · have ne : φ x ≠ φ u := by rw [← sub_ne_zero, ← map_sub]; exact nz valid
        simp [Program.WP, ne]

end Raw
end ECDLP.GroupReduction.Trace
