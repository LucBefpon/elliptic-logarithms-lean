import Review.formal.GroupRatCoord

/-!
The additive subgroup of geometric endomorphisms. Rationality is imposed
only on a cofinite set. A homomorphism vanishing there must be zero.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter

variable {K : Type*} [Field K] {W : Affine K}

namespace RatCoord
variable {a b c d : W.Point → K} (V : Affine K)

lemma negY (ha : RatCoord a) (hb : RatCoord b) :
    RatCoord fun P => V.negY (a P) (b P) :=
  (hb.neg.sub ((const V.a₁).mul ha)).sub (const V.a₃)

lemma slope [DecidableEq K] (ha : RatCoord a) (hb : RatCoord b)
    (hc : RatCoord c) (hd : RatCoord d) :
    RatCoord fun P => V.slope (a P) (b P) (c P) (d P) :=
  ha.branch hb (hc.branch (hb.negY V hd) (const 0)
    ((((((const 3).mul (ha.pow 2)).add ((const (2*V.a₂)).mul ha)).add
      (const V.a₄)).sub ((const V.a₁).mul hc)).div (hc.sub (ha.negY V hc))))
    ((hc.sub hd).div (ha.sub hb))

lemma addX (ha : RatCoord a) (hb : RatCoord b) (hc : RatCoord c) :
    RatCoord fun P => V.addX (a P) (b P) (c P) :=
  ((((hc.pow 2).add ((const V.a₁).mul hc)).sub (const V.a₂)).sub ha).sub hb

lemma addY (ha : RatCoord a) (hb : RatCoord b) (hc : RatCoord c) (hd : RatCoord d) :
    RatCoord fun P => V.addY (a P) (b P) (c P) (d P) :=
  (ha.addX V hb hd).negY V ((hd.mul ((ha.addX V hb hd).sub ha)).add hc)

end RatCoord

lemma generic_hom_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Infinite G]
    {f : G →+ H} (h : ∀ᶠ P in cofinite, f P = 0) : f = 0 := by
  ext P
  have shift : Function.Injective (fun Q => P+Q) := fun _ _ eq => add_left_cancel eq
  obtain ⟨Q,hq,hp⟩ := (h.and (shift.tendsto_cofinite.eventually h)).exists
  rwa [map_add, hq, add_zero] at hp

variable [DecidableEq K]

lemma point_vertical {P Q : W.Point} (hp : P ≠ 0) (hq : Q ≠ 0) :
    P+Q = 0 ↔ abscissa P = abscissa Q ∧ ordinate P = W.negY (abscissa Q) (ordinate Q) := by
  match P,Q with
  | .zero,_ => exact False.elim (hp rfl)
  | _,.zero => exact False.elim (hq rfl)
  | .some x y a,.some u v b =>
    change _ ↔ x = u ∧ y = W.negY u v
    refine ⟨fun h => ?_, fun h => Point.add_of_Y_eq h.1 h.2⟩
    by_contra ne
    rw [Point.add_some ne] at h
    exact Point.some_ne_zero _ h

lemma point_coordinates {P Q : W.Point} (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P+Q ≠ 0) :
    let s := W.slope (abscissa P) (abscissa Q) (ordinate P) (ordinate Q)
    abscissa (P+Q) = W.addX (abscissa P) (abscissa Q) s ∧
    ordinate (P+Q) = W.addY (abscissa P) (abscissa Q) (ordinate P) s := by
  match P,Q with
  | .zero,_ => exact False.elim (hp rfl)
  | _,.zero => exact False.elim (hq rfl)
  | .some x y a,.some u v b =>
    have ne : ¬(x=u ∧ y=W.negY u v) :=
      fun e => hs (Point.add_of_Y_eq e.1 e.2)
    rw [Point.add_some ne]
    exact ⟨rfl, rfl⟩

abbrev End (W : Affine K) := W.Point →+ W.Point

structure Geometric (f : End W) : Prop where
  affine : f ≠ 0 → ∀ᶠ P in cofinite, f P ≠ 0
  x : RatCoord fun P => abscissa (f P)
  y : RatCoord fun P => ordinate (f P)

namespace Geometric
variable {f g : End W}

lemma zero : Geometric (0 : End W) :=
  ⟨fun ne => False.elim (ne rfl), RatCoord.const _, RatCoord.const _⟩

lemma identity : Geometric (AddMonoidHom.id W.Point) :=
  ⟨fun _ => eventually_cofinite_ne _, RatCoord.x, RatCoord.y⟩

lemma neg (hf : Geometric f) : Geometric (-f) := by
  by_cases e : f = 0
  · rw [e, neg_zero]
    exact zero
  refine ⟨fun _ => ?_, hf.x.congr ?_, (hf.x.negY W hf.y).congr ?_⟩
  · filter_upwards [hf.affine e] with P hp
    exact neg_ne_zero.mpr hp
  · exact Eventually.of_forall fun P => (neg_abscissa (f P)).symm
  · filter_upwards [hf.affine e] with P hp
    rw [AddMonoidHom.neg_apply, neg_ordinate _ hp]
    simp [lin]
    ring

lemma proper {G : Type*} [AddCommGroup G] {f : G →+ G}
    (h : ∀ᶠ P in cofinite, f P ≠ 0) : Tendsto f cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro Q
  by_cases ex : ∃ P, f P = Q
  · obtain ⟨P,rfl⟩ := ex
    have inj : Function.Injective (fun R => R-P) := fun _ _ e => sub_left_inj.mp e
    have e := eventually_cofinite.mp (inj.tendsto_cofinite.eventually h)
    simp only [map_sub, not_not, sub_eq_zero] at e
    exact e
  · have empty : f ⁻¹' {Q} = ∅ := by ext P; simpa using (not_exists.mp ex P)
    rw [empty]
    infer_instance

lemma tendsto (hf : Geometric f) (nf : f ≠ 0) : Tendsto f cofinite cofinite :=
  proper (hf.affine nf)

variable [IsAlgClosed K] [W.IsElliptic]

lemma sum_affine (hf : Geometric f) (hg : Geometric g)
    (nf : f ≠ 0) (ng : g ≠ 0) (ns : f+g ≠ 0) :
    ∀ᶠ P in cofinite, f P + g P ≠ 0 := by
  rcases (hf.x.sub hg.x).dichotomy with x|x
  · rcases (hf.y.sub (hg.x.negY W hg.y)).dichotomy with y|y
    · exfalso
      apply ns
      apply generic_hom_zero
      filter_upwards [hf.affine nf, hg.affine ng, x, y] with P hp hq hx hy
      exact (point_vertical hp hq).mpr ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩
    · filter_upwards [hf.affine nf, hg.affine ng, y] with P hp hq hy
      exact fun h => hy (sub_eq_zero.mpr ((point_vertical hp hq).mp h).2)
  · filter_upwards [hf.affine nf, hg.affine ng, x] with P hp hq hx
    exact fun h => hx (sub_eq_zero.mpr ((point_vertical hp hq).mp h).1)

lemma add (hf : Geometric f) (hg : Geometric g) : Geometric (f+g) := by
  by_cases nf : f = 0
  · rwa [nf, zero_add]
  by_cases ng : g = 0
  · rwa [ng, add_zero]
  by_cases ns : f+g = 0
  · rw [ns]
    exact zero
  have live := hf.sum_affine hg nf ng ns
  have slope := hf.x.slope W hg.x hf.y hg.y
  refine ⟨fun _ => live, (hf.x.addX W hg.x slope).congr ?_,
    (hf.x.addY W hg.x hf.y slope).congr ?_⟩
  · filter_upwards [hf.affine nf, hg.affine ng, live] with P hp hq hs
    exact (point_coordinates hp hq hs).1.symm
  · filter_upwards [hf.affine nf, hg.affine ng, live] with P hp hq hs
    exact (point_coordinates hp hq hs).2.symm

end Geometric

def geometric (W : Affine K) [W.IsElliptic] [IsAlgClosed K] : AddSubgroup (End W) where
  carrier := {f | Geometric f}
  zero_mem' := Geometric.zero
  add_mem' := Geometric.add
  neg_mem' := Geometric.neg

end ECDLP.GroupReduction.Trace
