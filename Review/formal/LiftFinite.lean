import Review.formal.LiftPlan

/-!
# Transfer on public Weierstrass data

The conditional argument here is used only to establish correctness. The
data passed to the transfer have no signed-model or subgroup proof.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Tate Tate.Lattice Tate.RankTwo
noncomputable section

variable {I Y K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {P Q : W.Point}

omit [Fintype I] in
theorem symmetric (P Q : W.Point) (A : (I → ℤ) →+ Index) (i j : I) :
    (Curve.publicData P Q A).cp i j = (Curve.publicData P Q A).cp j i := by
  simp only [Curve.publicData,Curve.grid,add_comm (basis i) (basis j)]

variable (A : (I → ℤ) →+ Index) (h : Curve.Input P Q)
    (nz : ∀ v, Lattice.Small v → represent P Q (A v) ≠ 0)

def publicModel (A : (I → ℤ) →+ Index) (h : Curve.Input P Q)
    (nz : ∀ v, Lattice.Small v → represent P Q (A v) ≠ 0) : Model I K where
  W := W
  data := Curve.publicData P Q A
  safe := (Curve.public_data h A nz).2.1
  k v := Curve.lookup P Q (A v)
  inv := (·⁻¹)
  valid := Curve.field_inv
  family := by
    obtain ⟨_,_,res,_⟩ := Curve.lookup_eq h
    exact (res.pull A).family
  admiss := (Curve.public_data h A nz).2.2.1
  agree := (Curve.public_data h A nz).2.2.2

omit [Fintype I] in
theorem test_eq {k l d : ℕ} (r : Request I Y k l d)
    (t : ∀ v : I → ℤ, Recipe I v) (y : Y) :
    r.term (publicModel A h nz) y =
      Curve.test W (Curve.publicData P Q A) t r.g (r.x y) r.T := by
  rw [Request.term,Model.gate,field_eq,Curve.test,funext (Curve.evaluate_eq h A nz t)]
  rfl

namespace Plan
variable (p : Plan I) (char : ℕ) [CharP K char] (L : BasisLift K p.n)

def table (P Q : W.Point) (A : (I → ℤ) →+ Index) :=
  p.charts L W (Curve.publicData P Q A) (symmetric P Q A)

def evaluate (char : ℕ) (P Q : W.Point) (A : (I → ℤ) →+ Index)
    (feed : BoxFeeds I p.cut p.bits) :=
  transfer char L.alpha p.pick p.power (p.table L P Q A) feed

variable [Fintype Y]

include h nz in
theorem result (r : Request I Y p.k p.l p.d) (count : Fintype.card Y ≤ 2^p.c)
    (t : ∀ v : I → ℤ, Recipe I v) {feed : BoxFeeds I p.cut p.bits}
    (spec : ExactFeeds r (p.table L P Q A) feed) :
    p.evaluate L char P Q A feed ≠ 0 ↔
      (∑ y, Curve.test W (Curve.publicData P Q A) t r.g (r.x y) r.T) ≠ 0 := by
  let M := publicModel A h nz
  let E := L.write ∘ M.env
  have lift : Polynomial.eval₂RingHom (Int.castRingHom K) L.alpha ∘ E = M.env :=
    funext fun _ => L.exact _
  have e := transfer_eq char L.alpha p.pick r M (p.table L P Q A) E p.room count
    (fun i => L.slim (M.env i)) (Key.on_curve (Curve.public_data h A nz).1) lift
    (p.endpoint L W (Curve.publicData P Q A) _) spec
  have same : ∀ y, r.term M y =
      Curve.test W (Curve.publicData P Q A) t r.g (r.x y) r.T := test_eq A h nz r t
  simp_rw [←same]
  exact transfer_zero M p.pick _ _ _ e

end Plan
end
end ECDLP.Clear
