import Review.formal.TateRankTwo
import Review.formal.TateSecants

/-!
# The finite realization on an odd cyclic Weierstrass subgroup

The point group here is Mathlib's actual group of nonsingular points.
An odd annihilator excludes all tangent zeros without any assumption on
the field characteristic. The resulting family is fixed by public seeds.
-/
namespace ECDLP.Tate
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine
variable {K G H J : Type} [Field K] [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

theorem Resolved.push {C : Cubic K} {k : G → Coordinate K} {p : G →+ H}
    {c : H → H → K} {w F : G → K} (a : Resolved C k p c w F)
    (A : H →+ J) (inj : Function.Injective A) (f : J → J → K)
    (e : ∀ x y, f (A x) (A y)=c x y) :
    Resolved C k (A.comp p) f w F where
  family := a.family
  signed := a.signed
  nonzero := a.nonzero
  origin := a.origin
  at_zero x h := a.at_zero _ (inj (by rw [map_zero]; exact h))
  away x h := a.away _ (fun z => h (by rw [AddMonoidHom.comp_apply,z,map_zero]))
  root := by simpa only [map_zero,a.root] using e 0 0
  pair x y := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,e,a.pair]

namespace RankTwo
variable (A : H →+ J) (P Q : H)

theorem represent_map : A.comp (represent P Q)=represent (A P) (A Q) := by
  ext v
  simp [represent,map_zsmul]

omit [Field K] in
theorem inputs_map (k : J → Coordinate K) :
    inputs (fun x => k (A x)) P Q=inputs k (A P) (A Q) := by
  have h (i : Fin 2) : A (points P Q i)=points (A P) (A Q) i := by
    unfold points; split <;> rfl
  unfold inputs
  congr 1
  · funext i
    simp only [h]
  · funext i j
    simp only [map_add,h]

end RankTwo

namespace Curve

theorem no_two {P : H} {n : Nat} (odd : Odd n) (ann : n • P=0)
    (x : AddSubgroup.zmultiples P) (nz : x≠0) : x+x≠0 := by
  have killed : n • x=0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul,AddSubgroup.coe_zero]
    obtain ⟨j,h⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    rw [←h,smul_comm,ann,smul_zero]
  intro z
  obtain ⟨a,rfl⟩ := odd
  rw [add_smul,one_smul,mul_comm,mul_smul,two_smul,z,smul_zero,zero_add] at killed
  exact nz killed

variable [DecidableEq K] {W : Affine K}
section Embedded
variable [DecidableEq H] (A : H →+ W.Point) (inj : Function.Injective A)

include inj in
theorem factor_pull (x y : H) :
    factor (A x) (A y)=diff (fun z => coords (A z)) (fun z => ordinate (A z)) x y := by
  by_cases h : x=0
  · simp [factor,diff,h,coords_zero,Coordinate.zero]
  have ne : A x≠0 := fun e => h (inj (by rw [map_zero]; exact e))
  simp [factor,diff,coords_e ne,h]

include inj in
theorem secants (h : ∀ x : H, x≠0 → x+x≠0) :
    Secants (cubic W) (fun x => coords (A x)) (fun x => ordinate (A x)) := by
  have ne (x : H) (n : x≠0) : A x≠0 := fun e => n (inj (by rw [map_zero]; exact e))
  have b (x y : H) : Pair (A x) (A y) := by
    refine pair _ _ (fun z => ?_)
    rw [←map_add]
    exact ne _ (h x (fun e => z (by rw [e,map_zero])))
  constructor
  · constructor
    · rw [map_zero,coords_zero]
    · intro x n
      exact coords_e (ne _ n)
    · intro x
      rw [map_neg,coords_neg]
    · intro x
      rw [map_neg,ordinate_neg]
    · intro x n
      apply ordinate_ne
      rw [←map_add]
      exact ne _ (h _ n)
    · intro x y
      rw [kernel,←map_neg,inj.eq_iff,inj.eq_iff]
  · intro x y
    rw [map_add,map_sub,←factor_pull A inj]
    exact (b x y).linear
  · intro x y
    rw [map_add,map_sub,←factor_pull A inj]
    exact (b x y).product
  · intro x y _ _
    rw [map_add,map_sub,←factor_pull A inj]
    exact (b x y).gap

end Embedded
open RankTwo

/-- The secret scalar occurs only through membership in the cyclic subgroup.
The conclusion refers exclusively to public rank-two seed values. -/
theorem finite_scaled (P Q : W.Point) {n : Nat} (odd : Odd n) (ann : n • P=0)
    (mem : Q ∈ AddSubgroup.zmultiples P) :
    ∃ w F : Index → K,
      Resolved (cubic W) (Secants.scaled coords (represent P Q) w) (represent P Q) factor w F ∧
      Lattice.Matches (inputs coords P Q) (Secants.scaled coords (represent P Q) w) := by
  classical
  let S := AddSubgroup.zmultiples P
  let p : S := ⟨P,AddSubgroup.mem_zmultiples P⟩
  let q : S := ⟨Q,mem⟩
  have r : ∃ j : Int, q=j • p := by
    obtain ⟨j,h⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    exact ⟨j,Subtype.ext h.symm⟩
  have d := secants S.subtype S.subtype_injective (no_two odd ann)
  obtain ⟨w,F,b,m⟩ := scaled_family d p q r
  have e := b.push S.subtype S.subtype_injective factor (factor_pull S.subtype S.subtype_injective)
  rw [represent_map] at e
  rw [inputs_map] at m
  have eq : Secants.scaled (fun x => coords (S.subtype x)) (represent p q) w =
      Secants.scaled coords (represent P Q) w := by
    funext v
    change (coords ((S.subtype.comp (represent p q)) v)).scale (w v^2) = _
    rw [represent_map]
    rfl
  rw [eq] at e m
  exact ⟨w,F,e,m⟩

theorem finite_family (P Q : W.Point) {n : Nat} (odd : Odd n) (ann : n • P=0)
    (mem : Q ∈ AddSubgroup.zmultiples P) :
    ∃ (z : Index → Coordinate K) (w F : Index → K),
      Resolved (cubic W) z (represent P Q) factor w F ∧
      Lattice.Matches (inputs coords P Q) z := by
  obtain ⟨w,F,e,m⟩ := finite_scaled P Q odd ann mem
  exact ⟨_,w,F,e,m⟩
end Curve
end ECDLP.Tate
