import Review.formal.GroupEndDegree
import Review.formal.GroupTraceCRT

/-!
Degree polarization for actual elliptic-curve endomorphisms on geometric
points, and its consequence for a power map on the two coordinates.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
  {W : Affine K} [W.IsElliptic]

lemma HasDegree.parallelogram {f g : End W} {d e a b : ℕ}
    (hf : HasDegree f d) (hg : HasDegree g e) (hp : HasDegree (f+g) a)
    (hm : HasDegree (f-g) b) : a+b = 2*(d+e) := by
  obtain ⟨U,hu,u⟩ := hf
  obtain ⟨V,hv,v⟩ := hg
  obtain ⟨R,hr,r⟩ := hp
  obtain ⟨S,hs,s⟩ := hm
  rw [two_mul]
  apply (hr.symmetric hs).unique ((hu.symmetric hv).kummer W)
  apply generic_cross (W:=W)
  filter_upwards [u,v,r,s] with P up vp rp sp
  obtain ⟨i,ni,ei⟩ := up
  obtain ⟨j,nj,ej⟩ := vp
  obtain ⟨k,_,ek⟩ := rp
  obtain ⟨l,_,el⟩ := sp
  obtain ⟨t,nt,eq⟩ := add_sub (f P) (g P)
  rw [sym_eval, kum_eval, sym_eval, ei, ej, ek, el, sym_scale, sym_scale,
    kum_scale, eq, smul_smul]
  exact scale_ratio rfl rfl (mul_ne_zero (pow_ne_zero _ (mul_ne_zero ni nj)) nt)

abbrev Maps (W : Affine K) [W.IsElliptic] := ↥(geometric W)

def valDegree (f : Maps W) : ℕ :=
  Classical.choose (Geometric.hasDegree (f:=f.val) f.property)

lemma valDegree_spec (f : Maps W) : HasDegree f.val (valDegree f) :=
  Classical.choose_spec (Geometric.hasDegree (f:=f.val) f.property)

def heightDegree (W : Affine K) [W.IsElliptic] : Degree (Maps W) where
  d f := valDegree f
  zero := by
    have e := (valDegree_spec (0 : Maps W)).unique HasDegree.zero
    rw [e, Nat.cast_zero]
  pos := by
    intro x ne
    have h : x.val ≠ 0 := fun e => ne (Subtype.ext e)
    exact_mod_cast (valDegree_spec x).positive x.property h
  para := by
    intro x y
    exact_mod_cast (valDegree_spec x).parallelogram (valDegree_spec y)
      (valDegree_spec (x+y)) (valDegree_spec (x-y))

lemma height_eq (f : Maps W) {d : ℕ} (h : HasDegree f.val d) :
    (heightDegree W).d f = d :=
  congrArg (Nat.cast : ℕ → ℤ) ((valDegree_spec f).unique h)

def ev (P : W.Point) : Maps W →+ W.Point where
  toFun f := f.val P
  map_zero' := rfl
  map_add' _ _ := rfl

structure Power (q : ℕ) (F : End W) : Prop where
  inj : Function.Injective F
  x : ∀ P, abscissa (F P) = abscissa P ^ q
  y : ∀ P, ordinate (F P) = ordinate P ^ q

namespace Power
variable {F : End W} {q : ℕ} (power : Power q F)
include power

omit [IsAlgClosed K] [W.IsElliptic] in
lemma live {P : W.Point} (nz : P ≠ 0) : F P ≠ 0 :=
  fun e => nz (power.inj (e.trans (map_zero F).symm))

omit [IsAlgClosed K] [W.IsElliptic] in
lemma geo : Geometric F where
  affine _ := (eventually_cofinite_ne _).mono fun _ h => power.live h
  x := (RatCoord.x.pow q).congr (Eventually.of_forall fun P => (power.x P).symm)
  y := (RatCoord.y.pow q).congr (Eventually.of_forall fun P => (power.y P).symm)

omit [IsAlgClosed K] [W.IsElliptic] in
lemma degree : HasDegree F q := by
  apply HasDegree.power
  intro P hp
  rw [xrep_affine _ (power.live hp), power.x]

omit [IsAlgClosed K] [W.IsElliptic] in
lemma square : Power (q^2) (F.comp F) where
  inj := power.inj.comp power.inj
  x P := by rw [AddMonoidHom.comp_apply, power.x, power.x, ← pow_mul, sq]
  y P := by rw [AddMonoidHom.comp_apply, power.y, power.y, ← pow_mul, sq]

/-- A power endomorphism has a positive annihilator of all its fixed
points. The same scalar is recovered by every small-prime trial. -/
theorem certificate (large : 1 < q) :
    ∃ n, 0 < n ∧ n < 2*(q+1) ∧ Holds q n F := by
  let I : Maps W := ⟨AddMonoidHom.id _, Geometric.identity⟩
  let J : Maps W := ⟨F, power.geo⟩
  let Z : Maps W := ⟨F.comp F, power.square.geo⟩
  have identity : (heightDegree W).d I = 1 := by
    rw [height_eq I HasDegree.identity, Nat.cast_one]
  have first : (heightDegree W).d J = q := height_eq J power.degree
  have second : (heightDegree W).d Z = (q:ℤ)^2 := by
    rw [height_eq Z power.square.degree, Nat.cast_pow]
  have ni : (J-I).val ≠ 0 := by
    intro bad
    have e : J = I := sub_eq_zero.mp (Subtype.ext bad)
    rw [e, identity] at first
    omega
  have a : (Z-J).val = J.val.comp (J-I).val := by
    ext P
    change F (F P) - F P = F (F P - P)
    rw [map_sub]
  have b : (Z-I).val = (J+I).val.comp (J-I).val := by
    ext P
    change F (F P) - P = F (F P - P) + (F P - P)
    rw [map_sub]
    abel
  have shift := power.degree.comp (valDegree_spec (J-I)) (J-I).property ni
  have diff := (valDegree_spec (J+I)).comp (valDegree_spec (J-I)) (J-I).property ni
  have orbit : (heightDegree W).Orbit q I J Z := by
    refine ⟨large, identity, first, second, ?_, ?_⟩
    · rw [height_eq (Z-J) (a.symm ▸ shift), Nat.cast_mul]
      rfl
    · rw [height_eq (Z-I) (b.symm ▸ diff), Nat.cast_mul]
      rfl
  exact of_orbit orbit ev (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Power
end ECDLP.GroupReduction.Trace
