import Review.formal.GroupGeometric
import Review.formal.GroupHeightCompose

/-!
Reduced rational representatives of the abscissas of geometric
endomorphisms. Degree is well-defined, positive off zero, and multiplicative
for a composite.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter
variable {K : Type*} [Field K] {W : Affine K}

lemma Height.pair {A B : K[X]} (nz : B ≠ 0) (cop : IsCoprime A B) :
    Height ![A,B] (max A.natDegree B.natDegree) := by
  constructor
  · intro i
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..
  · intro eq
    rcases le_total A.natDegree B.natDegree with h|h
    · have e : B.coeff (max A.natDegree B.natDegree) = 0 := congrFun eq 1
      rw [max_eq_right h, coeff_natDegree] at e
      exact leadingCoeff_ne_zero.mpr nz e
    · by_cases ne : A = 0
      · have e : B.coeff (max A.natDegree B.natDegree) = 0 := congrFun eq 1
        rw [ne, natDegree_zero, max_eq_right (Nat.zero_le _), coeff_natDegree] at e
        exact leadingCoeff_ne_zero.mpr nz e
      have e : A.coeff (max A.natDegree B.natDegree) = 0 := congrFun eq 0
      rw [max_eq_left h, coeff_natDegree] at e
      exact leadingCoeff_ne_zero.mpr ne e
  · intro x e
    obtain ⟨u,v,h⟩ := cop
    have z := congrArg (Polynomial.eval x) h
    have a : A.eval x = 0 := congrFun e 0
    have b : B.eval x = 0 := congrFun e 1
    simp [a,b] at z

lemma xrep_affine (P : W.Point) (nz : P ≠ 0) : P.xRep = ![abscissa P,1] := by
  cases P
  · exact False.elim (nz rfl)
  · rfl

lemma scale_ratio {ι : Type*} {u v z : ι → K} {s t : K}
    (e1 : u = s • z) (e2 : v = t • z) (nz : t ≠ 0) :
    ∃ a : K, u = a • v := by
  refine ⟨s/t, ?_⟩
  rw [e1, e2, smul_smul, div_mul_cancel₀ _ nz]

variable [DecidableEq K] {f g : End W} {d e : ℕ}

def HasDegree (f : End W) (d : ℕ) : Prop :=
  ∃ U : Fin 2 → K[X], Height U d ∧ ∀ᶠ P in cofinite,
    ∃ a : K, a ≠ 0 ∧ atX U (abscissa P) = a • (f P).xRep

lemma HasDegree.zero : HasDegree (0 : End W) 0 := by
  refine ⟨![1,0], ⟨?_,?_,?_⟩, Eventually.of_forall fun P => ⟨1,one_ne_zero,?_⟩⟩
  · intro i
    fin_cases i <;> simp
  · intro eq
    have h : (1 : K[X]).coeff 0 = 0 := congrFun eq 0
    simp at h
  · intro x eq
    have h : (1 : K[X]).eval x = 0 := congrFun eq 0
    simp at h
  · ext i
    fin_cases i <;> simp [atX]

lemma HasDegree.power (n : ℕ)
    (eq : ∀ P : W.Point, P ≠ 0 → (f P).xRep = ![abscissa P ^ n, 1]) :
    HasDegree f n := by
  have h := Height.pair (A:=(X:K[X])^n) one_ne_zero isCoprime_one_right
  rw [natDegree_X_pow, natDegree_one, max_eq_left (Nat.zero_le _)] at h
  refine ⟨_, h, ?_⟩
  filter_upwards [eventually_cofinite_ne (0 : W.Point)] with P nz
  refine ⟨1,one_ne_zero,?_⟩
  rw [eq P nz, one_smul]
  ext i
  fin_cases i <;> simp [atX]

lemma HasDegree.identity : HasDegree (AddMonoidHom.id W.Point) 1 := by
  apply power
  intro P nz
  rw [pow_one]
  exact xrep_affine P nz

lemma HasDegree.comp (hf : HasDegree f d) (hg : HasDegree g e) (geo : Geometric g)
    (ng : g ≠ 0) : HasDegree (f.comp g) (d*e) := by
  obtain ⟨U,hu,u⟩ := hf
  obtain ⟨V,hv,v⟩ := hg
  refine ⟨_, hu.composite hv, ?_⟩
  filter_upwards [v, (geo.tendsto ng).eventually u, geo.affine ng] with P vp up nz
  obtain ⟨s,ns,es⟩ := vp
  obtain ⟨t,nt,et⟩ := up
  refine ⟨s^d*t, mul_ne_zero (pow_ne_zero _ ns) nt, ?_⟩
  rw [substitute_eval, es, xrep_affine _ nz, homogeneous_affine hu, et, smul_smul]
  rfl

variable [IsAlgClosed K] [W.IsElliptic]

lemma Geometric.hasDegree (hf : Geometric f) : ∃ d, HasDegree f d := by
  by_cases nf : f = 0
  · rw [nf]
    exact ⟨0, HasDegree.zero⟩
  obtain ⟨A,B,nz,cop,a⟩ := hf.x.even_quotient (by
    intro P
    rw [map_neg, neg_abscissa])
  refine ⟨_, _, Height.pair nz cop, ?_⟩
  filter_upwards [a,hf.affine nf,generic_nonzero W nz] with P e hp n
  refine ⟨B.eval (abscissa P), n, ?_⟩
  rw [xrep_affine _ hp]
  ext i
  fin_cases i
  · exact e.symm.trans (mul_comm _ _)
  · simp [atX]

lemma HasDegree.unique (h : HasDegree f d) (k : HasDegree f e) : d = e := by
  obtain ⟨U,hu,u⟩ := h
  obtain ⟨V,hv,v⟩ := k
  apply hu.unique hv
  apply generic_cross (W:=W)
  filter_upwards [u,v] with P up vp
  obtain ⟨s,_,es⟩ := up
  obtain ⟨t,nt,et⟩ := vp
  exact scale_ratio es et nt

lemma HasDegree.positive (h : HasDegree f d) (geo : Geometric f) (nf : f ≠ 0) :
    0 < d := by
  by_contra! neg
  have dz : d = 0 := Nat.eq_zero_of_le_zero neg
  subst d
  obtain ⟨U,hu,u⟩ := h
  let x := (U 0).coeff 0 / (U 1).coeff 0
  have avoid : ∀ᶠ Q : W.Point in cofinite, abscissa Q ≠ x :=
    (abscissa_tendsto W).eventually (eventually_cofinite_ne x)
  obtain ⟨P,up,hp,ne⟩ := (u.and ((geo.affine nf).and ((geo.tendsto nf).eventually avoid))).exists
  obtain ⟨s,ns,es⟩ := up
  rw [xrep_affine _ hp] at es
  have a : (U 0).eval (abscissa P) = s * abscissa (f P) := congrFun es 0
  have b : (U 1).eval (abscissa P) = s * 1 := congrFun es 1
  rw [eq_C_of_natDegree_le_zero (hu.bound 0), eval_C] at a
  rw [eq_C_of_natDegree_le_zero (hu.bound 1), eval_C, mul_one] at b
  apply ne
  unfold x
  rw [a,b,mul_div_cancel_left₀ _ ns]

end ECDLP.GroupReduction.Trace
