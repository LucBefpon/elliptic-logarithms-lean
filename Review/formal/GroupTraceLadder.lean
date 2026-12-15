import Review.formal.GroupHeightMap

/-!
The polynomial test-point ladder. Every finite input is allowed, including
a point of order two. The add-sub identity supplies the common nonzero scale.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace.Ladder
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

def dbl (W : WeierstrassCurve R) (u : Fin 2 → R) : Fin 2 → R :=
  let a := kum W (sym u u)
  ![a 0, a 1]

def next (W : WeierstrassCurve R) (x : R) (u v : Fin 2 → R) : Fin 2 → R :=
  let a := kum W (sym u v)
  ![a 1 - a 2 * x, a 2]

def pair (W : WeierstrassCurve R) (x : R) (n : ℕ) : Fin 2 → R :=
  if n = 0 then ![1,0]
  else if n = 1 then ![x,1]
  else if n%2 = 0 then dbl W (pair W x (n/2))
  else next W x (pair W x (n/2+1)) (pair W x (n/2))
termination_by n
decreasing_by all_goals omega

lemma pair_zero (W : WeierstrassCurve R) (x : R) : pair W x 0 = ![1,0] := by rw [pair]; simp
lemma pair_one (W : WeierstrassCurve R) (x : R) : pair W x 1 = ![x,1] := by rw [pair]; simp
lemma pair_even (W : WeierstrassCurve R) (x : R) {j : ℕ} (pos : 0 < j) :
    pair W x (2*j) = dbl W (pair W x j) := by
  rw [pair, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show 2*j/2=j by omega]
lemma pair_odd (W : WeierstrassCurve R) (x : R) {j : ℕ} (pos : 0 < j) :
    pair W x (2*j+1) = next W x (pair W x (j+1)) (pair W x j) := by
  rw [pair, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), show (2*j+1)/2=j by omega]

lemma induction (motive : ℕ → Prop) (base : motive 1)
    (even : ∀ j, 0 < j → motive j → motive (2*j))
    (odd : ∀ j, 0 < j → motive (j+1) → motive j → motive (2*j+1)) :
    ∀ n, 0 < n → motive n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases e : n = 1
    · rwa [e]
    by_cases p : n%2 = 0
    · rw [show n = 2*(n/2) by omega]
      exact even _ (by omega) (ih _ (by omega) (by omega))
    · rw [show n = 2*(n/2)+1 by omega]
      exact odd _ (by omega) (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

lemma map_dbl (f : R →+* S) (W : WeierstrassCurve R) (u : Fin 2 → R) :
    f ∘ dbl W u = dbl (W.map f) (f ∘ u) := by
  ext i
  fin_cases i <;> simp [dbl, kum, sym, map_ofNat]

lemma map_next (f : R →+* S) (W : WeierstrassCurve R) (x : R) (u v : Fin 2 → R) :
    f ∘ next W x u v = next (W.map f) (f x) (f ∘ u) (f ∘ v) := by
  ext i
  fin_cases i <;> simp [next, kum, sym, map_ofNat]

lemma map_pair (f : R →+* S) (W : WeierstrassCurve R) (x : R) (n : ℕ) :
    f ∘ pair W x n = pair (W.map f) (f x) n := by
  rcases Nat.eq_zero_or_pos n with e|pos
  · subst n
    ext i
    fin_cases i <;> simp [pair_zero]
  revert n
  apply induction
  · ext i
    fin_cases i <;> simp [pair_one]
  · intro j hj ih
    rw [pair_even W x hj, pair_even _ _ hj, map_dbl, ih]
  · intro j hj ih1 ih2
    rw [pair_odd W x hj, pair_odd _ _ hj, map_next, ih1, ih2]

variable {K L : Type*} [Field K] [Field L]

def denominator (W : WeierstrassCurve K) (n : ℕ) := pair (W.map C) X n 1

lemma denominator_eval (W : WeierstrassCurve K) (f : K →+* L) (n : ℕ) (x : L) :
    (denominator W n).eval₂ f x = pair (W.map f) x n 1 := by
  have h := map_pair (eval₂RingHom f x) (W.map C) X n
  have e : (W.map C).map (eval₂RingHom f x) = W.map f := by ext <;> simp
  rw [e, show (eval₂RingHom f x) X = x from eval₂_X ..] at h
  exact congrFun h 1

variable [DecidableEq K] {W : Affine K}
lemma dbl_spec (P : W.Point) (c : K) (nc : c ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ dbl W (c • P.xRep) = t • (P+P).xRep := by
  obtain ⟨t, nz, eq⟩ := add_sub P P
  rw [sub_self, Point.xRep_zero] at eq
  refine ⟨(c*c)^2*t, by exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero nc nc)) nz, ?_⟩
  unfold dbl
  rw [sym_scale, kum_scale, eq]
  ext i
  fin_cases i <;> simp [sym] <;> ring

lemma next_spec (P Q : W.Point) {x y : K} (a : W.Nonsingular x y)
    (diff : P-Q = Point.some x y a) (b c : K) (nb : b ≠ 0) (nc : c ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ next W x (b • P.xRep) (c • Q.xRep) = t • (P+Q).xRep := by
  obtain ⟨t, nz, eq⟩ := add_sub P Q
  rw [diff, Point.xRep_some] at eq
  refine ⟨(b*c)^2*t, mul_ne_zero (pow_ne_zero _ (mul_ne_zero nb nc)) nz, ?_⟩
  unfold next
  rw [sym_scale, kum_scale, eq]
  ext i
  fin_cases i <;> simp [sym] <;> ring

lemma pair_spec {x y : K} (a : W.Nonsingular x y) (n : ℕ) (pos : 0 < n) :
    ∃ t : K, t ≠ 0 ∧ pair W x n = t • (n • Point.some x y a).xRep := by
  let P := Point.some x y a
  revert n
  apply induction
  · exact ⟨1, one_ne_zero, by simp [pair_one]⟩
  · intro j hj ih
    obtain ⟨t, nz, eq⟩ := ih
    rw [pair_even _ _ hj, eq, mul_smul, two_smul]
    exact dbl_spec (j • P) t nz
  · intro j hj ih1 ih2
    obtain ⟨b, nb, e1⟩ := ih1
    obtain ⟨c, nc, e2⟩ := ih2
    have s : (2*j+1) • P = (j+1) • P + j • P := by
      rw [← add_smul, show 2*j+1=j+1+j by omega]
    have d : (j+1) • P - j • P = P := by rw [add_smul, one_smul]; abel
    rw [pair_odd _ _ hj, e1, e2, s]
    exact next_spec _ _ a d _ _ nb nc

lemma hit_iff {x y : K} (a : W.Nonsingular x y) (n : ℕ) (pos : 0 < n) :
    pair W x n 1 = 0 ↔ n • Point.some x y a = 0 := by
  obtain ⟨t, nz, eq⟩ := pair_spec a n pos
  rw [eq, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right nz]
  cases n • Point.some x y a <;> simp [Point.xRep]
  rfl

end ECDLP.GroupReduction.Trace.Ladder
