import Review.formal.GroupTateInput

/-!
The two concrete marker terms. Their definitions use the given curve and
input points, the radix, the annihilator, and ordinary digits. No rank,
unknown logarithm or order information enters the computation.
-/
namespace ECDLP.GroupReduction.RadixBox

open ECDLP.Parameters ECDLP.Tate ECDLP.Tate.RankTwo
variable {b p n D : ℕ}
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {P Q : W.Point}

def orderTerm (n D : ℕ) (P : W.Point) (x : Fin (dim b) → ℤ) : K :=
  let H := Signed.half n P
  Curve.test W (Curve.publicData H H (orderMap (dim b) D))
    (chooseRecipe (orderPicker (dim b)) (precision b))
    (orderG b) (orderIndices D x) (tree b n D)

def logTerm (n D : ℕ) (P Q : W.Point) (x : Fin (dim b) → ℤ) : K :=
  let H := Signed.half n P
  let R := Signed.half n Q
  Curve.test W (Curve.publicData H R (logMap (dim b) D))
    (chooseRecipe (logPicker (dim b)) (precision b))
    (logG b) (logIndices D x) (tree b n D)

lemma shifts {I : Type} {g : I → ℤ} {A : (I → ℤ) →+ Index}
    (data : RadixData b p n D) (hp : n • P = 0) (pn : P ≠ 0) (R : W.Point)
    (base : represent (Signed.half n P) R (A g) = Signed.half n P) :
    represent (Signed.half n P) R (A g + A g) ≠ 0 ∧
    represent (Signed.half n P) R (A g + A g + (A g + A g)) ≠ 0 := by
  have co := Signed.two_unit data.rough
  have eq : represent (Signed.half n P) R (A g + A g) = P := by
    rw [map_add, base, ← two_smul ℕ, Signed.double_half co hp]
  rw [map_add _ (A g + A g), eq]
  exact ⟨pn, doubled_nonzero co hp pn⟩

variable [CharP K p]

lemma marker_char (K : Type) [Field K] [CharP K p] (data : RadixData b p n D) :
    ((tree b n D).order : K) ≠ 0 := by
  rw [(tree_data data).1]
  exact fun e => data.away ((CharP.cast_eq_zero_iff K p _).mp e)

theorem order_support (data : RadixData b p n D)
    (hp : n • P = 0) (pn : P ≠ 0)
    (free : Signed.SingleFree (horizon b) D (Signed.half n P))
    {x : Fin (dim b) → ℤ} (hx : Valid D x) :
    orderTerm n D P x ≠ 0 ↔ (value D x).toNat • P = -P := by
  let H := Signed.half n P
  let v := lattice (value D x+1) 0
  have base : represent H H (orderMap (dim b) D (orderG b)) = H := by
    rw [orderG, order_basis, start]
    simp
  obtain ⟨hg, hd⟩ := shifts data hp pn H base
  have e : represent H H (v+v) = ((value D x).toNat+1) • P :=
    order_projection (Signed.two_unit data.rough) hp (value_nonneg hx)
  have kill : (tree b n D).order • represent H H (v+v) = 0 := by
    rw [(tree_data data).1, e, smul_comm, hp, smul_zero]
  have h := Curve.test_support (order_input data hp pn) (orderMap (dim b) D)
    (order_small free H) (chooseRecipe (orderPicker (dim b)) (precision b))
    (orderG b) (orderIndices D x) (tree b n D) (tree_data data).2.1
    (marker_char K data) v (order_project data x) kill hg hd
  change orderTerm n D P x ≠ 0 ↔ represent H H (v+v) = 0 at h
  rw [h, e, succ_nsmul, add_eq_zero_iff_eq_neg]

theorem log_support (data : RadixData b p n D) (hp : n • P = 0) (hq : n • Q = 0)
    (pn : P ≠ 0) (qn : Q ≠ 0)
    (free : Signed.Free (horizon b) D (Signed.half n P) (Signed.half n Q))
    (member : ∃ k : ℕ, k • P = Q)
    {x : Fin (dim b) → ℤ} (hx : Valid D x) :
    logTerm n D P Q x ≠ 0 ↔ (value D x).toNat • P = Q := by
  let H := Signed.half n P
  let R := Signed.half n Q
  let v := lattice (value D x) (-1)
  have base : represent H R (logMap (dim b) D (logG b)) = H := by
    rw [logG, log_basis_left, start]
    simp
  obtain ⟨hg, hd⟩ := shifts data hp pn R base
  have e : represent H R (v+v) = (value D x).toNat • P - Q :=
    log_projection (Signed.two_unit data.rough) hp hq (value_nonneg hx)
  have kill : (tree b n D).order • represent H R (v+v) = 0 := by
    rw [(tree_data data).1, e, nsmul_sub, smul_comm, hp, hq, smul_zero, sub_zero]
  have h := Curve.test_support (log_input data hp hq pn qn free member) (logMap (dim b) D)
    (log_small free) (chooseRecipe (logPicker (dim b)) (precision b))
    (logG b) (logIndices D x) (tree b n D) (tree_data data).2.1
    (marker_char K data) v (log_project data x) kill hg hd
  change logTerm n D P Q x ≠ 0 ↔ represent H R (v+v) = 0 at h
  rw [h, e, sub_eq_zero]

end ECDLP.GroupReduction.RadixBox
