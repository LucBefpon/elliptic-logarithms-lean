import Review.formal.GroupLattice
import Review.formal.GroupTateSize

/-! Instantiating both lookup domains and the finite addition tree. -/
namespace ECDLP.GroupReduction.RadixBox
open ECDLP.Parameters ECDLP.Tate ECDLP.Tate.RankTwo
open MathProofs.EllipticThreshold.ThetaMarker

variable {b p n D : ℕ}

def tree (b n D : ℕ) : Tree :=
  if h : D%2 = 1 then radix (factor D h) (dim b) n else .leaf []

lemma tree_data (data : RadixData b p n D) :
    (tree b n D).order = n ∧ (tree b n D).Bounded D ∧
    (Marker.code (tree b n D)).length ≤ 2*dim b ∧
    ∀ u ∈ Marker.code (tree b n D), u.length+1 ≤ 3*dim b ∧
      ∀ z ∈ u, z.fits n D := by
  have odd := Nat.odd_iff.mp data.odd
  have pos := (Nat.two_pow_pos _).trans data.lower
  have room := data.size.trans_lt data.room
  rw [tree, dite_eq_left odd]
  obtain ⟨eq, bd, _⟩ := radix_spec (factor D odd) pos (dim b) n data.positive room
  obtain ⟨count, fits, _⟩ := Marker.compile (factor D odd)
    (d := dim b) pos data.positive room
  exact ⟨eq, bd, count, fits⟩

def start (b : ℕ) : Axis (dim b) := ⟨0, Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _)⟩

def orderG (b : ℕ) := Lattice.basis (start b)

def logG (b : ℕ) := Lattice.basis (Sum.inl (start b) : Axes (dim b))

def orderIndices (D : ℕ) (x : Fin (dim b) → ℤ) (j : ℕ) :=
  eval (orderForm (dim b) D j 0) x

def logIndices (D : ℕ) (x : Fin (dim b) → ℤ) (j : ℕ) :=
  eval (logForm (dim b) D j 0) x

theorem order_project (data : RadixData b p n D) (x : Fin (dim b) → ℤ)
    (j : ℕ) (hj : j ≤ (tree b n D).order) :
    orderMap (dim b) D (orderIndices D x j) = j • lattice (value D x+1) 0 := by
  rw [(tree_data data).1] at hj
  have room : (j : ℤ).natAbs < D^dim b := by
    rw [Int.natAbs_natCast]
    exact hj.trans_lt (data.size.trans_lt data.room)
  rw [orderIndices, order_exact (d := dim b) (Nat.succ_pos _) ((Nat.two_pow_pos _).trans data.lower) room]
  ext i
  simp [lattice]

theorem log_project (data : RadixData b p n D) (x : Fin (dim b) → ℤ)
    (j : ℕ) (hj : j ≤ (tree b n D).order) :
    logMap (dim b) D (logIndices D x j) = j • lattice (value D x) (-1) := by
  rw [(tree_data data).1] at hj
  have room : (j : ℤ).natAbs < D^dim b := by
    rw [Int.natAbs_natCast]
    exact hj.trans_lt (data.size.trans_lt data.room)
  rw [logIndices, log_exact (d := dim b) (Nat.succ_pos _) ((Nat.two_pow_pos _).trans data.lower) room]
  ext i
  simp [lattice]

lemma order_fit (hb : 0 < b) (data : RadixData b p n D)
    {x : Fin (dim b) → ℤ} (hx : Valid D x) (u : List Marker.Gate)
    (hu : u ∈ Marker.code (tree b n D)) (z : Marker.Gate) (hz : z ∈ u)
    (v : Axis (dim b) → ℤ) (hv : v ∈ arguments (orderG b) (orderIndices D x) z) :
    ∀ i, (v i).natAbs ≤ 2^precision b := by
  apply inputs_fit hb data (x := fun j => orderForm (dim b) D j 0)
    (Lattice.small_one _).2 _ hx (tree_data data).1.le (tree_data data).2.1 u hu z hz v hv
  exact fun j _ => order_narrow ((Nat.two_pow_pos _).trans data.lower) (by decide) j

lemma log_fit (hb : 0 < b) (data : RadixData b p n D)
    {x : Fin (dim b) → ℤ} (hx : Valid D x) (u : List Marker.Gate)
    (hu : u ∈ Marker.code (tree b n D)) (z : Marker.Gate) (hz : z ∈ u)
    (v : Axes (dim b) → ℤ) (hv : v ∈ arguments (logG b) (logIndices D x) z) :
    ∀ i, (v i).natAbs ≤ 2^precision b := by
  apply inputs_fit hb data (x := fun j => logForm (dim b) D j 0)
    (Lattice.small_one _).2 _ hx (tree_data data).1.le (tree_data data).2.1 u hu z hz v hv
  exact fun j _ => log_narrow ((Nat.two_pow_pos _).trans data.lower) (by decide) j

section Points
variable {H : Type} [AddCommGroup H] {P Q : H}

lemma half_nonzero (co : Nat.Coprime 2 n) (hp : n • P = 0) (nz : P ≠ 0) :
    Signed.half n P ≠ 0 := by
  intro zero
  exact nz (by rw [← Signed.double_half co hp, zero, smul_zero])

lemma order_projection (co : Nat.Coprime 2 n) (hp : n • P = 0)
    {u : ℤ} (nn : 0 ≤ u) :
    let v := lattice (u+1) 0
    represent (Signed.half n P) (Signed.half n P) (v+v) = (u.toNat+1) • P := by
  intro v
  rw [map_add, ← two_smul ℕ]
  simp [represent, v, lattice, add_smul]
  rw [smul_comm (2 : ℕ) u, Signed.double_half co hp,
    ← natCast_zsmul P u.toNat, Int.toNat_of_nonneg nn]

lemma log_projection (co : Nat.Coprime 2 n) (hp : n • P = 0) (hq : n • Q = 0)
    {u : ℤ} (nn : 0 ≤ u) :
    let v := lattice u (-1)
    represent (Signed.half n P) (Signed.half n Q) (v+v) = u.toNat • P - Q := by
  intro v
  rw [map_add, ← two_smul ℕ]
  simp [represent, v, lattice, ← sub_eq_add_neg]
  rw [smul_sub, smul_comm (2 : ℕ) u, Signed.double_half co hp, Signed.double_half co hq,
    ← natCast_zsmul P u.toNat, Int.toNat_of_nonneg nn]

lemma doubled_nonzero (co : Nat.Coprime 2 n) (hp : n • P = 0) (nz : P ≠ 0) :
    P+P ≠ 0 := by
  rw [← two_smul ℕ]
  exact unit_multiple_ne_zero hp nz co

lemma safe_pair (free : Signed.Free (horizon b) D P Q) : P+Q ≠ 0 := by
  have h : 0 < horizon b := Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _)
  have e := free ({0},∅) ({0},∅) (by simp [h]) (by simp) (by simp [h]) (by simp)
    (by simp)
  simpa [Signed.combination] using e

end Points

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {P Q : W.Point}

theorem order_input (data : RadixData b p n D) (hp : n • P = 0) (nz : P ≠ 0) :
    Curve.Input (Signed.half n P) (Signed.half n P) :=
  Curve.order_input _ (Nat.coprime_two_left.mp (Signed.two_unit data.rough))
    (Signed.half_killed hp) (half_nonzero (Signed.two_unit data.rough) hp nz)

theorem log_input (data : RadixData b p n D) (hp : n • P = 0) (hq : n • Q = 0)
    (pn : P ≠ 0) (qn : Q ≠ 0)
    (free : Signed.Free (horizon b) D (Signed.half n P) (Signed.half n Q))
    (member : ∃ k : ℕ, k • P = Q) : Curve.Input (Signed.half n P) (Signed.half n Q) := by
  have co := Signed.two_unit data.rough
  refine ⟨⟨n, Nat.coprime_two_left.mp co, Signed.half_killed hp⟩, ?_,
    half_nonzero co hp pn, half_nonzero co hq qn, safe_pair free⟩
  obtain ⟨k, rfl⟩ := member
  exact AddSubgroup.mem_zmultiples_iff.mpr
    ⟨k, by rw [natCast_zsmul, Signed.half, Signed.half, smul_comm]⟩

end ECDLP.GroupReduction.RadixBox
