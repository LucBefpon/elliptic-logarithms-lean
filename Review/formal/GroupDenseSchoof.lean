import Review.formal.GroupDense
import Review.formal.GroupTraceTrial
import Review.formal.GroupSchoofBudget

/-!
A computational annihilator. All large extension elements are dense
vectors over the supplied field. The algorithm uses no abstract quotient
basis, auxiliary-field factorization, field enumeration or point-count
input.
-/
namespace ECDLP.GroupReduction.Trace.Dense
open WeierstrassCurve WeierstrassCurve.Affine
variable {K L : Type*} [Field K] [Field L] {W : Affine K} {p q b n l : ℕ}

def query (W : Affine K) (c : Vector K (n+1)) (q j : ℕ) : Program (Extension W c) Bool :=
  Raw.test (W⁄(Extension W c)) q j (.xy (T W c) (Y W c))

variable [DecidableEq K]

def execute (W : Affine K) (c : Vector K (n+1)) (q j : ℕ) : Bool :=
  ((query W c q j).run (Gauss.solve (frame W c) (indices n)) []).1

def trial (W : Affine K) (q l j : ℕ) : Bool := execute W (relation W l) q j

def schoof (W : Affine K) (p q b : ℕ) : ℕ := recoverScalar b p (trial W q)

section Proof
variable [Fintype K] [Algebra K L] [DecidableEq L] [IsAlgClosed L] [W.IsElliptic]

theorem trial_correct (large : 1 < l) (nz : (l:K) ≠ 0) (j : ℕ) :
    ∃ R : (W⁄L).Point, R ≠ 0 ∧ l • R = 0 ∧
      (trial W (Fintype.card K) l j = true ↔
        frob W L (frob W L R) + Fintype.card K • R + j • frob W L R =
        (Fintype.card K+1) • frob W L R) := by
  let c := relation W l
  let : Module.Finite K (Extension W c) := (frame W c).finite
  let post (φ : Extension W c →ₐ[K] L) (a : Bool) :=
    a = true ↔ frob W L (frob W L (point φ)) + Fintype.card K • point φ +
      j • frob W L (point φ) = (Fintype.card K+1) • frob W L (point φ)
  have ok (φ : Extension W c →ₐ[K] L) :
      (query W c (Fintype.card K) j).WP φ (post φ) := by
    have e : (W⁄(Extension W c)).map φ.toRingHom = W⁄L := by
      ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]
    exact Raw.test_correct e (P:=point φ) (p:=.xy (T W c) (Y W c)) ⟨rfl,rfl⟩ j
  obtain ⟨φ, result⟩ := Program.specialization (frame W c) (covers _)
    (query W c (Fintype.card K) j) post ok
  exact ⟨point φ, point_ne_zero φ, torsion large nz φ, result⟩

theorem test_spec [CharP K p] :
    TestSpec (Fintype.card K) p b (frob W L) (trial W (Fintype.card K)) := by
  intro r odd _ prime ne j _
  have nz := auxiliary_nonzero (K:=K) (characteristic_size K p).1 prime ne
  exact trial_correct (by omega) nz j

end Proof

theorem schoof_correct [Finite K] [CharP K p] (W : Affine K) [W.IsElliptic]
    (size : Nat.card K = q) (room : 2*(q+1) ≤ 2^b) :
    0 < schoof W p q b ∧ schoof W p q b ≤ 2^b ∧
      ∀ P : W.Point, schoof W p q b • P = 0 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  subst q
  exact preliminary (L:=AlgebraicClosure K) room test_spec

open Auxiliary in
theorem trial_bounds {j : ℕ} (W : Affine K) (room : 2*(q+1) ≤ 2^b)
    (large : 1 < l) (hi : l < limit b) (hj : j < l) :
    let c := relation W l
    let F := frame W c
    let is := indices (l^2-2)
    let ts := (query W c q j).path (Gauss.solve F is) []
    is.length ≤ rankBound b ∧ ts.length ≤ queries b ∧
      ∀ t ∈ ts, t.2.length ≤ queries b ∧
        (Gauss.columns F is t.1 t.2).length ≤ columnBound b ∧
        Gauss.visits (is.map F.row) (Gauss.columns F is t.1 t.2) ≤ visitBound b := by
  intro c F is ts
  have d : (query W c q j).depth (queries b) :=
    (Raw.test_depth ..).mono (depth_bound room hi hj)
  have rank : is.length ≤ rankBound b := by
    have sq : 1 < l^2 := one_lt_pow₀ large (by decide : (2:ℕ) ≠ 0)
    unfold is rankBound
    rw [count]
    exact Nat.mul_le_mul_left _ ((show l^2-2+1 ≤ l^2 by omega).trans (Nat.pow_le_pow_left hi.le _))
  obtain ⟨len,live⟩ := Program.path_bound d (Gauss.solve F is) []
  refine ⟨rank,len,?_⟩
  intro t ht
  have state : t.2.length ≤ queries b := by simpa using live t ht
  have cols : (Gauss.columns F is t.1 t.2).length ≤ columnBound b := by
    rw [Gauss.column_count]
    exact Nat.mul_le_mul (Nat.succ_le_succ state) rank
  refine ⟨state,cols,(Gauss.visits_le ..).trans ?_⟩
  rw [List.length_map]
  exact Nat.mul_le_mul rank (by omega)

end ECDLP.GroupReduction.Trace.Dense
