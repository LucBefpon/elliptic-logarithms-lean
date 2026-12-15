import Review.formal.GroupSchoof

/-!
Uniform sizes of every auxiliary-prime path. These count decisions, the
sizes of the active polynomial-quotient and coefficient arrays, and
Gaussian column scans and updates. A field element or an algebra vector
is not a single bit operation.
-/
namespace ECDLP.GroupReduction.Trace

namespace Program
variable {A B : Type*}

/-- Proof-side trace of the actual tests and generator lists at those
tests. The computation does not keep a trace. -/
def path (solve : A → List A → Option A) (p : Program A B)
    (J : List A) : List (A × List A) :=
  match p with
  | .done _ => []
  | .ask h k =>
    (h,J) :: match solve h J with
      | none => (k none).path solve (h::J)
      | some u => (k (some u)).path solve J

lemma path_bound {p : Program A B} {n : ℕ} (d : p.depth n)
    (solve : A → List A → Option A) (J : List A) :
    (p.path solve J).length ≤ n ∧ ∀ t ∈ p.path solve J, t.2.length ≤ J.length+n := by
  induction p generalizing J n with
  | done => simp [path]
  | ask h k ih =>
    rw [depth] at d
    have := d.1
    rw [path]
    split
    · obtain ⟨len,live⟩ := ih none (d.2 none) (h::J)
      rw [List.length_cons]
      refine ⟨by omega, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t
        exact Nat.le_add_right _ _
      · have a := live _ e
        rw [List.length_cons] at a
        omega
    · rename_i u _
      obtain ⟨len,live⟩ := ih (some u) (d.2 (some u)) J
      rw [List.length_cons]
      refine ⟨by omega, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with e|e
      · subst t
        exact Nat.le_add_right _ _
      · exact (live _ e).trans (by omega)

end Program

namespace Gauss
variable {K A : Type*} [Field K] [DecidableEq K] [AddCommGroup A] [Module K A]

def scans (r : A →ₗ[K] K) : List (A × A) → ℕ
  | [] => 0
  | p::V => if r p.1 = 0 then scans r V + 1 else 1

lemma scans_le (r : A →ₗ[K] K) (V : List (A × A)) : scans r V ≤ V.length := by
  induction V with
  | nil => exact le_rfl
  | cons p V ih => rw [scans, List.length_cons]; split <;> omega

/-- One charge per column inspected or updated, including the target. -/
def visits : List (A →ₗ[K] K) → List (A × A) → ℕ
  | [], _ => 0
  | r::rs, V =>
    scans r V + match pivot r V with
      | none => visits rs V
      | some p => V.length+1 + visits rs (V.map (step r p))

lemma visits_le (rs : List (A →ₗ[K] K)) (V : List (A × A)) :
    visits rs V ≤ rs.length * (2*V.length+1) := by
  induction rs generalizing V with
  | nil => simp [visits]
  | cons r rs ih =>
    have scan := scans_le r V
    rw [visits, List.length_cons, Nat.succ_mul]
    split
    · have := ih V
      omega
    · rename_i p _
      have := ih (V.map (step r p))
      rw [List.length_map] at this
      exact (Nat.add_le_add scan (Nat.add_le_add (le_refl (V.length+1)) this)).trans (by omega)

end Gauss

namespace Auxiliary
open WeierstrassCurve SignedCRT

def limit (b : ℕ) := span 2 (b+b)
def queries (b : ℕ) := 16*b+46
def rankBound (b : ℕ) := 2*(limit b)^2
def columnBound (b : ℕ) := (queries b+1)*rankBound b
def visitBound (b : ℕ) := rankBound b*(2*columnBound b+1)

lemma limit_eq (b : ℕ) : limit b = 16*(2*b+6)^2+1 := by
  unfold limit span bound
  ring

lemma limit_bits (b : ℕ) : limit b ≤ 2^(2*b+10) := by
  have a : 2*b+6 ≤ 6*2^b := by have : b < 2^b := Nat.lt_two_pow_self; omega
  have h := Nat.pow_le_pow_left a 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm b 2] at h
  rw [limit_eq, pow_add]
  have : 0 < 2^(2*b) := Nat.two_pow_pos _
  omega

lemma bits_le {x b : ℕ} (pos : 0 < b) (lt : x < 2^b) : Raw.bits x ≤ b := by
  by_cases z : x=0
  · subst x
    exact pos
  exact (Nat.log2_lt z).mpr lt

lemma depth_bound {b q l j : ℕ} (room : 2*(q+1) ≤ 2^b)
    (hi : l < limit b) (hj : j < l) : Raw.maxQueries q j ≤ queries b := by
  have pos : 0 < b := by
    by_contra! h
    rw [show b=0 by omega, pow_zero] at room
    omega
  have a := bits_le pos (show q < 2^b by omega)
  have c := bits_le pos (show q+1 < 2^b by omega)
  have d := bits_le (by omega : 0 < 2*b+10) ((hj.trans hi).trans_le (limit_bits b))
  unfold Raw.maxQueries queries
  omega

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {W : Affine K} {b l j : ℕ}

noncomputable def trail (W : Affine K) (j : ℕ) (h : 0 < (D W l).natDegree) :=
  (query W l j).path (Gauss.solve (frame h) (indices W l)) []

theorem trial_bounds (W : Affine K) (room : 2*(Fintype.card K+1) ≤ 2^b)
    (large : 1 < l) (nz : (l:K) ≠ 0) (hi : l < limit b) (hj : j < l) :
    let h := Ladder.denominator_positive W large nz
    let F := frame h
    let is := indices W l
    let ts := trail W j h
    is.length ≤ rankBound b ∧ ts.length ≤ queries b ∧
      ∀ t ∈ ts, t.2.length ≤ queries b ∧
        (Gauss.columns F is t.1 t.2).length ≤ columnBound b ∧
        Gauss.visits (is.map F.row) (Gauss.columns F is t.1 t.2) ≤ visitBound b := by
  intro h F is ts
  have d := (query_depth W l j).mono (depth_bound room hi hj)
  have rank : is.length ≤ rankBound b := by
    unfold is rankBound
    rw [count W large nz, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hi.le _))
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

end Auxiliary
end ECDLP.GroupReduction.Trace
