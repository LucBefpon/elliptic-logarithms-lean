import Review.formal.TateWindow
import Mathlib.Data.Nat.Log

/-!
# Computing the high-rank input with no secret parameters

Each rank-two lookup uses four cells and one recursive call per binary
digit. Its differences are nonnegative binary offsets, so P and Q may
coincide in an order search. Larger signed differences are required only
in the high-rank circuit.
-/
namespace ECDLP.Tate
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine ECDLP.Tate.Lattice
variable {I K H : Type} [Field K] [AddCommGroup H]

namespace RankTwo
def bits (v : Index) := Nat.log 2 (max (v 0).natAbs (v 1).natAbs)+1

theorem fits_bits (v : Index) : fits (bits v) v := by
  have h : max (v 0).natAbs (v 1).natAbs < 2^bits v :=
    Nat.lt_pow_succ_log_self (by decide) _
  have e : ((2^bits v : Nat) : Int) = (2:Int)^bits v := by simp
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega

theorem binary_ne (P Q : H) (a : P≠0) (b : Q≠0) (c : P+Q≠0)
    (v : Index) (h : binary v) (n : v≠0) : represent P Q v ≠ 0 := by
  have hh (i : Fin 2) : v i=0 ∨ v i=1 := by have := h i; omega
  change v 0 • P+v 1 • Q≠0
  rcases hh 0 with r|r <;> rcases hh 1 with s|s
  · exact False.elim (n (ext r s))
  · simp [r,s,b]
  · simp [r,s,a]
  · simp [r,s,c]

end RankTwo
namespace Curve
open RankTwo
variable [DecidableEq K] {W : Affine K}

structure Input (P Q : W.Point) : Prop where
  odd : ∃ n : Nat, Odd n ∧ n • P=0
  mem : Q ∈ AddSubgroup.zmultiples P
  first : P≠0
  second : Q≠0
  sum : P+Q≠0

theorem order_input (P : W.Point) {n : Nat} (odd : Odd n) (ann : n • P=0) (nz : P≠0) :
    Input P P := by
  have e : P+P≠0 := by
    intro z
    obtain ⟨j,rfl⟩ := odd
    rw [add_smul,one_smul,mul_comm,mul_smul,two_smul,z,smul_zero,zero_add] at ann
    exact nz ann
  exact ⟨⟨n,odd,ann⟩,AddSubgroup.mem_zmultiples P,nz,nz,e⟩

def lookup (P Q : W.Point) (v : Index) :=
  (make (cubic W) (inputs coords P Q) (·⁻¹) (bits v) v).c00

variable {P Q : W.Point} (h : Input P Q)

omit [DecidableEq K] in
theorem field_inv (x : K) (u : IsUnit x) : x*x⁻¹=1 := mul_inv_cancel₀ u.ne_zero

include h in
theorem lookup_eq :
    ∃ w F : Index → K, Resolved (cubic W) (lookup P Q) (represent P Q) factor w F ∧
      lookup P Q = Secants.scaled coords (represent P Q) w := by
  obtain ⟨_,odd,ann⟩ := h.odd
  obtain ⟨w,F,a,m⟩ := finite_scaled P Q odd ann h.mem
  have safe (v : Index) (b : binary v) (n : v≠0) :
      IsUnit (Secants.scaled coords (represent P Q) w v).e :=
    (a.unit_iff v).mpr (binary_ne P Q h.first h.second h.sum v b n)
  have e : lookup P Q = Secants.scaled coords (represent P Q) w := by
    funext v
    exact eval_correct a.family safe m field_inv _ _ (fits_bits v)
  exact ⟨w,F,e.symm ▸ a,e⟩

variable [DecidableEq I]

def publicData (P Q : W.Point) (A : (I → Int) →+ Index) :=
  grid ((represent P Q).comp A) (fun v => lookup P Q (A v))

def evaluate (W : Affine K) (d : Data I K) (t : ∀ v : I → Int, Recipe I v) (v : I → Int) :=
  (t v).eval (cubic W) (d.seeds W (·⁻¹)) (·⁻¹)

variable (A : (I → Int) →+ Index)
  (n : ∀ v, Lattice.Small v → represent P Q (A v)≠0)
include h n

theorem public_data :
    let d := publicData P Q A
    let z := fun v => lookup P Q (A v)
    d.On W ∧ d.Safe ∧ Admissible z ∧ Matches (d.seeds W (·⁻¹)) z := by
  obtain ⟨w,_,a,e⟩ := lookup_eq h
  have m : ∀ v, Lattice.Small v → (represent P Q).comp A v≠0 := n
  have ad := a.admissible A n
  refine ⟨grid_on _ m,grid_safe _ m ad,ad,grid_matches _ m (w:=fun v => w (A v)) ?_⟩
  rw [e]
  rfl

theorem evaluate_eq (t : ∀ v : I → Int, Recipe I v) (v : I → Int) :
    evaluate W (publicData P Q A) t v = lookup P Q (A v) := by
  obtain ⟨_,_,a,_⟩ := lookup_eq h
  obtain ⟨_,_,ad,m⟩ := public_data h A n
  exact (t v).correct (a.pull A).family ad m field_inv

theorem public_resolved (t : ∀ v : I → Int, Recipe I v) :
    ∃ w F : (I → Int) → K, Resolved (cubic W) (evaluate W (publicData P Q A) t)
      ((represent P Q).comp A) factor w F := by
  obtain ⟨_,_,a,_⟩ := lookup_eq h
  have eq : evaluate W (publicData P Q A) t = fun v => lookup P Q (A v) :=
    funext (evaluate_eq h A n t)
  rw [eq]
  exact ⟨_,_,a.pull A⟩

end Curve
end ECDLP.Tate
