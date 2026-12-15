import Review.formal.LiftCollect
import Review.formal.ClearSeeds

/-!
# The monic ordinate relation

Reduce y² to A y + B before substituting the lifted ordinate. A weighted
sum over the two signs at every auxiliary abscissa computes this linear
map, even though the independent target lifts need not satisfy a cubic.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open Finset
variable {R S I : Type} [CommRing R] [CommRing S]

def recurrence (a b y : R) : ℕ → R
  | 0 => 1
  | 1 => y
  | n+2 => a * recurrence a b y (n+1) + b * recurrence a b y n

theorem recurrence_map (f : R →+* S) (a b y : R) (n : ℕ) :
    f (recurrence a b y n) = recurrence (f a) (f b) (f y) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recurrence]
  | one => simp [recurrence]
  | more n h k => simp only [recurrence,map_add,map_mul,h,k]

theorem root_power {a b y : R} (e : y^2 = a*y+b) (n : ℕ) :
    y^(n+2) = a*y^(n+1)+b*y^n := by
  rw [pow_add,e,pow_succ]
  ring

theorem recurrence_root {a b y : R} (e : y^2 = a*y+b) (n : ℕ) :
    recurrence a b y n = y^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recurrence]
  | one => simp [recurrence]
  | more n h k => rw [recurrence,h,k,root_power e]

structure SplitAt (a b y : R) where
  z : Bool → R
  w : Bool → R
  root : ∀ u, (z u)^2 = a * z u + b
  sum : ∑ u, w u = 1
  moment : ∑ u, w u * z u = y

def splitAt {a b y x z u : R} (hx : x^2=a*x+b) (hz : z^2=a*z+b)
    (hu : (x-z)*u=1) : SplitAt a b y where
  z c := if c then x else z
  w c := if c then (y-z)*u else (x-y)*u
  root := by intro c;cases c <;> assumption
  sum := by simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false];linear_combination hu
  moment := by
    simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
    linear_combination y*hu

theorem SplitAt.expand {a b y : R} (t : SplitAt a b y) (n : ℕ) :
    recurrence a b y n = ∑ u, t.w u * (t.z u)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [recurrence] using t.sum.symm
  | one => simpa [recurrence] using t.moment.symm
  | more n h k =>
    rw [recurrence,h,k,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [root_power (t.root c)]
    ring

namespace Key
variable (E : Key I → R)

def A (i : I) := -(E .a₁ * E (.X i) + E .a₃)

def B (i : I) := E (.X i)^3 + E .a₂ * E (.X i)^2 + E .a₄ * E (.X i) + E .a₆

def replace (y : I → R) (a : Key I) : R :=
  match a with
  | .Y i => y i
  | z => E z

def mask := replace E (fun _ => 1)

def On := ∀ i, E (.Y i)^2 = A E i * E (.Y i) + B E i

abbrev Signs := ∀ i, SplitAt (A E i) (B E i) (E (.Y i))

theorem on_curve {W : WeierstrassCurve.Affine R} {d : Tate.Curve.Data I R}
    (h : d.On W) : On (input W d) := by
  intro i
  have e := (WeierstrassCurve.Affine.equation_iff ..).mp (h i)
  simp only [A,B,input]
  linear_combination e

theorem map_mask (f : R →+* S) (a : Key I) : f (mask E a) = mask (f ∘ E) a := by
  cases a <;> simp [mask,replace]

theorem map_A (f : R →+* S) (i : I) : f (A E i) = A (f ∘ E) i := by simp [A]
theorem map_B (f : R →+* S) (i : I) : f (B E i) = B (f ∘ E) i := by simp [B]

variable [DecidableEq I] [Fintype I]

def mono (u : List (Key I)) :=
  (u.map (mask E)).prod * ∏ i, recurrence (A E i) (B E i) (E (.Y i)) (u.count (.Y i))

def reduced (p : Form (Key I)) := p.terms (mono E)

theorem map_mono (f : R →+* S) (u : List (Key I)) : f (mono E u) = mono (f ∘ E) u := by
  simp only [mono,map_mul,map_list_prod,List.map_map,Function.comp_def,map_mask,
    map_prod,recurrence_map,map_A,map_B]

theorem map_reduced (f : R →+* S) (p : Form (Key I)) :
    f (reduced E p) = reduced (f ∘ E) p := by
  simp only [reduced,Form.terms_map,map_mono]

theorem replace_prod (y : I → R) (u : List (Key I)) :
    (u.map (replace E y)).prod =
      (u.map (mask E)).prod * ∏ i, (y i)^(u.count (.Y i)) := by
  induction u with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons]
    simp_rw [List.count_cons,pow_add,prod_mul_distrib]
    have h : replace E y a = mask E a * ∏ i, y i ^ (if (a == Key.Y i) = true then 1 else 0) := by
      cases a <;> simp [mask,replace,apply_ite, beq_iff_eq]
    rw [h];ring

variable {E}

theorem target (h : On E) (p : Form (Key I)) : reduced E p = p.eval E := by
  rw [reduced,←Form.terms_eval]
  apply p.terms_congr
  intro u _
  have k : replace E (fun i => E (.Y i)) = E := by funext a;cases a <;> rfl
  have e := replace_prod E (fun i => E (.Y i)) u
  rw [k] at e
  simp only [mono,fun i => recurrence_root (h i),e]

def branch (t : Signs E) (s : I → Bool) := replace E fun i => (t i).z (s i)
def weight (t : Signs E) (s : I → Bool) := ∏ i, (t i).w (s i)

theorem signs_mono (t : Signs E) (u : List (Key I)) :
    mono E u = ∑ s, weight t s * (u.map (branch t s)).prod := by
  unfold mono
  simp_rw [fun i => (t i).expand]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [branch,replace_prod,Finset.prod_mul_distrib,weight]
  ring

theorem signs (t : Signs E) (p : Form (Key I)) :
    reduced E p = ∑ s, weight t s * p.eval (branch t s) := by
  simp_rw [reduced,←Form.terms_eval]
  rw [←Form.terms_sum]
  exact p.terms_congr fun u _ => signs_mono t u

end Key
end ECDLP.Clear
