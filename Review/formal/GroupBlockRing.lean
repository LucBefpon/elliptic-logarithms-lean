import Review.formal.GroupBlock
import Mathlib.Algebra.Algebra.Basic

/-!
Horner multiplication with a quadratic number of coefficient operations.
The proof uses the commuting powers of the shift. It does not require
irreducibility, or even that the coefficient ring is a domain.
-/
namespace ECDLP.GroupReduction.Trace.Block
variable {R : Type*} [CommRing R] {n : ℕ} {c : Vector R (n+1)}

lemma shift_sum {ι : Type*} (s : Finset ι) (f : ι → Block c) :
    shift (∑ i ∈ s, f i) = ∑ i ∈ s, shift (f i) :=
  map_sum shiftLinear f s

def horner {m : ℕ} (f : Fin m → R) (y : Block c) : Block c :=
  (List.finRange m).foldr (fun i z => f i • y + shift z) 0

lemma horner_eq {m : ℕ} (f : Fin m → R) (y : Block c) :
    horner f y = ∑ i, f i • repeatShift i.val y := by
  induction m with
  | zero => simp [horner]
  | succ m ih =>
    rw [horner, List.finRange_succ, List.foldr_cons, List.foldr_map, Fin.sum_univ_succ]
    change f 0 • y + shift (horner (fun i : Fin m => f i.succ) y) = _
    rw [ih, shift_sum]
    simp only [shift_smul, Fin.val_succ, Fin.val_zero, repeatShift]

instance : Mul (Block c) := ⟨fun x y => horner x.get y⟩

lemma mul_eq (x y : Block c) : x*y = ∑ i, x.get i • repeatShift i.val y := horner_eq _ _

lemma mul_one (x : Block c) : x*1 = x := by
  ext j
  rw [mul_eq, get_sum]
  simp [repeat_one, mul_ite]

lemma mul_add (x y z : Block c) : x*(y+z) = x*y+x*z := by
  simp only [mul_eq, repeat_add, smul_add, Finset.sum_add_distrib]

lemma add_mul (x y z : Block c) : (x+y)*z = x*z+y*z := by
  simp only [mul_eq, get_add, add_smul, Finset.sum_add_distrib]

lemma smul_mul (r : R) (x y : Block c) : (r • x)*y = r • (x*y) := by
  simp only [mul_eq, get_smul, smul_eq_mul, Finset.smul_sum, mul_smul]

lemma mul_smul (x : Block c) (r : R) (y : Block c) : x*(r • y) = r • (x*y) := by
  simp only [mul_eq, repeat_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma mul_shift (x y : Block c) : x*shift y = shift (x*y) := by
  simp only [mul_eq, shift_sum, repeat_shift, shift_smul]

lemma mul_repeat (x y : Block c) (m : ℕ) :
    x*repeatShift m y = repeatShift m (x*y) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatShift, mul_shift, ih, repeatShift]

def left (x : Block c) : Block c →ₗ[R] Block c where
  toFun y := x*y
  map_add' := mul_add x
  map_smul' := mul_smul x

lemma mul_left_comm (x y z : Block c) : x*(y*z) = y*(x*z) := by
  rw [mul_eq y z, mul_eq y (x*z)]
  change left x _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul]; exact congrArg (_ • ·) (mul_repeat ..)

lemma mul_comm (x y : Block c) : x*y = y*x := by
  simpa only [mul_one] using mul_left_comm x y 1

lemma mul_assoc (x y z : Block c) : x*y*z = x*(y*z) := by
  rw [mul_comm (x*y), mul_left_comm, mul_comm z y]

lemma zero_mul (x : Block c) : 0*x = 0 := by simp [mul_eq]

instance : CommRing (Block c) where
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul x := (mul_comm _ x).trans (mul_one x)
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero x := (mul_comm x _).trans (zero_mul x)
  left_distrib := mul_add
  right_distrib := add_mul

lemma lift_smul {S : Type*} [CommSemiring S] [Algebra S R] (s : S) (x : Block c) :
    s • x = (algebraMap S R s) • x := by
  ext i
  simp [Algebra.smul_def]

instance liftAlgebra {S : Type*} [CommSemiring S] [Algebra S R] : Algebra S (Block c) :=
  Algebra.ofModule'
    (fun s x => by rw [lift_smul, smul_mul, one_mul, lift_smul s x])
    (fun s x => by rw [lift_smul, mul_smul, mul_one, lift_smul s x])

/-- The residue class of the indeterminate. -/
def root (c : Vector R (n+1)) : Block c := shift 1

lemma mul_root (x : Block c) : x*root c = shift x := by rw [root, mul_shift, mul_one]

lemma pow_root (m : ℕ) : root c ^ m = repeatShift m 1 := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ, mul_root, ih, repeatShift]

lemma pow_lt (i : Fin (n+1)) : root c ^ i.val = single i 1 :=
  (pow_root _).trans (repeat_one _)

lemma relation : root c ^ (n+1) = make (c:=c) fun i => c[i.val] := by
  rw [pow_succ, mul_root]
  have h : root c ^ n = single (Fin.last n) 1 := pow_lt (Fin.last n)
  rw [h, shift_last]
  simp

lemma expand (x : Block c) : ∑ i, x.get i • (root c ^ i.val) = x := by
  simp only [pow_root, ← mul_eq, mul_one]

lemma relation_sum : root c ^ (n+1) =
    ∑ i : Fin (n+1), algebraMap R (Block c) c[i.val] * root c ^ i.val := by
  let x : Block c := make fun i => c[i.val]
  have e := expand x
  simp only [x, get_make, Algebra.smul_def] at e
  exact relation.trans e.symm

end ECDLP.GroupReduction.Trace.Block
