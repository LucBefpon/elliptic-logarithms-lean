import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Dense power-basis arithmetic for a monic relation of positive degree.
The relation vector c encodes X^(n+1) = sum c[i] X^i. All intermediate
vectors are materialized with Vector.ofFn. In particular a new shift
does not retain an unevaluated expression for the preceding shift.
-/
namespace ECDLP.GroupReduction.Trace

structure Block {R : Type*} {n : ℕ} (_c : Vector R (n+1)) where
  word : Vector R (n+1)
  deriving DecidableEq

namespace Block
variable {R : Type*} {n : ℕ} {c : Vector R (n+1)}

def make (f : Fin (n+1) → R) : Block c := ⟨Vector.ofFn f⟩
def get (x : Block c) (i : Fin (n+1)) : R := x.word[i.val]

@[simp] lemma get_make (f : Fin (n+1) → R) (i : Fin (n+1)) :
    (make (c:=c) f).get i = f i := by simp [make, get]

@[ext] theorem ext {x y : Block c} (h : ∀ i, x.get i = y.get i) : x = y := by
  cases x
  cases y
  congr 1
  exact Vector.ext fun i hi => h ⟨i,hi⟩

lemma injective : Function.Injective (get (c:=c)) := fun _ _ e => ext (congrFun e)

instance liftSMul {S : Type*} [SMul S R] : SMul S (Block c) :=
  ⟨fun a x => make fun i => a • x.get i⟩

@[simp] lemma get_smul {S : Type*} [SMul S R] (a : S) (x : Block c) (i : Fin (n+1)) :
    (a • x).get i = a • x.get i := get_make _ _

variable [CommRing R]

instance : Zero (Block c) := ⟨make fun _ => 0⟩
instance : Add (Block c) := ⟨fun x y => make fun i => x.get i + y.get i⟩
instance : Neg (Block c) := ⟨fun x => make fun i => -x.get i⟩
instance : Sub (Block c) := ⟨fun x y => make fun i => x.get i - y.get i⟩

@[simp] lemma get_zero (i : Fin (n+1)) : (0 : Block c).get i = 0 := get_make _ _
@[simp] lemma get_add (x y : Block c) (i : Fin (n+1)) :
    (x+y).get i = x.get i + y.get i := get_make _ _
@[simp] lemma get_neg (x : Block c) (i : Fin (n+1)) : (-x).get i = -x.get i := get_make _ _
@[simp] lemma get_sub (x y : Block c) (i : Fin (n+1)) :
    (x-y).get i = x.get i - y.get i := get_make _ _

instance : AddCommGroup (Block c) :=
  Function.Injective.addCommGroup get injective (funext get_zero)
    (fun x y => funext (get_add x y)) (fun x => funext (get_neg x))
    (fun x y => funext (get_sub x y)) (fun x a => funext (get_smul a x))
    (fun x a => funext (get_smul a x))

def coeffs : Block c →+ (Fin (n+1) → R) where
  toFun := get
  map_zero' := funext get_zero
  map_add' x y := funext (get_add x y)

instance liftModule {S : Type*} [Semiring S] [Module S R] : Module S (Block c) :=
  Function.Injective.module S coeffs injective (fun a x => funext (get_smul a x))

@[simp] lemma get_sum {ι : Type*} (s : Finset ι) (f : ι → Block c) (i : Fin (n+1)) :
    (∑ j ∈ s, f j).get i = ∑ j ∈ s, (f j).get i := by
  change coeffs (∑ j ∈ s, f j) i = _
  rw [map_sum, Finset.sum_apply]
  rfl

def single (i : Fin (n+1)) (a : R) : Block c := make fun j => if i=j then a else 0

@[simp] lemma get_single (i j : Fin (n+1)) (a : R) :
    (single (c:=c) i a).get j = if i=j then a else 0 := get_make _ _

instance : One (Block c) := ⟨single 0 1⟩

lemma get_one (i : Fin (n+1)) : (1 : Block c).get i = if 0=i then 1 else 0 :=
  get_single _ _ _

instance [Nontrivial R] : Nontrivial (Block c) := by
  refine ⟨0,1,fun h => ?_⟩
  have eq := congrArg (fun x : Block c => x.get 0) h
  simp [get_one] at eq

/-- One multiplication by X in a fixed power basis. -/
def shift (x : Block c) : Block c :=
  make fun i => Fin.cases 0 (fun j => x.get j.castSucc) i +
    x.get (Fin.last n) * c[i.val]

@[simp] lemma shift_zero_index (x : Block c) :
    (shift x).get 0 = x.get (Fin.last n) * c[0] := by simp [shift]

@[simp] lemma shift_succ_index (x : Block c) (i : Fin n) :
    (shift x).get i.succ = x.get i.castSucc + x.get (Fin.last n)*c[i.succ.val] := by
  simp [shift]

lemma shift_zero : shift (0 : Block c) = 0 := by
  ext i
  cases i using Fin.cases <;> simp

lemma shift_add (x y : Block c) : shift (x+y) = shift x + shift y := by
  ext i
  cases i using Fin.cases <;> simp <;> ring

lemma shift_smul (a : R) (x : Block c) : shift (a • x) = a • shift x := by
  ext i
  cases i using Fin.cases <;> simp <;> ring

def shiftLinear : Block c →ₗ[R] Block c where
  toFun := shift
  map_add' := shift_add
  map_smul' := shift_smul

lemma shift_single (i : Fin n) (a : R) :
    shift (single (c:=c) i.castSucc a) = single i.succ a := by
  ext j
  cases j using Fin.cases <;> simp [Fin.castSucc_ne_last]

lemma shift_last (a : R) : shift (single (c:=c) (Fin.last n) a) =
    make fun i => a*c[i.val] := by
  ext i
  cases i using Fin.cases
  · simp
  · rename_i j
    simp [(Fin.castSucc_ne_last j).symm]

def repeatShift : ℕ → Block c → Block c
  | 0, x => x
  | m+1, x => shift (repeatShift m x)

lemma repeat_one (i : Fin (n+1)) :
    repeatShift i.val (1 : Block c) = single i 1 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ, repeatShift]
    exact (congrArg shift ih).trans (shift_single i _)

lemma repeat_add (m : ℕ) (x y : Block c) :
    repeatShift m (x+y) = repeatShift m x + repeatShift m y := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repeatShift, ih, shift_add]

lemma repeat_smul (m : ℕ) (a : R) (x : Block c) :
    repeatShift m (a • x) = a • repeatShift m x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repeatShift, ih, shift_smul]

lemma repeat_shift (m : ℕ) (x : Block c) :
    repeatShift m (shift x) = shift (repeatShift m x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repeatShift, ih]

end Block
end ECDLP.GroupReduction.Trace
