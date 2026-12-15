import Review.formal.TateSchedule
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Executable bounded scans with no enumeration lists

The scalar schedule semantics sums over a `Finset`. Its implementation visits
one index at a time using a strict, descending tail loop. In particular a
scan of the field units does not require constructing a `Fintype` value.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
variable {A B : Type} {m q : ℕ}

def descend (op : A → B → A) (f : Fin m → B) (a : A) : (l : ℕ) → l≤m → A
  | 0, _ => a
  | l+1, h => descend op f (op a (f ⟨l,h⟩)) l (Nat.le_of_succ_le h)

def fold (op : A → B → A) (f : Fin m → B) (a : A) : A := descend op f a m le_rfl

def sum [AddCommMonoid A] (f : Fin m → A) : A := fold (· + ·) f 0
def product [CommMonoid A] (f : Fin m → A) : A := fold (· * ·) f 1

theorem descend_sum [AddCommMonoid A] (f : Fin m → A) (a : A) (l : ℕ) (h : l≤m) :
    descend (· + ·) f a l h = a + ∑ i : Fin l, f (Fin.castLE h i) := by
  induction l generalizing a with
  | zero => simp [descend]
  | succ l ih =>
    rw [descend, ih, Fin.sum_univ_castSucc]
    rw [add_assoc, add_comm (f _)]
    rfl

theorem descend_product [CommMonoid A] (f : Fin m → A) (a : A) (l : ℕ) (h : l≤m) :
    descend (· * ·) f a l h = a * ∏ i : Fin l, f (Fin.castLE h i) := by
  induction l generalizing a with
  | zero => simp [descend]
  | succ l ih =>
    rw [descend, ih, Fin.prod_univ_castSucc]
    rw [mul_assoc, mul_comm (f _)]
    rfl

@[simp] theorem sum_eq [AddCommMonoid A] (f : Fin m → A) : sum f = ∑ i, f i := by
  simp [sum,fold,descend_sum]
@[simp] theorem product_eq [CommMonoid A] (f : Fin m → A) : product f = ∏ i, f i := by
  simp [product,fold,descend_product]

variable [Fact q.Prime]

def units (q : ℕ) [Fact q.Prime] : Fin (q-1) ≃ (ZMod q)ˣ where
  toFun i := Units.mk0 (↑(i.val+1)) <| by
    rw [←ZMod.val_ne_zero, ZMod.val_natCast_of_lt (by omega)]
    omega
  invFun x := ⟨(x:ZMod q).val-1, by
    have := (x:ZMod q).val_lt
    have := (ZMod.val_ne_zero _).mpr x.ne_zero
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (↑(i.val+1) : ZMod q).val - 1 = i.val
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  right_inv x := by
    apply Units.ext
    change (↑((x:ZMod q).val-1+1) : ZMod q) = _
    have := (ZMod.val_ne_zero _).mpr x.ne_zero
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

def eval : Code (ZMod q) → ZMod q
  | .read x => x
  | .unary op a => op.eval (eval a)
  | .binary op a b => op.eval (eval a) (eval b)
  | .loop prod _ f => if prod then product (fun i => eval (f i)) else sum (fun i => eval (f i))
  | .scan f => sum (fun i => eval (f (units q i)))

theorem eval_eq (v : Code (ZMod q)) : eval v = v.run := by
  induction v with
  | read x => rfl
  | unary op a ih => rw [eval,Code.run,ih]
  | binary op a b ih jh => rw [eval,Code.run,ih,jh]
  | loop prod l f ih => simp only [eval,Code.run,product_eq,sum_eq,ih]
  | scan f ih =>
    rw [eval,Code.run,sum_eq]
    exact Fintype.sum_equiv (units q) _ _ (fun i => ih _)

end ECDLP.Tate.Schedule.Exec
