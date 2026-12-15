import Review.formal.TateCRTPrime

/-!
# Integer instruction semantics for signed CRT
All products in the instruction language are reduced after each
multiplication. A register bound counts the unreduced multiplication,
the accumulator and loop counter as well as each nested operation.
A scalar read is the separately charged auxiliary field query.
-/
namespace ECDLP.Tate.Schedule.Integer
set_option autoImplicit false
open Finset ECDLP.SignedCRT

inductive Op where
  | add | sub | mul | mod | div | less | mark

def Op.eval : Op → Int → Int → Int
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .mod, x, y => x%y
  | .div, x, y => x/y
  | .less, x, y => if x<y then 1 else 0
  | .mark, x, y => if x=0 then y else 0

theorem mod_bound (x : Int) {y : Int} (h : y≠0) : (x%y).natAbs ≤ y.natAbs := by
  have := Int.emod_nonneg x h
  have := Int.emod_lt x h
  omega

theorem Op.bound (op : Op) {x y : Int} {a b : Nat}
    (ha : 1≤a) (hb : 1≤b) (hx : x.natAbs≤a) (hy : y.natAbs≤b) :
    (op.eval x y).natAbs≤2*a*b := by
  have l := Nat.le_mul_of_pos_right a hb
  have r := Nat.le_mul_of_pos_left b ha
  rw [mul_assoc]
  cases op <;> rw [eval]
  · exact (Int.natAbs_add_le _ _).trans (by omega)
  · exact (Int.natAbs_sub_le _ _).trans (by omega)
  · rw [Int.natAbs_mul]; exact (Nat.mul_le_mul hx hy).trans (by omega)
  · by_cases z : y=0
    · rw [z,Int.emod_zero]; omega
    exact (mod_bound _ z).trans (by omega)
  · exact (Int.natAbs_ediv_le_natAbs _ _).trans (by omega)
  · split <;> omega
  split <;> omega

inductive Program where
  | lit (x : Int)
  | read (x : Int)
  | binary (op : Op) (a b : Program)
  | sum (length : Nat) (body : Nat → Program)
  | product (length : Nat) (modulus : Program) (body : Nat → Program)

namespace Program

def run : Program → Int
  | .lit x | .read x => x
  | .binary op a b => op.eval a.run b.run
  | .sum l f => ∑ i ∈ range l, (f i).run
  | .product l m f =>
    if m.run=0 then 0 else SignedCRT.product m.run (fun i => (f i).run) l

def elapsed (t : Nat) : Program → Nat
  | .lit _ => 1
  | .read _ => t
  | .binary _ a b => a.elapsed t+b.elapsed t+2
  | .sum l f => 1+∑ i ∈ range l, ((f i).elapsed t+2)
  | .product l m f => m.elapsed t+2+∑ i ∈ range l, ((f i).elapsed t+4)

def peak (s : Nat) : Program → Nat
  | .lit _ => 1
  | .read _ => s
  | .binary _ a b => max (a.peak s) (b.peak s)+3
  | .sum l f => (range l).sup (fun i => (f i).peak s)+4
  | .product l m f => max (m.peak s) ((range l).sup (fun i => (f i).peak s))+6

def magnitude : Program → Nat
  | .lit x | .read x => max 1 x.natAbs
  | .binary _ a b => 2*a.magnitude*b.magnitude
  | .sum l f => (l+1)*max 1 ((range l).sup (fun i => (f i).magnitude))
  | .product l m f =>
    (l+1)*m.magnitude*max 1 ((range l).sup (fun i => (f i).magnitude))

theorem positive (c : Program) : 1≤c.magnitude := by
  induction c with
  | lit | read => simp [magnitude]
  | binary _ _ _ ha hb => rw [magnitude]; exact Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
  | sum => rw [magnitude]; exact Nat.mul_pos (by omega) (by omega)
  | product _ _ _ h _ =>
    rw [magnitude]
    exact Nat.mul_pos (Nat.mul_pos (by omega) h) (by omega)

theorem sum_abs (f : Nat → Int) (l : Nat) {M : Nat}
    (h : ∀ i, i<l → (f i).natAbs≤M) :
    (∑ i ∈ range l, f i).natAbs≤l*M := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih (fun i hi => h i (by omega))) (h l (by omega)))

theorem run_bound (c : Program) : c.run.natAbs≤c.magnitude := by
  induction c with
  | lit | read => simp [run,magnitude]
  | binary op a b ha hb =>
    exact op.bound a.positive b.positive ha hb
  | sum l f ih =>
    rw [run,magnitude]
    refine (sum_abs _ _ (M:=max 1 ((range l).sup (fun i => (f i).magnitude))) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    exact fun i hi => (ih i).trans (le_max_of_le_right
      (Finset.le_sup (f:=fun j => (f j).magnitude) (mem_range.mpr hi)))
  | product l m f hm _ =>
    rw [run,magnitude]
    split
    · simp
    rename_i h
    rw [residue_product]
    exact (mod_bound _ h).trans (hm.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (by omega))))

end Program
end ECDLP.Tate.Schedule.Integer
