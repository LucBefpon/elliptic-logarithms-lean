import Review.formal.TateCRTRegister

/-!
# Register bounds for integer scans
Bodies are used only at indices below the scan length. The modular
product enters as an instruction backed by its sequential loop.
-/
namespace ECDLP.Tate.Schedule.Integer.Register
set_option autoImplicit false
open Finset ECDLP.SignedCRT
variable {N p d k e r l : Nat} {x : Int} {f : Nat → Int}

def body (a : ∀ i, i<l → Register N p d k (f i)) (i : Nat) : Program :=
  if h : i<l then (a i h).code else .lit 0

theorem body_eq (a : ∀ i, i<l → Register N p d k (f i)) {i : Nat} (hi : i<l) :
    (body a i).run=f i := by rw [body,dite_eq_left hi,(a i hi).exact]

theorem fold_time (a : ∀ i, i<l → Register N p d k (f i)) (len : l≤N)
    {t seed overhead : Nat} (ht : 1≤t)
    (hs : seed≤fan N^d*t+2) (ho : overhead≤4) :
    seed+∑ i ∈ range l, ((body a i).elapsed t+overhead)≤fan N^(d+1)*t := by
  have v : 1≤fan N^d*t := Nat.mul_pos (Nat.pow_pos fan_pos) ht
  have b (i : Nat) (hi : i ∈ range l) : (body a i).elapsed t+overhead ≤ fan N^d*t*5 := by
    rw [body,dite_eq_left (mem_range.mp hi)]
    have := (a _ (mem_range.mp hi)).time t ht
    omega
  have m := sum_le_card_nsmul (range l) _ _ b
  rw [card_range,smul_eq_mul] at m
  have h : 3+5*l≤fan N := by unfold fan; omega
  rw [pow_succ,mul_right_comm]
  calc
    _ ≤ fan N^d*t*3 + l*(fan N^d*t*5) := Nat.add_le_add (by omega) m
    _ = fan N^d*t*(3+5*l) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem fold_live (a : ∀ i, i<l → Register N p d k (f i)) {s : Nat} (hs : 1≤s) :
    (range l).sup (fun i => (body a i).peak s) ≤ s+6*d := by
  apply Finset.sup_le
  intro i hi
  rw [body,dite_eq_left (mem_range.mp hi)]
  exact (a _ _).live s hs

theorem fold_mag (a : ∀ i, i<l → Register N p d k (f i)) :
    Program.cap (body a) l≤size N p^k := by
  apply max_le (Nat.pow_pos size_pos)
  apply Finset.sup_le
  intro i hi
  rw [body,dite_eq_left (mem_range.mp hi)]
  exact (a _ _).mag

def sum (len : l≤N) (a : ∀ i, i<l → Register N p d k (f i)) :
    Register N p (d+1) (k+1) (∑ i ∈ range l, f i) where
  code := .sum l (body a)
  exact := by
    rw [Program.run]
    exact sum_congr rfl (fun i hi => body_eq a (mem_range.mp hi))
  time t ht := fold_time a len ht (seed:=1) (by omega) (overhead:=2) (by decide)
  live s hs := by rw [Program.peak]; have := fold_live a hs; omega
  mag := by
    rw [Program.magnitude,pow_succ,mul_comm]
    exact Nat.mul_le_mul (fold_mag a) (by unfold size; omega)

def product (len : l≤N) (z : Register N p d k x) (hz : x≠0)
    (a : ∀ i, i<l → Register N p d r (f i)) :
    Register N p (d+1) (k+r+1) (SignedCRT.product x f l) where
  code := .product l z.code (body a)
  exact := by
    rw [Program.run,z.exact,ite_eq_right hz,residue_product,residue_product]
    exact congrArg (·%x) (prod_congr rfl (fun i hi => body_eq a (mem_range.mp hi)))
  time t ht := fold_time a len ht (seed:=z.code.elapsed t+2)
    (Nat.add_le_add_right (z.time t ht) _) (overhead:=4) (by decide)
  live s hs := by
    rw [Program.peak]
    have := fold_live a hs
    have := z.live s hs
    omega
  mag := by
    rw [Program.magnitude,pow_succ,pow_add,mul_comm _ (size N p),←mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold size; omega) z.mag) (fold_mag a)

end ECDLP.Tate.Schedule.Integer.Register
