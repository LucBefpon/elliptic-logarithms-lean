import Review.formal.CorrOuter
import Review.formal.CorrPolarCaps

/-!
# Concrete bit budgets for the finite reduction

Recover the total scale depth, dimension and precision directly from
the standalone sharp request. In the finite reduction p is the number
of convolution factors and R is an exponent budget.
-/
namespace Correlation.Reduction
open Finset EllipticLogarithm SharpQuadraticSum
set_option autoImplicit false
variable {d L B : ℕ}

private theorem bound_bits (n : ℕ) : n < 2^n.bits.length := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit u n hu ih =>
    rw [Nat.bits_append_bit _ _ hu,List.length_cons,pow_succ]
    cases u
    · change 2*n < _
      omega
    · change 2*n+1 < _
      omega

private theorem nat_depth (n : ℕ) : Nat.clog 2 n ≤ (nat n).length := by
  have h : Nat.clog 2 n ≤ n.bits.length := (Nat.clog_le_iff_le_pow (by decide)).mpr
    (bound_bits n).le
  refine h.trans ?_
  rw [nat, List.length_cons, List.length_append]
  have k (l : List Bool) : l.length ≤ (l.flatMap (fun b => [true,b])).length := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_cons, List.length_append]
      change _ ≤ 2 + _
      omega
  exact (k _).trans (by omega)

private theorem vlen (v : Vec d) :
    d + (∑ i, Nat.clog 2 (v i).toNat) ≤ (vec integer v).length := by
  let f := fun z : ℤ => Nat.clog 2 z.toNat
  have aux (xs : List ℤ) : xs.length + (xs.map f).sum ≤
      (xs.foldr (fun a s => pair (integer a) s) (nat 0)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h : f x ≤ (nat x.toNat).length := nat_depth _
      simp only [List.foldr_cons, List.length_cons, List.map_cons, List.sum_cons, integer, pair,
        List.length_append] at ih ⊢
      omega
  have h := aux (List.ofFn v)
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at h
  exact h

def charge (t : ℕ) (A : Form d) (v : Fin d → ℚ) (c : ℚ) (a B : Vec d) :=
  (request t A v c a B).length + t + 2

theorem depth_budget (t : ℕ) (A : Form d) (v : Fin d → ℚ) (c : ℚ) (a B : Vec d) :
    d + (∑ i, Nat.clog 2 (B i).toNat) + t + 2 ≤ charge t A v c a B := by
  have h := vlen B
  simp only [charge, request, pair, List.length_cons, List.length_append]
  omega

def height (L : ℕ) := L + 32
def budget (L : ℕ) := height L ^ 2
def order (L : ℕ) := 20 * budget L

theorem growth {H : ℕ} (hH : 32 ≤ H) : 41 * H^3 ≤ 2^H := by
  induction H, hH using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    have h : (i+1)^3 ≤ 2*i^3 := by
      have h2 : 32*i ≤ i^2 := by nlinarith
      have h3 : 32*i^2 ≤ i^3 := by nlinarith
      nlinarith
    nlinarith

theorem caps (L : ℕ) :
    0 < order L ∧ 16*order L ≤ 2^height L ∧ 32*order L + 1 ≤ 2^height L ∧
    1 + 2*order L*L ≤ 2^height L := by
  have h : 41 * (L+32)^3 ≤ 2^(L+32) := growth (by omega)
  simp only [order, budget, height]
  have h2 : 0 ≤ L^2 := by omega
  have h3 : 0 ≤ L^3 := by omega
  refine ⟨by positivity, ?_, ?_, ?_⟩ <;> nlinarith

theorem sizes (hd : d ≤ L) :
    L+1 ≤ budget L ∧ 4*d ≤ budget L ∧ height L*d + L ≤ budget L ∧
    d + height L * (2*d) ≤ 3 * budget L := by
  simp only [budget, height]
  have : L*d ≤ L^2 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem period_budget {B : Fin d → ℕ} (hd : d ≤ L) (he : (∑ i, Nat.clog 2 (B i)) ≤ L) :
    (∏ i, 16 * order L * 2^Nat.clog 2 (B i)) ≤ 2^budget L := by
  exact Polar.window_period_cap (fun i => 2^Nat.clog 2 (B i)) (fun i => Nat.clog 2 (B i))
    (fun _ => le_rfl) he (caps L).2.1 (by simpa using (sizes hd).2.2.1)

theorem query_budget (hd : d ≤ L) :
    2^d * (32*order L+1)^(2*d) ≤ 2^(3*budget L) := by
  have h := Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_left (caps L).2.2.1 (2*d))
  rw [← pow_mul, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (sizes hd).2.2.2)

theorem outer_budget (hd : d ≤ L) : (1+2*order L*L)^d ≤ 2^(budget L) := by
  have h := Nat.pow_le_pow_left (caps L).2.2.2 d
  rw [← pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ _).trans (sizes hd).2.2.1))

end Correlation.Reduction
