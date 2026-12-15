import Review.formal.TateExpansion

/-!
# A finite reciprocal identity
The formal partial fraction decomposition is obtained by removing the
outermost factors one at a time. The extra sum at each step vanishes by
the preceding finite theta identity at u = 1.
-/
namespace ECDLP.Tate.Trunc
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R] (t : Trunc R)

/-- The regularized partial fraction (1−u)/(1−u q^k). The negative branch
is already rewritten with nonnegative powers of q, and the middle one
is 1 by definition. -/
def fraction (u : Char R) (k : Int) : R :=
  if k < 0 then t.q^(-k).toNat * (1-u (-1)) * t.geom u.rev (-k).toNat
  else if k = 0 then 1 else (1-u 1) * t.geom u k.toNat

theorem fraction_zero (u : Char R) : t.fraction u 0 = 1 := by simp [fraction]

theorem frac_pos (u : Char R) (r : Nat) (hr : 0 < r) :
    t.fraction u r = (1-u 1) * t.geom u r := by
  rw [fraction,ite_eq_right (by omega),ite_eq_right (by omega),Int.toNat_natCast]

theorem frac_neg (u : Char R) (r : Nat) (hr : 0 < r) :
    t.fraction u (-(r:Int)) = t.q^r * (1-u (-1)) * t.geom u.rev r := by
  rw [fraction,ite_eq_left (by omega),Int.neg_neg,Int.toNat_natCast]

theorem clear_pos (u : Char R) (k : Int) (hk : 0 ≤ k) :
    (1-t.q^k.toNat*u 1) * t.fraction u k = 1-u 1 := by
  by_cases z : k=0
  · rw [z,t.fraction_zero,Int.toNat_zero,Semiring.pow_zero]; grobner
  have h := t.geom_inv u k.toNat (by omega)
  rw [fraction,ite_eq_right (by omega),ite_eq_right z]
  grobner

theorem clear_neg (u : Char R) (k : Int) (hk : k < 0) :
    (1-t.q^(-k).toNat*u (-1)) * t.fraction u k = t.q^(-k).toNat * (1-u (-1)) := by
  have h := t.geom_inv u.rev (-k).toNat (by omega)
  change (1-t.q^(-k).toNat*u (-1))*t.geom u.rev (-k).toNat = 1 at h
  rw [fraction,ite_eq_left hk]
  grobner

theorem frac_right (u : Char R) (n : Nat) (k : Int) (hk : k ≤ n) :
    (1-t.q^n*u 1)*t.fraction u k =
      (1-t.q^((n:Int)-k).toNat)*t.fraction u k +
        t.q^((n:Int)-k).toNat*(1-u 1) := by
  by_cases neg : k < 0
  · have h := t.clear_neg u k neg
    have a := u.inv 1
    rw [show ((n:Int)-k).toNat = n+(-k).toNat by omega, Semiring.pow_add]
    grobner
  have h := t.clear_pos u k (by omega)
  have a : t.q^n = t.q^((n:Int)-k).toNat * t.q^k.toNat := by
    rw [←Semiring.pow_add,show ((n:Int)-k).toNat+k.toNat=n by omega]
  rw [a]
  grobner

theorem frac_left (u : Char R) (m : Nat) (k : Int) (hk : -(m:Int) ≤ k) :
    (1-t.q^m*u (-1))*t.fraction u k =
      (1-t.q^((m:Int)+k).toNat)*t.fraction u k +
        t.q^m*(1-u (-1)) := by
  by_cases neg : k < 0
  · have h := t.clear_neg u k neg
    have a : t.q^m = t.q^((m:Int)+k).toNat * t.q^(-k).toNat := by
      rw [←Semiring.pow_add,show ((m:Int)+k).toNat+(-k).toNat=m by omega]
    rw [a]
    grobner
  have h := t.clear_pos u k (by omega)
  have a := u.inv 1
  rw [show ((m:Int)+k).toNat = m+k.toNat by omega, Semiring.pow_add]
  grobner

/-- The reflected normalized q-binomial coefficient. -/
def dual (m n : Nat) (k : Int) := t.weight n m (-k)

theorem dual_explicit (m n : Nat) (k : Int) :
    t.dual m n k =
      eps k * t.q ^ tri (-k) * t.invAt ((m:Int)+k) * t.invAt ((n:Int)-k) := by
  rw [dual,weight,eps_neg,show (m:Int)- -k=(m:Int)+k by omega,
    show (n:Int)+ -k=(n:Int)-k by omega]
  grobner

theorem dual_right (m n : Nat) (k : Int) (hk : k ≤ (n+1:Nat)) :
    t.dual m (n+1) k * (1-t.q^(((n+1:Nat):Int)-k).toNat) = t.dual m n k := by
  have a := t.invAt_step (i:=((n+1:Nat):Int)-k) (by omega)
  rw [show ((n+1:Nat):Int)-k-1=(n:Int)-k by omega] at a
  rw [t.dual_explicit,t.dual_explicit]
  grobner

theorem dual_left (m n : Nat) (k : Int) (hk : -((m+1:Nat):Int) ≤ k) :
    t.dual (m+1) n k * (1-t.q^(((m+1:Nat):Int)+k).toNat) = t.dual m n k := by
  have a := t.invAt_step (i:=((m+1:Nat):Int)+k) (by omega)
  rw [show ((m+1:Nat):Int)+k-1=(m:Int)+k by omega] at a
  rw [t.dual_explicit,t.dual_explicit]
  grobner

theorem dual_weight (m n : Nat) (k : Int) (hk : k ≤ n) :
    t.dual m n k * t.q^((n:Int)-k).toNat = t.q^n*t.weight m n k := by
  have a : t.q^tri (-k)*t.q^((n:Int)-k).toNat = t.q^n*t.q^tri k := by
    have b := tri_step k
    rw [tri_neg,←Semiring.pow_add,←Semiring.pow_add,
      show tri (k+1)+((n:Int)-k).toNat = n + tri k by omega]
  rw [t.dual_explicit,weight]
  grobner

theorem partial_right_term (u : Char R) (m n : Nat) (k : Int) :
    (1-t.q^(n+1)*u 1) * (t.dual m (n+1) k*t.fraction u k) =
      t.dual m n k*t.fraction u k +
        (t.q^(n+1)*(1-u 1))*t.weight m (n+1) k := by
  by_cases hk : k ≤ (n+1:Nat)
  · have a := t.frac_right u (n+1) k hk
    have b := t.dual_right m n k hk
    have c := t.dual_weight m (n+1) k hk
    grobner
  rw [dual,dual,t.left_zero (m:=n+1) (i:=-k) (by omega),
    t.left_zero (m:=n) (i:=-k) (by omega),t.right_zero (n:=n+1) (i:=k) (by omega)]
  grobner

theorem partial_left_term (u : Char R) (m n : Nat) (k : Int) :
    (1-t.q^(m+1)*u (-1)) * (t.dual (m+1) n k*t.fraction u k) =
      t.dual m n k*t.fraction u k +
        (t.q^(m+1)*(1-u (-1)))*t.dual (m+1) n k := by
  by_cases hk : -((m+1:Nat):Int) ≤ k
  · have a := t.frac_left u (m+1) k hk
    have b := t.dual_left m n k hk
    grobner
  unfold dual
  rw [t.right_zero (n:=m+1) (i:=-k) (by omega),t.right_zero (n:=m) (i:=-k) (by omega)]
  grobner

theorem weight_sum (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    sym (t.H+1) (t.weight m (n+1)) = 0 := by
  have a := t.transform_char trivialChar m n hm hn
  simp only [transform,trivialChar,Semiring.mul_one] at a
  rw [a]
  grobner

theorem dual_sum (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    sym (t.H+1) (t.dual (m+1) n) = 0 := by
  change sym (t.H+1) (fun k => t.weight n (m+1) (-k)) = 0
  rw [sym_neg,t.weight_sum n m hn hm]

def partialSum (u : Char R) (m n : Nat) : R :=
  sym (t.H+1) fun k => t.dual m n k*t.fraction u k

theorem partial_right (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    (1-t.q^(n+1)*u 1)*t.partialSum u m (n+1) = t.partialSum u m n := by
  unfold partialSum
  rw [←sym_mul,sym_ext _ (t.partial_right_term u m n),sym_add,sym_mul,
    t.weight_sum m n hm hn,Semiring.mul_zero, Semiring.add_zero]

theorem partial_left (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    (1-t.q^(m+1)*u (-1))*t.partialSum u (m+1) n = t.partialSum u m n := by
  unfold partialSum
  rw [←sym_mul,sym_ext _ (t.partial_left_term u m n),sym_add,sym_mul,
    t.dual_sum m n hm hn,Semiring.mul_zero,Semiring.add_zero]

theorem partial_origin (u : Char R) : t.partialSum u 0 0 = 1 := by
  rw [partialSum,←sym_neg]
  simp only [dual,Int.neg_neg]
  exact (t.transform_origin (fun i => t.fraction u (-i))).trans (t.fraction_zero u)

theorem partial_product (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    t.prod (u (-1)) m * t.prod (u 1) n * t.partialSum u m n = 1 := by
  induction n with
  | zero =>
    rw [prod,Semiring.mul_one]
    induction m with
    | zero => rw [prod,t.partial_origin,Semiring.mul_one]
    | succ m ih =>
      rw [prod,Semiring.mul_assoc,t.partial_left u m 0 (by omega) (by omega),ih (by omega)]
  | succ n ih =>
    rw [prod,←Semiring.mul_assoc,Semiring.mul_assoc,
      t.partial_right u m n hm (by omega),ih (by omega)]

end ECDLP.Tate.Trunc
