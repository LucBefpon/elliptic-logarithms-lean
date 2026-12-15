import Review.formal.GaussBoundsCharge

/-!
# Uniform operation width for every visited node

The energy update is evaluated from the integer chosen at this step.
The next call restarts from its independent prefix invariant, so the
constant-depth expression allowance is never iterated over the search.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalCenters (minor blockCenter blockSq)
variable {G : QMat n} {V : QV n} {z : List ℤ}

variable {r : ℕ} {c q E : ℚ} {i : ℤ}


def amount (k : ℕ) (q E c : ℚ) (i : ℤ) : Charge ℚ :=
  let u := minus k i c
  let x := product k (value u) (value u)
  let y := product k q (value x)
  let t := minus k E (value y)
  ⟨value t,u.columns+x.columns+y.columns+t.columns⟩

def amountCap (k : ℕ) := rationalCap k+frameCap k+rationalCap k+rationalCap k+
  (rationalCap k+frameCap k)

theorem amount_spec (h : Sized c r) (g : Sized q r) (v : Sized E r)
    (l : |i| ≤ ((2^r:ℕ):ℤ)) (p : expressionWidth r ≤ k) :
    (amount k q E c i).out = E - q*((i:ℚ)-c)^2 ∧ (amount k q E c i).columns ≤ amountCap k := by
  obtain ⟨w,u,t,_⟩ := expression_le p
  have a := Sized.of_int l
  have b := a.sub h
  have d := b.mul b
  obtain ⟨u₁,t₁⟩ := minus_bound (a.up w) (h.up w)
  obtain ⟨u₂,t₂⟩ := product_bound (b.up u) (b.up u)
  obtain ⟨u₃,t₃⟩ := product_bound (g.up w) (d.up t)
  obtain ⟨u₄,t₄⟩ := minus_bound (v.up w)
    (((g.up ((expand_le r).trans (expand_le _))).mul d).up p)
  simp only [amount,value_eq u₁,value_eq u₂,value_eq u₃,value_eq u₄,pow_two,true_and]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃) t₄

def localWidth (N a e : ℕ) :=
  max (centerDenBits N a e+(centerBits N a e+listBits N a e))
    (max (squareBits N a e+squareBits N a e)
      (max (remainingBits N a e+a) (listBits N a e+2)))

def pathWidth (N a e : ℕ) :=
  max (expressionWidth (localWidth N a e))
    (max (centerWidth N a e (listBits N a e)) (leafWidth N a e (listBits N a e)))

def searchWidth (N a e : ℕ) := max (weightWidth N a e) (pathWidth N a e)

variable {t : List ℚ} {j : ℕ}

structure NativeNode (G : QMat n) (z : List ℤ) (q E : ℚ) (r : ℕ) : Prop where
  center_size : Sized (center G z) r
  square : Sized q r
  budget : Sized E r
  child : ∀ j < (options G z q E).2, |candidate G z q E j| ≤ ((2^r:ℕ):ℤ)

theorem node_width (x : Node G (q::t) E z) (h : Window G N a e) :
    NativeNode G z q E (localWidth N a e) := by
  obtain ⟨c,f,u⟩ := x.local_bounds h
  have v := (x.uniform h).2.1
  unfold localWidth
  refine ⟨(sized c).up (by omega),(sized f).up (by omega),(sized v).up (by omega),?_⟩
  exact fun j p => (u.member j p).trans (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide)
    (by omega)))

def optionCharge (N k : ℕ) (G : QMat n) (z : List ℤ) (q E : ℚ) :
    ℚ × (ℤ × ℕ) × ℕ :=
  let c := centers N k n G 0 z
  let u := interval k c.out q E
  (c.out,u.out,c.columns+u.columns)

theorem options_spec (x : Node G (q::t) E z) (h : Window G N a e)
    (p : pathWidth N a e ≤ k) :
    let v := optionCharge N k G z q E
    v.1 = center G z ∧ v.2.1 = options G z q E ∧ v.2.2 ≤ centerCap N k + intervalCap k := by
  obtain ⟨l,_,g⟩ := x.uniform h
  have w := node_width x h
  obtain ⟨m,b⟩ := center_spec h.range g l ((le_max_left _ _).trans ((le_max_right _ _).trans p))
  obtain ⟨u,c⟩ := interval_spec w.center_size w.square w.budget ((le_max_left _ _).trans p)
  simp only [optionCharge,m,u]
  exact ⟨trivial,rfl,Nat.add_le_add b c⟩

theorem residual_spec (x : Node G (q::t) E z) (h : Window G N a e)
    (p : pathWidth N a e ≤ k) (l : j < (options G z q E).2) :
    let y := amount k q E (center G z) (candidate G z q E j)
    y.out = residual G z q E j ∧ y.columns ≤ amountCap k := by
  have w := node_width x h
  exact amount_spec w.center_size w.square w.budget (w.child j l) ((le_max_left _ _).trans p)

end ECDLP.Gauss.Quotient.Recursion.Binary
