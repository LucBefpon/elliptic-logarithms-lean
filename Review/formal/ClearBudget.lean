import Review.formal.ClearForm

/-!
# Two costs for the same arithmetic recursion

A fraction carries explicit integral numerator and denominator formulas.
The second interpretation uses a fixed common denominator, raised to a
power depending only on a depth budget. Padding is crucial for summation.
-/
namespace ECDLP.Clear
set_option autoImplicit false
variable {A R : Type} [CommRing R]

structure Budget (R : Type) [CommRing R] where
  C : ℕ → R → Type
  cast : ∀ {n x y}, x = y → C n x → C n y
  up : ∀ {n m x}, C n x → n ≤ m → C m x
  lit : ∀ {n} (u : Fin 5), C n (u.val : R)
  neg : ∀ {n x}, C n x → C n (-x)
  add : ∀ {n x y}, C n x → C n y → C (n+1) (x+y)
  mul : ∀ {n x y}, C n x → C n y → C (n+1) (x*y)

namespace Budget
variable (B : Budget R) {n i j : ℕ} {x y : R}

def zero : B.C n 0 := B.cast (by simp) (B.lit 0)
def one : B.C n 1 := B.cast (by simp) (B.lit 1)
def two : B.C n 2 := B.cast (by simp) (B.lit 2)
def four : B.C n 4 := B.cast (by simp) (B.lit 4)

def sub (a : B.C n x) (b : B.C n y) : B.C (n+1) (x-y) :=
  B.cast (sub_eq_add_neg ..).symm (B.add a (B.neg b))

def sq (a : B.C n x) : B.C (n+1) (x^2) :=
  B.cast (pow_two _).symm (B.mul a a)

def cube (a : B.C n x) : B.C (n+2) (x^3) :=
  B.cast (pow_succ _ 2).symm (B.mul (B.sq a) (B.up a (Nat.le_succ _)))

def fourth (a : B.C n x) : B.C (n+2) (x^4) :=
  B.cast (pow_mul _ 2 2).symm (B.sq (B.sq a))

end Budget

structure Frac (X : A → R) (n : ℕ) (x : R) where
  num : Form A
  den : Form A
  small : num.mass ≤ 2^(2*n) ∧ den.mass ≤ 2^(2*n)
  unit : IsUnit (den.eval X)
  valid : num.eval X = den.eval X * x

namespace Frac
variable {X : A → R} {x y : R} {n m : ℕ}

def ofForm (p : Form A) (h : p.mass ≤ 2^(2*n)) : Frac X n (p.eval X) where
  num := p
  den := .lit 1
  small := ⟨h,Nat.two_pow_pos _⟩
  unit := by simp [Form.eval]
  valid := by simp [Form.eval]

def atom (a : A) : Frac X n (X a) := ofForm (.var a) (Nat.two_pow_pos _)

def up (a : Frac X n x) (h : n ≤ m) : Frac X m x :=
  { a with
    small := by
      have g : 2^(2*n) ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨a.small.1.trans g,a.small.2.trans g⟩ }

def neg (a : Frac X n x) : Frac X n (-x) where
  num := .neg a.num
  den := a.den
  small := a.small
  unit := a.unit
  valid := by simp [Form.eval,a.valid]

private theorem capacity (n : ℕ) : 2^(2*(n+1)) = 4*2^(2*n) := by
  rw [mul_add,pow_add,mul_comm]
  norm_num

def add (a : Frac X n x) (b : Frac X n y) : Frac X (n+1) (x+y) where
  num := .add (.mul a.num b.den) (.mul b.num a.den)
  den := .mul a.den b.den
  small := by
    have := a.small
    have := b.small
    simp only [Form.mass,capacity]
    omega
  unit := a.unit.mul b.unit
  valid := by simp only [Form.eval,a.valid,b.valid]; ring

def mul (a : Frac X n x) (b : Frac X n y) : Frac X (n+1) (x*y) where
  num := .mul a.num b.num
  den := .mul a.den b.den
  small := by
    have := a.small
    have := b.small
    simp only [Form.mass,capacity]
    omega
  unit := a.unit.mul b.unit
  valid := by simp only [Form.eval,a.valid,b.valid]; ring

theorem unit_num (a : Frac X n x) (u : IsUnit x) : IsUnit (a.num.eval X) := by
  rw [a.valid]; exact a.unit.mul u

def flip (a : Frac X n x) (e : x*y=1) : Frac X n y where
  num := a.den
  den := a.num
  small := a.small.symm
  unit := a.unit_num (IsUnit.of_mul_eq_one _ e)
  valid := by rw [a.valid,mul_assoc,e,mul_one]

def budget (X : A → R) : Budget R where
  C := Frac X
  cast h a := {a with valid := by rw [←h,a.valid]}
  up := Frac.up
  lit n := Frac.ofForm (.lit n) (Nat.two_pow_pos _)
  neg := Frac.neg
  add := Frac.add
  mul := Frac.mul

end Frac

structure Scale (X : A → R) where
  w : R
  limit : ℕ
  bound : Height X limit w
  unit : IsUnit w

namespace Scale
variable {X : A → R} (s : Scale X) {x y : R} {n m : ℕ}

def Stored (n : ℕ) (x : R) := Height X (s.limit+1+2*n) (s.w^(2^n)*x)

theorem power (n : ℕ) : Height X (s.limit+1+2*n) (s.w^(2^n)) := by
  induction n with
  | zero => simpa using (s.bound.up (Nat.le_succ _))
  | succ n ih =>
    rw [pow_succ,pow_mul,pow_two]
    exact (ih.mul ih).up (by omega)

theorem raise (a : s.Stored n x) : s.Stored (n+1) x := by
  unfold Stored at *
  rw [pow_succ,pow_mul,pow_two,mul_assoc]
  exact ((s.power n).mul a).up (by omega)

theorem up (a : s.Stored n x) (h : n ≤ m) : s.Stored m x := by
  induction h with
  | refl => exact a
  | step _ ih => exact s.raise ih

theorem lit (c : Fin 5) : s.Stored n (c.val : R) := by
  apply s.up (n := 0) _ (Nat.zero_le _)
  simpa [Stored] using s.bound.mul (Height.const c)

theorem neg (a : s.Stored n x) : s.Stored n (-x) := by
  unfold Stored at *
  rw [mul_neg]
  exact a.neg

theorem add (a : s.Stored n x) (b : s.Stored n y) : s.Stored (n+1) (x+y) := by
  unfold Stored at *
  rw [pow_succ, pow_mul, pow_two, mul_assoc,mul_add _ x y]
  have h := ((s.power n).up (Nat.le_succ _)).mul (a.add b)
  exact h.up (by omega)

theorem mul (a : s.Stored n x) (b : s.Stored n y) : s.Stored (n+1) (x*y) := by
  unfold Stored at *
  rw [pow_succ, pow_mul, pow_two, mul_mul_mul_comm]
  exact (a.mul b).up (by omega)

def budget : Budget R where
  C i r := PLift (s.Stored i r)
  cast h a := ⟨by rw [←h];exact a.down⟩
  up a h := ⟨s.up a.down h⟩
  lit c := ⟨s.lit c⟩
  neg a := ⟨s.neg a.down⟩
  add a b := ⟨s.add a.down b.down⟩
  mul a b := ⟨s.mul a.down b.down⟩

end Scale
end ECDLP.Clear
