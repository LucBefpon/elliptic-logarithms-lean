import Review.formal.LiftOrdinate

/-!
# Accumulated polynomial degrees and coefficient bit bounds

A multiplication can be charged twice to its left argument and once to
its right. Placing the smaller factor on the left keeps all the estimates
linear in the formula leaf count, including after ordinate reduction.
-/
namespace ECDLP.Clear
set_option autoImplicit false
variable {R : Type} [CommRing R]

structure Measure (R : Type) [CommRing R] where
  P : ℕ → R → Prop
  up : ∀ {n m x}, P n x → n ≤ m → P m x
  one : P 0 1
  lit : ∀ k : Fin 5, P 2 (k.val : R)
  neg : ∀ {n x}, P n x → P n (-x)
  add : ∀ {n x y}, P n x → P n y → P (n+1) (x+y)
  mul : ∀ {n m x y}, P n x → P m y → P (2*n+m) (x*y)

namespace Measure
variable (s : Measure R) {n m : ℕ} {x y : R} {I A : Type}

theorem times (a : s.P n x) (b : s.P m y) : s.P (2*n+m) (x*y) := s.mul a b

theorem prod (f : I → R) (l : List I) (h : ∀ i, s.P n (f i)) :
    s.P (2*n*l.length) (l.map f).prod := by
  induction l with
  | nil => simpa using s.one
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,mul_add,mul_one,add_comm]
    exact s.mul (h a) ih

theorem all [Fintype I] (f : I → R) (h : ∀ i, s.P n (f i)) :
    s.P (2*n*Fintype.card I) (∏ i, f i) := by
  classical
  suffices u : ∀ t : Finset I, s.P (2*n*t.card) (∏ i ∈ t, f i) from u _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using s.one
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,mul_add,mul_one,add_comm]
    exact s.mul (h i) ih

theorem terms (p : Form A) (f : List A → R) (h : ∀ u, u.length ≤ p.mass → s.P n (f u)) :
    s.P (4*p.mass+n) (p.terms f) := by
  induction p generalizing n f with
  | var a => exact s.up (h _ (by simp [Form.mass])) (by omega)
  | lit k => exact s.mul (s.lit k) (h _ (by simp))
  | neg p ih => exact s.neg (ih f h)
  | add p q hp hq =>
    have a := hp f (fun u hu => h u (hu.trans (Nat.le_add_right _ _)))
    have b := hq f (fun u hu => h u (hu.trans (Nat.le_add_left _ _)))
    have := p.mass_pos
    have := q.mass_pos
    rw [Form.terms,Form.mass]
    exact s.up (s.add (s.up a (le_max_left _ _)) (s.up b (le_max_right _ _))) (by omega)
  | mul p q hp hq =>
    rw [Form.terms,Form.mass,mul_add,add_assoc]
    apply hp
    intro u hu
    apply hq
    intro v hv
    exact h _ (by rw [List.length_append,Form.mass];omega)

theorem rec_bound {a b y : R} (ha : s.P m a) (hb : s.P m b) (hy : s.P m y) (k : ℕ) :
    s.P ((2*m+1)*k) (recurrence a b y k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [recurrence] using s.one
  | one => rw [recurrence,mul_one];exact s.up hy (by omega)
  | more n u v =>
    rw [recurrence]
    rw [mul_add (2*m+1) n 2]
    rw [mul_add (2*m+1) n 1] at v
    exact s.up (s.add (s.mul ha v) (s.up (s.mul hb u) (by omega))) (by omega)

def rate (b m : ℕ) := 4 + (4*b + 2*(2*(8*(b+1))+1)*m)

variable {E : Key I → R} {b : ℕ} (cost : ∀ i, s.P b (E i))
include cost

theorem a_cost (i : I) : s.P (8*(b+1)) (Key.A E i) :=
  s.up (s.neg (s.add (s.mul (cost _) (cost _)) (s.up (cost _) (by omega)))) (by omega)

theorem b_cost (i : I) : s.P (8*(b+1)) (Key.B E i) := by
  unfold Key.B
  rw [show 3=2+1 by decide,pow_succ,pow_two,mul_comm (E _ * E _) (E _)]
  let x := cost (.X i)
  have p := s.mul x (s.mul x x)
  have q := s.mul (cost .a₂) (s.mul x x)
  have r := s.mul (cost .a₄) x
  exact s.up (s.add (s.add (s.add p q) (s.up r (by omega))) (s.up (cost .a₆) (by omega)))
    (by omega)

theorem mask_cost (i : Key I) : s.P b (Key.mask E i) := by
  cases i <;> first | exact cost _ | exact s.up s.one (Nat.zero_le b)

variable [Fintype I] [DecidableEq I]

theorem mono_cost (u : List (Key I)) (h : u.length ≤ n) :
    s.P ((4*b + 2*(2*(8*(b+1))+1)*Fintype.card I)*n) (Key.mono E u) := by
  let a := s.prod _ u (s.mask_cost cost)
  have c (i : I) :
      s.P ((2*(8*(b+1))+1)*n)
        (recurrence (Key.A E i) (Key.B E i) (E (.Y i)) (u.count (.Y i))) :=
    s.up (s.rec_bound (s.a_cost cost i) (s.b_cost cost i)
      (s.up (cost (.Y i)) (by omega)) _) (Nat.mul_le_mul_left _ (List.count_le_length.trans h))
  apply s.up (s.mul a (s.all _ c))
  calc
    _ ≤ 2*(2*b*n)+2*((2*(8*(b+1))+1)*n)*Fintype.card I := by gcongr
    _ = _ := by ring

theorem reduce (p : Form (Key I)) {n : ℕ} (h : p.mass ≤ n) :
    s.P (rate b (Fintype.card I)*n) (Key.reduced E p) := by
  apply s.up (s.terms p _ (fun u hu => s.mono_cost cost u (hu.trans h)))
  unfold rate
  rw [add_mul 4];omega

end Measure
end ECDLP.Clear
