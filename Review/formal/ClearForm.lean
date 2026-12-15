import Mathlib.Tactic

/-!
# Integral expressions with a leaf count

These expressions serve only as certificates for one polynomial identity
at all specializations simultaneously. No coefficient table is needed.
-/
namespace ECDLP.Clear
set_option autoImplicit false

inductive Form (A : Type)
  | var (a : A)
  | lit (n : Fin 5)
  | neg (x : Form A)
  | add (x y : Form A)
  | mul (x y : Form A)

namespace Form
variable {A R : Type}

def mass : Form A → ℕ
  | .var _ | .lit _ => 1
  | .neg x => mass x
  | .add x y | .mul x y => mass x + mass y

theorem mass_pos (x : Form A) : 0 < x.mass := by
  induction x <;> simp only [mass] <;> omega

def eval [CommRing R] (X : A → R) : Form A → R
  | .var a => X a
  | .lit n => n.val
  | .neg x => -eval X x
  | .add x y => eval X x + eval X y
  | .mul x y => eval X x * eval X y

theorem map {S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (X : A → R) (p : Form A) : f (p.eval X) = p.eval (f ∘ X) := by
  induction p <;> simp_all [eval]

def pow (x : Form A) : ℕ → Form A
  | 0 => .lit 1
  | n+1 => .mul (pow x n) x

theorem eval_pow [CommRing R] (X : A → R) (p : Form A) (n : ℕ) :
    (p.pow n).eval X = p.eval X ^ n := by
  induction n <;> simp [pow,eval, *, pow_succ]

theorem mass_pow (x : Form A) (n : ℕ) :
    (x.pow n).mass = 1 + n*x.mass := by
  induction n <;> simp [pow,mass, *, add_mul,add_assoc]

end Form

variable {A R : Type} [CommRing R] {X : A → R}

def Mass (X : A → R) (m : ℕ) (x : R) :=
  ∃ p : Form A, p.mass ≤ m ∧ p.eval X = x

def Height (X : A → R) (n : ℕ) := Mass X (2^n)

namespace Mass
variable {i j : ℕ} {x y : R}

theorem up (h : Mass X i x) (b : i ≤ j) : Mass X j x := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp.trans b,e⟩

theorem atom (a : A) : Mass X 1 (X a) := ⟨.var a,le_rfl,rfl⟩

theorem const (n : Fin 5) : Mass X 1 (n.val : R) := ⟨.lit n,le_rfl,rfl⟩

theorem one : Mass X 1 (1 : R) := by simpa using (const (X := X) 1)

theorem neg (h : Mass X i x) : Mass X i (-x) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨.neg p,hp,congrArg Neg.neg e⟩

theorem add (h : Mass X i x) (k : Mass X j y) : Mass X (i+j) (x+y) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  exact ⟨.add p q,Nat.add_le_add hp hq,congrArg₂ (·+·) e f⟩

theorem mul (h : Mass X i x) (k : Mass X j y) : Mass X (i+j) (x*y) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  exact ⟨.mul p q,Nat.add_le_add hp hq,congrArg₂ (·*·) e f⟩

theorem pow (h : Mass X i x) (n : ℕ) : Mass X (1+n*i) (x^n) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p.pow n,by rw [Form.mass_pow]; gcongr, Form.eval_pow _ _ _⟩

theorem prod {I : Type} {s : Finset I} {u : I → R}
    (h : ∀ a ∈ s, Mass X i (u a)) : Mass X (1+s.card*i) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have g := (h a (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    exact g.up (by rw [Nat.succ_mul]; omega)

end Mass

namespace Height
variable {i j : ℕ} {x y : R}

theorem up (h : Height X i x) (b : i ≤ j) : Height X j x :=
  Mass.up h (Nat.pow_le_pow_right (by decide) b)

theorem atom (a : A) : Height X i (X a) :=
  Mass.up (Mass.atom _) (Nat.two_pow_pos _)

theorem const (n : Fin 5) : Height X i (n.val : R) :=
  Mass.up (Mass.const _) (Nat.two_pow_pos _)

theorem one : Height X i (1 : R) := Mass.up Mass.one (Nat.two_pow_pos _)

theorem neg (h : Height X i x) : Height X i (-x) := Mass.neg h

theorem add (h : Height X i x) (k : Height X i y) : Height X (i+1) (x+y) :=
  Mass.up (Mass.add h k) (by rw [pow_succ]; omega)

theorem mul (h : Height X i x) (k : Height X i y) : Height X (i+1) (x*y) :=
  Mass.up (Mass.mul h k) (by rw [pow_succ]; omega)

theorem sub (h : Height X i x) (k : Height X i y) : Height X (i+1) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem pow (h : Height X i x) {n : ℕ} (hn : n ≤ 2^j) :
    Height X (i+j+1) (x^n) := by
  apply (Mass.pow h n).up
  rw [pow_succ,pow_add, mul_comm (2^i)]
  have := Nat.mul_le_mul_right (2^i) hn
  have pos : 0 < 2^j * 2^i := by positivity
  omega

theorem prod {I : Type} {s : Finset I} {u : I → R}
    (hs : s.card ≤ 2^j) (h : ∀ a ∈ s, Height X i (u a)) :
    Height X (i+j+1) (∏ a ∈ s, u a) := by
  apply (Mass.prod h).up
  rw [pow_succ,pow_add, mul_comm (2^i)]
  have := Nat.mul_le_mul_right (2^i) hs
  have pos : 0 < 2^j * 2^i := by positivity
  omega

end Height
end ECDLP.Clear
