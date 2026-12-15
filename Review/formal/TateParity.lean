import Review.formal.TateFinite

/-!
# Reindexing two signed Laurent sums
The transformation (a,b) ↦ (a+b−1,a−b) has determinant −2.
The two possible parity classes give two separate Cartesian products.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

theorem sym_sym (m n : Nat) (f : Int → Int → R) :
    sym m (fun i => sym n (f i)) =
      sym n (fun j => sym m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sym]
  | succ m ih => simp only [sym,ih,sym_add]

def Inside (n : Nat) (i : Int) : Prop := -(n:Int) ≤ i ∧ i ≤ n

instance (n : Nat) (i : Int) : Decidable (Inside n i) :=
  inferInstanceAs (Decidable (-(n:Int) ≤ i ∧ i ≤ n))

theorem sym_single (n : Nat) (k : Int) (f : Int → R) :
    sym n (fun i => if k=i then f i else 0) = if Inside n k then f k else 0 := by
  induction n with
  | zero =>
    rw [sym]
    by_cases h : k=0
    · subst k
      simp [Inside]
    rw [ite_eq_right h,ite_eq_right (by unfold Inside; omega)]
  | succ n ih =>
    rw [sym,ih]
    by_cases h : k= -((n:Int)+1)
    · subst k
      rw [ite_eq_right (by unfold Inside; omega),ite_eq_left rfl,ite_eq_right (by omega),
        ite_eq_left (by unfold Inside; omega)]
      grobner
    by_cases g : k=(n:Int)+1
    · subst k
      rw [ite_eq_right (by unfold Inside; omega),ite_eq_right h,ite_eq_left rfl,
        ite_eq_left (by unfold Inside; omega)]
      grobner
    rw [ite_eq_right h,ite_eq_right g,Semiring.add_zero,Semiring.add_zero]
    simp only [show Inside n k ↔ Inside (n+1) k by unfold Inside; omega]

def box (n : Nat) (f : Int → Int → R) : R := sym n (fun i => sym n (f i))

def Supported (n : Nat) (f : Int → Int → R) : Prop :=
  ∀ i j, f i j ≠ 0 → Inside n i ∧ Inside n j

theorem box_congr (n : Nat) {f g : Int → Int → R} (eq : ∀ i j, f i j = g i j) :
    box n f = box n g := by rw [funext (fun i => funext (eq i))]

theorem box_zero (n : Nat) : box n (fun _ _ => (0:R)) = 0 := by simp only [box,sym_zero]

theorem box_add (n : Nat) (f g : Int → Int → R) :
    box n (fun i j => f i j + g i j) = box n f + box n g := by
  simp only [box,sym_add]

theorem box_swap (n : Nat) (f : Int → Int → Int → Int → R) :
    box n (fun i j => box n (f i j)) =
      box n (fun a b => box n (fun i j => f i j a b)) := by
  have one (i : Int) :
      sym n (fun j => box n (f i j)) =
        box n (fun a b => sym n (fun j => f i j a b)) := by
    unfold box
    rw [sym_sym n n (fun j a => sym n (f i j a))]
    apply sym_ext
    intro a
    exact sym_sym n n (fun j b => f i j a b)
  unfold box at *
  simp only [one]
  rw [sym_sym n n (fun i a => sym n (fun b => sym n (fun j => f i j a b)))]
  apply sym_ext
  intro a
  exact sym_sym n n (fun i b => sym n (fun j => f i j a b))

theorem box_single (n : Nat) (p q : Int) (f : Int → Int → R) (h : Supported n f) :
    box n (fun i j => if p=i ∧ q=j then f i j else 0) = f p q := by
  have row (i : Int) :
      sym n (fun j => if p=i ∧ q=j then f i j else 0) =
      if p=i then (if Inside n q then f i q else 0) else 0 := by
    by_cases a : p=i
    · simp only [a,true_and]
      exact sym_single n q (f i)
    simp [a,sym_zero]
  unfold box
  simp only [row]
  rw [sym_single n p (fun i => if Inside n q then f i q else 0)]
  by_cases a : f p q = 0
  · simp [a]
  rw [ite_eq_left (h p q a).1,ite_eq_left (h p q a).2]

/-- A parity branch maps (i,j) to (i+j+1,i−j+e). -/
def branch (e : Int) (f : Int → Int → R) (i j : Int) : R :=
  f (i+j+1) (i-j+e)

theorem branch_sum (n : Nat) (e : Int) (f : Int → Int → R)
    (hf : Supported n f) (he : Supported n (branch e f)) :
    box n (branch e f) =
      box n (fun a b => if (a+b-1-e)%2=0 then f a b else 0) := by
  let w (i j a b : Int) := if i+j+1=a ∧ i-j+e=b then f a b else 0
  have p (i j : Int) : branch e f i j = box n (w i j) :=
    (box_single n (i+j+1) (i-j+e) f hf).symm
  rw [box_congr n p, box_swap n w]
  apply box_congr
  intro a b
  by_cases h : (a+b-1-e)%2=0
  · let I := (a+b-1-e)/2
    let J := (a-b-1+e)/2
    have eq (i j : Int) : w i j a b = if I=i ∧ J=j then branch e f i j else 0 := by
      unfold w branch I J
      split <;> split <;> first | omega | rfl | skip
      obtain ⟨h₁,h₂⟩ := ‹i+j+1=a ∧ i-j+e=b›
      rw [h₁,h₂]
    rw [ite_eq_left h, box_congr n eq, box_single n I J _ he,branch]
    rw [show I+J+1=a by unfold I J; omega, show I-J+e=b by unfold I J; omega]
  rw [ite_eq_right h,←box_zero (R:=R) n]
  apply box_congr
  intro i j
  unfold w
  rw [ite_eq_right (by omega)]

theorem parity_sum (n : Nat) (f : Int → Int → R)
    (hf : Supported n f) (h₁ : Supported n (branch 1 f)) (h₀ : Supported n (branch 0 f)) :
    box n f = box n (branch 1 f) + box n (branch 0 f) := by
  rw [branch_sum n 1 f hf h₁, branch_sum n 0 f hf h₀,←box_add]
  apply box_congr
  intro i j
  split <;> split <;> first | omega | grobner

end ECDLP.Tate
