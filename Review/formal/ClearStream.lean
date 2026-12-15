import Review.formal.ClearMorphism

/-!
# Evaluating clearing factors at scalar labels

Each node stores the two rational coordinates as two pairs of scalars.
An inverse exchanges the numerator and denominator. Even if a denominator
vanishes at a label this computes the correct numerator polynomial.
-/
namespace ECDLP.Clear.Stream
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice

def budget (S : Type) [CommRing S] : Budget PUnit where
  C _ _ := S × S
  up a _ := a
  cast _ a := a
  lit k := (k.val,((1:ℕ):S))
  neg a := (-a.1,a.2)
  add a b := (a.1*b.2+b.1*a.2,a.2*b.2)
  mul a b := (a.1*b.1,a.2*b.2)

variable {I S : Type} [DecidableEq I] [CommRing S] (E : Key I → S)

def interp : (Frac.budget (trivialModel I).env).Hom (budget S) where
  map a := (a.num.eval E,a.den.eval E)
  cast _ _ := rfl
  up _ _ := rfl
  lit _ := rfl
  neg _ := rfl
  add _ _ := rfl
  mul _ _ := rfl

def seed (i : Key I) : (budget S).C 0 ((trivialModel I).env i) := (E i,((1:ℕ):S))

def ready : (budget S).ReadyAt 8 (Curve.cubic (trivialModel I).W)
    (trivialModel I).k (trivialModel I).inv where
  coefs := (trivialModel I).coefs (B := budget S) (seed E)
  single := (trivialModel I).single (B := budget S) (seed E)
  pair i j ne :=
    (trivialModel I).pair (B := budget S) (seed E) _ _ ne
      (Prod.swap ((trivialModel I).gap_rep (B := budget S) (seed E) i j))
  ie _ a := Prod.swap a
  idet _ _ a := Prod.swap a

theorem compatible : (interp E).ReadyMap (trivialModel I).fractions (ready E) where
  coefs := rfl
  single _ := rfl
  pair _ _ _ := rfl
  ie _ _ := rfl
  idet _ _ _ := rfl

def node {v : I → ℤ} {n : ℕ} (t : Ready v n) : S :=
  let m := trivialModel I
  ((ready E).recipe m.family m.valid m.admiss t.val n t.property).e.1

theorem node_eq {v : I → ℤ} {n : ℕ} (t : Ready v n) :
    node E t = ((trivialModel I).frac n t).num.eval E := by
  let m := trivialModel I
  exact (congrArg (fun p : (budget S).Pair (8+9*n) (m.k v) => p.e.1)
    ((interp E).recipe (compatible E) m.family m.valid m.admiss t.val n t.property)).symm

variable [Fintype I] (pick : Picker I)

def one : Places I → S
  | .inl z =>
    if decode z = 0 then 1
    else node E (signedRecipe pick _ _ (signed_decode z) (Finset.card_le_univ _))
  | .inr (i,j) => if i=j then 1 else (E (.X i)-E (.X j))^2

theorem one_eq (j : Places I) : one E pick j = (factor pick j).eval E := by
  rcases j with z|⟨i,j⟩
  · rw [one,factor,Model.value_frac]
    by_cases e : decode z = 0
    · erw [ite_eq_left e,dite_eq_left e]
      change 1 = Form.eval E (.lit 1)
      simp [Form.eval]
    · erw [ite_eq_right e,dite_eq_right e]
      exact node_eq E _
  · rw [one,factor,Model.value_frac]
    by_cases e : i = j
    · erw [ite_eq_left e,dite_eq_left e]
      change 1 = Form.eval E (.lit 1)
      simp [Form.eval]
    · erw [ite_eq_right e,dite_eq_right e]
      change _ = (E (.X i)*Form.eval E (.lit 1) + -E (.X j)*Form.eval E (.lit 1)) *
        (E (.X i)*Form.eval E (.lit 1) + -E (.X j)*Form.eval E (.lit 1))
      simp only [Form.eval,Fin.val_one,Nat.cast_one,mul_one,sub_eq_add_neg,pow_two]

def run := ∏ j, one E pick j

theorem run_eq : run E pick = common pick E := by simp only [run,one_eq,common]

end ECDLP.Clear.Stream
