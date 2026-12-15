import Review.formal.ClearArithmetic
import Review.formal.RecipeBuild

/-!
# Accumulated depth on a recipe and on an odd multiplication ladder
The charge for an inversion is zero for the first coordinate of a
signed subset. We allow two extra levels for a determinant inverse.
-/
namespace ECDLP.Clear.Budget
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice
variable {I R : Type} [CommRing R] {B : Budget R} {n : ℕ} {D : Cubic R}
  {p : Coordinate R}

def Coefs.ladder (u : B.Coefs n D) (base : B.Pair n p) (b j : ℕ)
    (hj : j ≤ 2^b) : B.Pair (n+9*b) (D.ladder p j) := by
  if h : j = 0 then
    rw [h,Cubic.ladder_zero]
    exact ⟨B.zero,B.one⟩
  else if e : j = 1 then
    rw [e,Cubic.ladder_one]
    exact ⟨B.one,B.up base.h (by omega)⟩
  else
    match b with
    | 0 => exact False.elim (by simp at hj; omega)
    | b+1 =>
      rw [pow_succ] at hj
      have w : n ≤ n+9*b := by omega
      let r := u.ladder base b (j/2) (by omega)
      rw [Cubic.ladder,ite_eq_right h,ite_eq_right e]
      split
      · exact ((u.up w).climbEven r (B.up base.e w)).up (by omega)
      · let s := u.ladder base b (j/2+1) (by omega)
        exact ((u.up w).climbOdd (base.up w) s r).up (by omega)
termination_by b

def Coefs.odd (u : B.Coefs n D) (base : B.Pair n p) (b j : ℕ)
    (hj : j+1 ≤ 2^b) : B.C (n+9*b+2) (D.odd p j) :=
  (u.ladder base b _ hj).det (u.ladder base b j (by omega))

variable [DecidableEq I] {k : (I → ℤ) → Coordinate R} {inv : R → R}

structure ReadyAt (B : Budget R) (n : ℕ) (D : Cubic R)
    (k : (I → ℤ) → Coordinate R) (inv : R → R) where
  coefs : B.Coefs n D
  single : ∀ i, B.Pair n (k (basis i))
  pair : ∀ i j, i ≠ j → B.Pair n (k (basis i+basis j))
  ie : ∀ {v : I → ℤ} {m : ℕ}, Small v → B.C m (k v).e → B.C m (inv (k v).e)
  idet : ∀ {v w : I → ℤ} {m : ℕ}, Small (v+w) → Small (v-w) →
    B.C m ((k v).det (k w)) → B.C (m+2) (inv ((k v).det (k w)))

def ReadyAt.recipe (a : ReadyAt B n D k inv) (f : Family D k) (u : ∀ r, IsUnit r → r*inv r=1)
  (s : Admissible k) {v : I → ℤ} (t : Recipe I v) (b : ℕ) (h : t.depth ≤ b) :
    B.Pair (n+9*b) (k v) := by
  match v,t with
  | _,.zero =>
    exact Pair.cast f.zero.symm ⟨B.zero,B.one⟩
  | _,.single i => exact (a.single i).up (by omega)
  | _,.pair i j ne => exact (a.pair i j ne).up (by omega)
  | _,.neg x =>
    rw [Recipe.depth] at h
    exact Pair.cast (f.even _).symm (a.recipe f u s x b (by omega))
  | _,.double x =>
    rw [Recipe.depth] at h
    let w : n ≤ n+9*(b-1) := by omega
    let p := a.recipe f u s x (b-1) (by omega)
    exact Pair.cast (f.double _).symm (((a.coefs.up w).dbl p).up (by omega))
  | _,@Recipe.add _ _ v w x y d sm =>
    rw [Recipe.depth] at h
    let g : n ≤ n+9*(b-1) := by omega
    let p := a.recipe f u s x (b-1) (by omega)
    let q := a.recipe f u s y (b-1) (by omega)
    let l := a.recipe f u s d (b-1) (by omega)
    apply Pair.cast (D.addition_eq (f.addition v w) (u _ (s _ sm)))
    exact ((a.coefs.up g).addition p q l (a.ie sm l.e)).up (by omega)
  | _,@Recipe.triple _ _ v w r x y z xy xz yz dm h1 h2 h3 h4 h5 =>
    rw [Recipe.depth] at h
    let p := a.recipe f u s x (b-1) (by omega)
    let q := a.recipe f u s y (b-1) (by omega)
    let l := a.recipe f u s z (b-1) (by omega)
    let d := a.recipe f u s xy (b-1) (by omega)
    let c := a.recipe f u s xz (b-1) (by omega)
    let t := a.recipe f u s yz (b-1) (by omega)
    let m := a.recipe f u s dm (b-1) (by omega)
    let ic := a.idet h1 h2 (p.det m)
    let ig := a.idet h3 h4 (p.det l)
    let it := a.ie h5 q.e
    apply Pair.cast ((f.triple v w r).join_eq (u _ (s.det f h1 h2)) (u _ (s.det f h3 h4)) (u _ (s _ h5)))
    exact (p.join q l d c t ic ig it).up (by omega)
termination_by structural t

end ECDLP.Clear.Budget
