import Review.formal.ClearPool

/-!
# Generating the numerator factors without a secret input

The auxiliary data and the true input ring need not be supplied to the
generator. The circuit shape, down to the integral formulas, is
independent of all models. The singleton ring then gives one concrete
implementation on public data.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice

variable {A I R S : Type} [CommRing R] [CommRing S] {n m : ℕ}

abbrev Formula (A : Type) := Form A × Form A

def Frac.shape {E : A → R} {x : R} (f : Frac E n x) : Formula A := (f.num,f.den)

def shape {E : A → R} {x : Coordinate R} (f : (Frac.budget E).Pair n x) :
    Formula A × Formula A := (Frac.shape f.e,Frac.shape f.h)

variable [DecidableEq I] (M : Model I R) (N : Model I S)

namespace Model

abbrev get {v : I → ℤ} (t : Recipe I v) (k : ℕ) (h : t.depth ≤ k) :=
  M.fractions.recipe M.family M.valid M.admiss t k h

theorem get_double {v : I → ℤ} (p : (Frac.budget M.env).Pair n (M.k v))
    (p' : (Frac.budget N.env).Pair n (N.k v)) (e : shape p = shape p') (h : 8 ≤ n) :
    shape ((M.fractions.coefs.up h).dbl p) = shape ((N.fractions.coefs.up h).dbl p') := by
  rcases p with ⟨⟨a,b,_,_,_⟩,⟨c,d,_,_,_⟩⟩
  rcases p' with ⟨⟨a',b',_,_,_⟩,⟨c',d',_,_,_⟩⟩
  change ((a,b),c,d) = ((a',b'),c',d') at e
  cases e
  rfl


local macro "synchronize " p:ident " and " q:ident " using " h:ident : tactic =>
  `(tactic| (
    rcases ($p) with ⟨⟨a,b,_,_,_⟩,⟨c,d,_,_,_⟩⟩
    rcases ($q) with ⟨⟨a',b',_,_,_⟩,⟨c',d',_,_,_⟩⟩
    have e : ((a,b),c,d) = ((a',b'),c',d') := $h
    cases e))

theorem get_add {v w : I → ℤ}
    (p : (Frac.budget M.env).Pair n (M.k v)) (p' : (Frac.budget N.env).Pair n (N.k v))
    (q : (Frac.budget M.env).Pair n (M.k w)) (q' : (Frac.budget N.env).Pair n (N.k w))
    (d : (Frac.budget M.env).Pair n (M.k (v-w)))
    (d' : (Frac.budget N.env).Pair n (N.k (v-w)))
    (a : shape p = shape p') (b : shape q = shape q') (c : shape d = shape d')
    (h : 8 ≤ n) (s : Small (v-w)) :
    shape ((M.fractions.coefs.up h).addition p q d (M.fractions.ie s d.e)) =
    shape ((N.fractions.coefs.up h).addition p' q' d' (N.fractions.ie s d'.e)) := by
  synchronize p and p' using a
  synchronize q and q' using b
  synchronize d and d' using c
  rfl

theorem get_triple {v w r : I → ℤ}
    (p : (Frac.budget M.env).Pair n (M.k v)) (p' : (Frac.budget N.env).Pair n (N.k v))
    (q : (Frac.budget M.env).Pair n (M.k w)) (q' : (Frac.budget N.env).Pair n (N.k w))
    (z : (Frac.budget M.env).Pair n (M.k r)) (z' : (Frac.budget N.env).Pair n (N.k r))
    (pq : (Frac.budget M.env).Pair n (M.k (v+w)))
    (pq' : (Frac.budget N.env).Pair n (N.k (v+w)))
    (pz : (Frac.budget M.env).Pair n (M.k (v+r)))
    (pz' : (Frac.budget N.env).Pair n (N.k (v+r)))
    (qz : (Frac.budget M.env).Pair n (M.k (w+r)))
    (qz' : (Frac.budget N.env).Pair n (N.k (w+r)))
    (d : (Frac.budget M.env).Pair n (M.k (w-r)))
    (d' : (Frac.budget N.env).Pair n (N.k (w-r)))
    (a : shape p = shape p') (b : shape q = shape q') (c : shape z = shape z')
    (e : shape pq = shape pq') (f : shape pz = shape pz') (g : shape qz = shape qz')
    (l : shape d = shape d') (h1 : Small (v+(w-r))) (h2 : Small (v-(w-r)))
    (h3 : Small (v+r)) (h4 : Small (v-r)) (h5 : Small w) :
    shape (p.join q z pq pz qz (M.fractions.idet h1 h2 (p.det d))
      (M.fractions.idet h3 h4 (p.det z)) (M.fractions.ie h5 q.e)) =
    shape (p'.join q' z' pq' pz' qz' (N.fractions.idet h1 h2 (p'.det d'))
      (N.fractions.idet h3 h4 (p'.det z')) (N.fractions.ie h5 q'.e)) := by
  synchronize p and p' using a
  synchronize q and q' using b
  synchronize z and z' using c
  synchronize pq and pq' using e
  synchronize pz and pz' using f
  synchronize qz and qz' using g
  synchronize d and d' using l
  rfl

theorem get_shape {v : I → ℤ} (t : Recipe I v) (k : ℕ) (h : t.depth ≤ k) :
    shape (M.get t k h) = shape (N.get t k h) := by
  induction t generalizing k with
  | zero | single | pair => rw [get,get,Budget.ReadyAt.recipe,Budget.ReadyAt.recipe]; rfl
  | neg p hp =>
    rw [get,get,Budget.ReadyAt.recipe,Budget.ReadyAt.recipe]
    exact hp k (by rw [Recipe.depth] at h;omega)
  | double p hp =>
    rw [get,get,Budget.ReadyAt.recipe,Budget.ReadyAt.recipe]
    exact M.get_double N _ _ (hp (k-1) (by rw [Recipe.depth] at h;omega)) (by omega)
  | add p q d sm hp hq hd =>
    rw [get,get,Budget.ReadyAt.recipe,Budget.ReadyAt.recipe]
    rw [Recipe.depth] at h
    exact M.get_add N _ _ _ _ _ _ (hp (k-1) (by omega)) (hq (k-1) (by omega))
      (hd (k-1) (by omega)) (by omega) sm
  | triple _ _ _ _ _ _ _ h1 h2 h3 h4 h5 a b c e f g l =>
    rw [get,get,Budget.ReadyAt.recipe,Budget.ReadyAt.recipe]
    rw [Recipe.depth] at h
    exact M.get_triple N _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (a (k-1) (by omega)) (b (k-1) (by omega)) (c (k-1) (by omega))
      (e (k-1) (by omega)) (f (k-1) (by omega)) (g (k-1) (by omega)) (l (k-1) (by omega))
      h1 h2 h3 h4 h5

variable [Fintype I] (pick : Picker I)

theorem pool_shape (j : Places I) :
    (M.value_frac pick j).num = (N.value_frac pick j).num := by
  rcases j with z|⟨i,j⟩
  · by_cases h : decode z = 0
    · erw [value_frac,value_frac,dite_eq_left h,dite_eq_left h]; rfl
    · erw [value_frac,value_frac,dite_eq_right h,dite_eq_right h]
      let t := signedRecipe pick _ _ (signed_decode z) (Finset.card_le_univ _)
      exact congrArg (fun x => x.1.1) (M.get_shape N t.val _ t.property)
  · by_cases h : i=j
    · erw [value_frac,value_frac,dite_eq_left h,dite_eq_left h]; rfl
    · erw [value_frac,value_frac,dite_eq_right h,dite_eq_right h]; rfl

end Model
end ECDLP.Clear
