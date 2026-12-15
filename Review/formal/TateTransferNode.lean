import Review.formal.TateTransferHom

/-!
# A numeric schedule for each numerator
The one-element reference model fixes the control flow. Inversions of
fractions just exchange the two signed register pairs, even at a label
where the corresponding arithmetic denominator vanishes.
-/
namespace ECDLP.Tate.Schedule.Fraction
set_option autoImplicit false
open ECDLP.Clear ECDLP.Tate.Lattice
variable {I K : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]
    {n : Nat} (x : Key I → Word K n 0)

def seed (i : Key I) : (budget K n).C 0 ((trivialModel I).env i) :=
  (Diff.input (x i),Diff.read 1)

def ready : (budget K n).ReadyAt 8 (Curve.cubic (trivialModel I).W)
    (trivialModel I).k (trivialModel I).inv where
  coefs := (trivialModel I).coefs (B:=budget K n) (seed x)
  single := (trivialModel I).single (B:=budget K n) (seed x)
  pair i j ne :=
    (trivialModel I).pair (B:=budget K n) (seed x) i j ne
      (Prod.swap ((trivialModel I).gap_rep (B:=budget K n) (seed x) i j))
  ie _ a := Prod.swap a
  idet _ _ a := (a.2.up (by omega),a.1.up (by omega))

def values (i : Key I) := (x i).run

theorem seed_ok (i : Key I) :
    (interp K n).map (seed x i)=Stream.seed (values x) i := by
  simp only [seed,interp,Diff.run_input,Diff.run_read,Stream.seed,Nat.cast_one,values]
  rfl

theorem compatible : (interp K n).ReadyMap (ready x) (Stream.ready (values x)) where
  coefs := (interp K n).model_coefs (trivialModel I) (seed_ok x)
  single i := (interp K n).model_single (trivialModel I) (seed_ok x) i
  pair i j ne := by
    let b := trivialModel I
    let φ := interp K n
    let q := Prod.swap (b.gap_rep (B:=budget K n) (seed x) i j)
    have g := φ.model_gap b (seed_ok x) i j
    have h := φ.model_pair b (seed_ok x) i j ne q
    change φ.point _=b.pair (B:=Stream.budget K) (Stream.seed (values x)) i j ne
      (Prod.swap (b.gap_rep (B:=Stream.budget K) (Stream.seed (values x)) i j))
    rw [←g]
    exact h
  ie _ _ := rfl
  idet _ _ _ := rfl

def node {v : I → Int} {l : Nat} (t : Ready v l) : Word K n (3*(8+9*l)+1) :=
  let m := trivialModel I
  ((ready x).recipe m.family m.valid m.admiss t.val l t.property).e.1.finish

theorem node_eq {v : I → Int} {l : Nat} (t : Ready v l) :
    (node x t).run=Stream.node (values x) t := by
  let m := trivialModel I
  exact congrArg (fun a : (Stream.budget K).Pair (8+9*l) (m.k v) => a.e.1)
    ((interp K n).recipe (compatible x) m.family m.valid m.admiss t.val l t.property)

variable [Fintype I] (pick : Picker I)

def depth (I : Type) [Fintype I] := 3*Model.base I+1

def one : Places I → Word K n (depth I)
  | .inl z =>
    if decode z=0 then Word.read 1
    else node x (signedRecipe pick _ _ (signed_decode z) (Finset.card_le_univ _))
  | .inr (i,j) =>
    if i=j then Word.read 1
    else
      let y := (x (.X i)).sub (x (.X j))
      (y.mul y).up le_rfl (by unfold depth Model.base; omega)

theorem one_eq (j : Places I) :
    (one x pick j).run=Stream.one (values x) pick j := by
  rcases j with s | ⟨i,j⟩
  · rw [one,Stream.one]
    by_cases e : decode s=0
    · erw [ite_eq_left e,ite_eq_left e]; rfl
    erw [ite_eq_right e,ite_eq_right e]
    exact node_eq _ _
  · simp only [one,Stream.one]
    split
    · rfl
    simp only [Word.run_up,Word.run_mul,Word.run_sub,values,pow_two]

def run (enum : Fin (Fintype.card (Places I)) ≃ Places I)
    (bound : Fintype.card (Places I)≤Fintype.card K) : Word K (n+1) (depth I) :=
  Word.prod enum bound (one x pick)

theorem run_eq (enum : Fin (Fintype.card (Places I)) ≃ Places I)
    (bound : Fintype.card (Places I)≤Fintype.card K) :
    (run x pick enum bound).run=Stream.run (values x) pick := by
  simp only [run,Word.run_prod,one_eq,Stream.run]

end ECDLP.Tate.Schedule.Fraction
