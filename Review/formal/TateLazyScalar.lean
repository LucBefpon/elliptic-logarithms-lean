import Review.formal.TateLazyRecipe
import Review.formal.TateTransferNode

/-!
# A signed-recipe fold returning four field elements
No formula, table or recipe is returned to the caller. The two inverses
of determinants and the inverse of the first coordinate are just swaps.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {I K : Type} [DecidableEq I] [CommRing K]

abbrev Four (K : Type) := (K × K) × (K × K)

def toPair (u : Four K) : (Stream.budget K).Pair 0 (⟨0,0⟩:Coordinate PUnit) :=
  ⟨u.1,u.2⟩

def collect {n : Nat} {p : Coordinate PUnit} (u : (Stream.budget K).Pair n p) : Four K :=
  (u.e,u.h)

def combine (x y z u v w t : Four K) : Four K :=
  let p := toPair x
  let q := toPair y
  let l := toPair z
  let m := toPair t
  let h := p.join (x:=0) (y:=0) (z:=0) q l (toPair u) (toPair v) (toPair w)
    (Prod.swap (p.det m)) (Prod.swap (p.det l)) (Prod.swap q.e)
  collect h

variable (E : Key I → K)

def leaf {v : I → Int} {k : Nat} (r : Ready v k) : Four K :=
  let m := trivialModel I
  collect ((Stream.ready E).recipe m.family m.valid m.admiss r.val k r.property)

def scalar : Algebra I (Four K) where
  eval := leaf E
  join := combine
  comp := by
    intros
    unfold leaf
    dsimp only
    rw [Clear.Budget.ReadyAt.recipe]
    rfl

variable [Fintype I] (pick : Picker I)

def one : Places I → K
  | .inl z =>
    if decode z=0 then 1
    else ((scalar E).run pick (Fintype.card I) (decode z)).1.1
  | .inr (i,j) => if i=j then 1 else (E (.X i)-E (.X j))^2

theorem one_eq (x : Places I) : one E pick x=Stream.one E pick x := by
  rcases x with z|⟨i,j⟩
  · rw [one,Stream.one]
    split
    · rfl
    rw [Algebra.correct _ _ _ _ (signed_decode z) (Finset.card_le_univ _)]
    rfl
  rfl

def total := ∏ x, one E pick x

theorem total_eq : total E pick=Clear.common pick E := by
  unfold total
  simp_rw [one_eq]
  exact Stream.run_eq E pick

end ECDLP.Tate.Schedule.Lazy
