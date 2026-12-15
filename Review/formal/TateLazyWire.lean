import Review.formal.TateLazyBounds

/-!
# Substituting the tree-free scalar reader in the fraction product
All other scalar instructions, including CRT, remain unchanged. The
one charged read replacing each nonempty signed term has an explicit
computation within the transfer tariff.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open LaurentReader ECDLP.Tate.Lattice Clear
variable {w : LaurentReader.Budget} {q H power : Nat} [Fact q.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  (x : Key I → Word (ZMod q) 7803 0) (enum : Transfer.Enumeration I) (pick : Picker I)
  (hq : q≤w.scans) (hi : Fintype.card I≤4*w.dim)
  (cap : Transfer.Capacity I (ZMod q) H power)

def input (i : Key I) : Run w 7815 31285 (Fraction.values x i) := by
  let y := x i
  let a : Scalar (ZMod q) 7803 (Fraction.values x i) :=
    ⟨y.code,rfl,by simpa using y.time,y.space⟩
  exact Run.scalar w 12 72 a hq

def direct (z : I → Fin 3) :
    Run w 15675 (62778+w.reserve)
      (Stream.node (Fraction.values x) (signedRecipe pick _ _ (signed_decode z)
        (Finset.card_le_univ _))) := by
  let E := fun i => (input x hq i).val
  let p := signed E enum pick (w.positive 7815) (w.space+31285) z
  have h := cap.scale
  rw [ZMod.card] at h
  have e : E=Fraction.values x := funext fun i => (input x hq i).ok
  refine ⟨p.val.1.1,?_,p.time,p.space,q,p.time_le.trans (duration_le hq h),
    p.space_le.trans (live_le hi),w.word hq⟩
  rw [signed_eq,e]

def wire : Places I → Word (ZMod q) 7803 (Fraction.depth I)
  | .inl z =>
    if decode z=0 then Word.read 1
    else Word.read (direct x enum pick hq hi cap z).val
  | .inr v => Fraction.one x pick (.inr v)

theorem wire_eq (a : Places I) :
    (wire x enum pick hq hi cap a).run = (Fraction.one x pick a).run := by
  rcases a with z|v
  · rw [Fraction.one_eq,wire,Stream.one]
    split
    · rfl
    exact (direct x enum pick hq hi cap z).ok
  rfl

def product : Word (ZMod q) 7804 (Fraction.depth I) :=
  Word.prod (Transfer.Enumeration.places enum) cap.places (wire x enum pick hq hi cap)

theorem product_eq :
    (product x enum pick hq hi cap).run=Clear.common pick (Fraction.values x) := by
  rw [product,Word.run_prod]
  simp only [wire_eq,Fraction.one_eq]
  exact Stream.run_eq .. 

end ECDLP.Tate.Schedule.Lazy
