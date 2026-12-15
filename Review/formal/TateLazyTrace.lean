import Review.formal.TateLazyScalar

/-!
# Total visits and nested frames of the tree-free traversal
Counters depend only on the current children, never on the recursive
syntax as a whole. A terminal can contain a bounded signed pair formula.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {I K : Type} [DecidableEq I] [CommRing K]

structure Item (K : Type) where
  value : Four K
  visits : Nat
  depth : Nat

def merge (x y z u v w t : Item K) : Item K where
  value := combine x.value y.value z.value u.value v.value w.value t.value
  visits := x.visits+y.visits+z.visits+u.visits+v.visits+w.visits+t.visits+1
  depth := max (max (max x.depth y.depth) (max z.depth u.depth))
    (max v.depth (max w.depth t.depth))+1

variable (E : Key I → K)

def trace : Algebra I (Item K) where
  eval r := ⟨(scalar E).eval r,r.val.nodes,r.val.depth⟩
  join := merge
  comp := by
    intro p q r k x y z u v w t h₁ h₂ h₃ h₄ h₅ h
    exact congrArg (fun a => (⟨a,_,_⟩ : Item K))
      ((scalar E).comp x y z u v w t h₁ h₂ h₃ h₄ h₅ h)

variable [Fintype I] (pick : Picker I)

theorem frames (k : Nat) (v : I → Int) (h : Lattice.Signed v) (lim : (support v).card≤k) :
    let r := (trace E).run pick k v
    r.value.1.1=Stream.node E (signedRecipe pick k v h lim) ∧
    r.visits≤8^(k+2) ∧ r.depth≤k+2 := by
  dsimp only
  rw [Algebra.correct _ _ k v h lim]
  let t := signedRecipe pick k v h lim
  exact ⟨rfl,t.val.nodes_le.trans (Nat.pow_le_pow_right (by decide) t.property),t.property⟩

omit [Fintype I] in
theorem terminal {v : I → Int} {k n : Nat} (r : Ready v k) (h : k≤n) (l : k≤2) :
    (pad r h).val.nodes≤64 :=
  r.val.nodes_le.trans (Nat.pow_le_pow_right (by decide) (r.property.trans l))

end ECDLP.Tate.Schedule.Lazy
