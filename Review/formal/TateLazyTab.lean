import Review.formal.TateLazyTrace
import Review.formal.TateTransferRanges

/-!
# Explicit stack data for signed recipe traversal
Materializing only the current signed vector bounds the extent of all
coordinate closures independently of the number of previously visited
children. The fixed enumeration is shared by every call.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice
variable {I C : Type} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
def tab (enum : Transfer.Enumeration I) (v : I → Int) :=
  let data := Vector.ofFn (v ∘ enum)
  fun i => data.get (enum.symm i)

omit [DecidableEq I] in
theorem tab_eq (enum : Transfer.Enumeration I) (v : I → Int) : tab enum v=v := by
  funext i
  change (Vector.ofFn (v ∘ enum))[(enum.symm i).val] = v i
  rw [Vector.getElem_ofFn]
  simp

namespace Algebra
variable (a : Algebra I C) (enum : Transfer.Enumeration I) (pick : Picker I)

def step (k : Nat) (go : (I → Int) → C) (v : I → Int) : C :=
  if h₀ : (support v).Nonempty then
    let i := (pick _ h₀).val
    if h₁ : ((support v).erase i).Nonempty then
      let j := (pick _ h₁).val
      let q := signBasis i (v i)
      let r := signBasis j (v j)
      let p := v-q-r
      if p=0 then
        a.eval (pad (signTwo i j (Finset.mem_erase.mp (pick _ h₁).property).1.symm (v i) (v j))
          (by omega : 2≤k+2))
      else
        match k with
        | 0 => a.eval (k:=2) ⟨.zero, by simp [Recipe.depth]⟩
        | k+1 =>
          a.join (go p) (go q) (go r) (go (p+q)) (go (p+r)) (go (q+r)) (go (q-r))
    else
      a.eval (pad (signOne i (v i)) (by omega : 1≤k+2))
  else
    a.eval (k:=k+2) ⟨.zero,by simp [Recipe.depth]⟩
def direct : Nat → (I → Int) → C
  | 0, v => a.step pick 0 (fun _ => a.eval (k:=2) ⟨.zero, by simp [Recipe.depth]⟩)
      (tab enum v)
  | k+1, v => a.step pick (k+1) (direct k) (tab enum v)

theorem direct_eq (k : Nat) (v : I → Int) : a.direct enum pick k v=a.run pick k v := by
  induction k generalizing v with
  | zero => rw [direct,tab_eq,step,run]
  | succ k ih => rw [direct,tab_eq,funext ih,step,run]

end Algebra

open Clear
variable {K : Type} [CommRing K] (E : Key I → K) (enum : Transfer.Enumeration I) (pick : Picker I)

def term (z : I → Fin 3) :=
  (trace E).direct enum pick (Fintype.card I) (decode z)

theorem term_eq (z : I → Fin 3) :
    let a := term E enum pick z
    a.value.1.1=Stream.node E (signedRecipe pick _ _ (signed_decode z)
      (Finset.card_le_univ _)) ∧ a.visits≤8^(Fintype.card I+2) ∧ a.depth≤Fintype.card I+2 := by
  rw [term,Algebra.direct_eq]
  exact frames E pick _ _ (signed_decode z) (Finset.card_le_univ _)

end ECDLP.Tate.Schedule.Lazy

