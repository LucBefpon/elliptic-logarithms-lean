import Review.formal.GroupWireCode
import Review.formal.GroupRAMPresentation

/-!
# Lists of standard residues and the public bit string

This correspondence uses only the specified public data. It does not
invoke a result about the logarithm, summation, or machine simulation.
-/
namespace ECDLP.Wire
set_option autoImplicit false
open RAM WeierstrassCurve GroupReduction.Trace

def Canonical (p e : ℕ) (v : Coefficients) : Prop :=
  v.length=e ∧ ∀ a ∈ v, a<p

def residues {p e : ℕ} (v : Fin e → ZMod p) : Coefficients :=
  List.ofFn (fun j => (v j).val)

theorem residues_canonical {p e : ℕ} [NeZero p] (v : Fin e → ZMod p) :
    Canonical p e (residues v) := by
  refine ⟨List.length_ofFn,?_⟩
  intro a ha
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp ha
  simp only [residues,List.getElem_ofFn]
  exact ZMod.val_lt _

theorem residues_tree {p e : ℕ} (v : Fin e → ZMod p) :
    vectorTree (residues v) = table (fun j => .n (v j).val) := by
  rw [vectorTree,residues,List.map_ofFn]
  rfl

variable {F : Extension} {W : Affine F.K}

def vectorOf (x : F.K) : Coefficients := residues x.get
def relationOf (F : Extension) : Coefficients :=
  residues (fun j : Fin F.degree => F.c[j.val])

def pointOf : W.Point → Coordinates
  | .zero => none
  | .some x y _ => some (vectorOf x,vectorOf y)

def record (i : Problem) : Record :=
  ⟨i.F.p,i.F.degree,relationOf i.F,vectorOf i.W.a₁,vectorOf i.W.a₂,vectorOf i.W.a₃,
    vectorOf i.W.a₄,vectorOf i.W.a₆,pointOf i.P,pointOf i.Q⟩

theorem canonical (x : F.K) : Canonical F.p F.degree (vectorOf x) := residues_canonical _

theorem origin (F : Extension) :
    vectorOf (F:=F) 0 = List.replicate F.degree 0 := by
  simp only [vectorOf,residues,Block.get_zero,ZMod.val_zero,List.ofFn_const]

theorem vectorOf_tree (x : F.K) : vectorTree (vectorOf x) = Extension.value x :=
  residues_tree x.get

theorem pointOf_tree (P : W.Point) : pointTree F.degree (pointOf P) = Extension.point P := by
  cases P with
  | zero =>
    simp only [Extension.point,Extension.tag,Extension.x,Extension.y,pointOf,pointTree,
      ←origin F,vectorOf_tree]
  | some =>
    simp only [Extension.point,Extension.tag,Extension.x,Extension.y,pointOf,pointTree,
      vectorOf_tree]

theorem record_tree (i : Problem) : tree (record i) = i.input := by
  simp only [tree,record,relationOf,residues_tree,vectorOf_tree,pointOf_tree]
  rfl

theorem record_bits (i : Problem) : input (record i) = BitStacks.binaryWord i.input := by
  rw [←tree_eq,record_tree]

theorem record_injective : Function.Injective record := by
  intro i j h
  apply Problem.input_injective
  rw [←record_tree,←record_tree,h]

theorem compact_separation {i j : Problem} {s t : List Bool}
    (h : BitStacks.binaryWord i.input ++ s = BitStacks.binaryWord j.input ++ t) :
    i=j ∧ s=t := by
  rw [←record_bits,←record_bits] at h
  obtain ⟨e,u⟩ := input_prefix h
  exact ⟨record_injective e,u⟩

#print axioms record_bits
#print axioms compact_separation

end ECDLP.Wire
