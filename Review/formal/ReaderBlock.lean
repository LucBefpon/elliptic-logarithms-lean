import Review.formal.ReaderTree

/-! A block identifies a polynomial of bounded degree, and thus a field element. -/
namespace EllipticLogarithm.Reader
set_option autoImplicit false
open _root_.EllipticLogarithm.Reader.Tree
open Polynomial

variable {p : ℕ}

def vector (c : ℕ → ZMod p) : List ℕ → Tree
  | [] => atom 0
  | i :: l => join (atom ((c i).val + 2^(p.log2+1))) (vector c l)

theorem wire_vector (e : ℕ) (c : ℕ → ZMod p) :
    wire (vector c (List.range e)) = block e c := by
  unfold block
  generalize List.range e = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [vector,wire,wire,ih,List.foldr_cons]

theorem vector_eq [NeZero p] {c d : ℕ → ZMod p} {l : List ℕ}
    (h : vector c l = vector d l) (i : ℕ) (hi : i ∈ l) : c i = d i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [vector,vector,join.injEq,atom.injEq] at h
    rcases List.mem_cons.mp hi with rfl | u
    · exact ZMod.val_injective p (Nat.add_right_cancel h.1)
    · exact ih h.2 u

variable {f g : (ZMod p)[X]}

def modulus (f : (ZMod p)[X]) : Tree :=
  join (atom f.natDegree) (vector (fun i => -f.coeff i) (List.range f.natDegree))

theorem modulus_eq [NeZero p] (hf : f.Monic) (hg : g.Monic) (h : modulus f = modulus g) :
    f = g := by
  rw [modulus,modulus,join.injEq,atom.injEq] at h
  obtain ⟨deg,low⟩ := h
  rw [←deg] at low
  ext i
  rcases lt_trichotomy i f.natDegree with lt | rfl | gt
  · exact neg_injective (vector_eq low i (List.mem_range.mpr lt))
  · rw [hf.coeff_natDegree,deg,hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt gt,coeff_eq_zero_of_natDegree_lt (deg ▸ gt)]

noncomputable def elem (h : f.Monic) (x : AdjoinRoot f) : Tree :=
  vector (AdjoinRoot.modByMonicHom h x).coeff (List.range f.natDegree)

theorem wire_elem (h : f.Monic) (x : AdjoinRoot f) :
    wire (elem h x) = fieldElement h x := wire_vector _ _

private theorem small (h : f.Monic) (ne : f ≠ 1) (x : AdjoinRoot f) :
    (AdjoinRoot.modByMonicHom h x).natDegree < f.natDegree := by
  obtain ⟨u,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt _ h ne

theorem elem_injective [NeZero p] (h : f.Monic) (ne : f ≠ 1) : Function.Injective (elem h) := by
  intro x y e
  apply (AdjoinRoot.mk_leftInverse h).injective
  ext i
  by_cases hi : i < f.natDegree
  · exact vector_eq e i (List.mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt ((small h ne x).trans_le (le_of_not_gt hi)),
      coeff_eq_zero_of_natDegree_lt ((small h ne y).trans_le (le_of_not_gt hi))]

end EllipticLogarithm.Reader
