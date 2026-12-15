import Review.formal.TateBoxes
import Review.formal.GridTensor
import Mathlib.Tactic

/-!
# Exact ranges for the extra Fourier indices

Each homogeneous gate will use one of four rectangles in four slots.
A dummy slot has length one. These lemmas express the finite Tate sums
as ordinary sums on half-open integer boxes.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open Finset
variable {R : Type} [CommRing R]

def symmetric (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ)
def unsigned (n : ℕ) := Ico (0:ℤ) (n:ℤ)

theorem sym_eq (H : ℕ) (f : ℤ → R) :
    Tate.sym H f = ∑ a ∈ symmetric H, f a := by
  induction H with
  | zero => simp [Tate.sym,symmetric]
  | succ n ih =>
    have e : symmetric (n+1) = insert (-((n:ℤ)+1)) (insert (n+1:ℤ) (symmetric n)) := by
      ext a
      simp only [symmetric,mem_Icc,mem_insert,Int.natCast_add,Int.natCast_one]
      omega
    rw [Tate.sym,ih,e,sum_insert (by simp [symmetric]; omega),
      sum_insert (by simp [symmetric])]
    abel

theorem total_eq (n : ℕ) (f : ℕ → R) :
    Tate.total n f = ∑ a ∈ unsigned n, f a.toNat := by
  induction n with
  | zero => simp [Tate.total,unsigned]
  | succ n ih =>
    have e : unsigned (n+1) = insert (n:ℤ) (unsigned n) := by
      ext a
      simp only [unsigned,mem_Ico,mem_insert,Int.natCast_add,Int.natCast_one]
      omega
    rw [Tate.total,ih,e,sum_insert (by simp [unsigned]),Int.toNat_natCast,add_comm]

abbrev Slots := Fin 4 → ℤ

theorem four_sum (s : Fin 4 → Finset ℤ) (f : Slots → R) :
    ∑ a ∈ Fintype.piFinset s, f a =
    ∑ a ∈ s 0, ∑ b ∈ s 1, ∑ c ∈ s 2, ∑ d ∈ s 3, f ![a,b,c,d] := by
  rw [←Finset.sum_product',←Finset.sum_product',←Finset.sum_product']
  refine Finset.sum_bij' (fun t _ => (((t 0,t 1),t 2),t 3))
    (fun t _ => ![t.1.1.1,t.1.1.2,t.1.2,t.2]) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Fintype.mem_piFinset] at ht
    simp only [mem_product]
    exact ⟨⟨⟨ht 0,ht 1⟩,ht 2⟩,ht 3⟩
  · intro t ht
    simp only [mem_product] at ht
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact ht.1.1.1
    · exact ht.1.1.2
    · exact ht.1.2
    · exact ht.2
  · intro t _
    funext i
    fin_cases i <;> rfl
  · intro t _
    rfl
  · intro t _
    apply congrArg f
    funext i
    fin_cases i <;> rfl

structure Rect where
  lo : Slots
  len : Slots

namespace Rect

def points (s : Rect) := Poisson.box s.lo s.len

def wild (H : ℕ) : Rect := ⟨fun _ => -((H:ℤ)+1),fun _ => 2*((H:ℤ)+1)+1⟩

def center (H M : ℕ) : Rect := ⟨fun _ => 0,![(H:ℤ)+1,(H:ℤ)+1,M,1]⟩

def side (H : ℕ) : Rect := ⟨![-((H:ℤ)+1),0,0,0],![2*((H:ℤ)+1)+1,H,(H:ℤ)+1,1]⟩

theorem symmetric_eq (n : ℕ) :
    Poisson.strip (-((n:ℤ)+1)) (2*((n:ℤ)+1)+1) = symmetric (n+1) := by
  ext
  simp only [Poisson.strip,symmetric,mem_Ico,mem_Icc,Int.natCast_add,Int.natCast_one]
  omega

theorem unsigned_eq (n : ℕ) : Poisson.strip 0 n = unsigned n := by
  simp [Poisson.strip,unsigned]

theorem dummy : Poisson.strip 0 1 = {0} := by
  ext
  simp only [Poisson.strip,mem_Ico,mem_singleton]
  omega

theorem sum_wild (H : ℕ) (f : Slots → R) :
    ∑ v ∈ (wild H).points, f v = ∑ a ∈ symmetric (H+1), ∑ b ∈ symmetric (H+1),
      ∑ c ∈ symmetric (H+1), ∑ d ∈ symmetric (H+1), f ![a,b,c,d] := by
  rw [points,Poisson.box,four_sum]
  simp only [wild,symmetric_eq]

theorem sum_center (H M : ℕ) (f : Slots → R) :
    ∑ v ∈ (center H M).points, f v = ∑ a ∈ unsigned (H+1), ∑ b ∈ unsigned (H+1),
      ∑ c ∈ unsigned M, f ![a,b,c,0] := by
  rw [points,Poisson.box,four_sum]
  have e : Poisson.strip 0 ((H:ℤ)+1) = unsigned (H+1) := by simpa using unsigned_eq (H+1)
  simp [center,e,unsigned_eq,dummy]

theorem sum_side (H : ℕ) (f : Slots → R) :
    ∑ v ∈ (side H).points, f v = ∑ a ∈ symmetric (H+1), ∑ b ∈ unsigned H,
      ∑ c ∈ unsigned (H+1), f ![a,b,c,0] := by
  rw [points,Poisson.box,four_sum]
  have e : Poisson.strip 0 ((H:ℤ)+1) = unsigned (H+1) := by simpa using unsigned_eq (H+1)
  simp [side,e,unsigned_eq,dummy,symmetric_eq,-neg_add_rev]

end Rect
end ECDLP.Laurent
