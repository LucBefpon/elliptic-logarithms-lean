import Review.formal.GaussRAMInverse
import Review.formal.GaussSearchStack

/-!
# Typed list operations for the enumeration stack

Coefficient lists additionally store their lengths, which identify
the contiguous suffix of the Gram matrix assigned so far.
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.GramShortest (first normSq vector consider bounds search)
open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.RationalGeometry (inverse)
open ECDLP.Gauss.Stack


def listData (c : α → Data) (l : List α) := pack (l.map c)
abbrev TypedListE (e : Env ι) (c : α → Data) (l : ι → List α) :=
  Build e (fun i => listData c (l i))

theorem typedList_bound {l : List α} {m N : ℕ} (r : l.length ≤ N)
    (h : ∀ x ∈ l, (c x).size ≤ m) : (listData c l).size ≤ vectorSize N m := by
  have w : ∀ x ∈ l.map c, x.size ≤ m := by
    intro x hx
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp hx
    exact h y l
  exact (pack_bound w).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact r)) _)

theorem vector_as_list {n : ℕ} (c : α → Data) (x : Fin n → α) :
    vectorData c x = listData c (List.ofFn x) := by
  simp only [vectorData,table,listData,List.map_ofFn,Function.comp_def]

theorem VecE.toList (v : VecE e c x) : TypedListE e c (fun i => List.ofFn (x i)) :=
  Build.congr v (fun _ => vector_as_list _ _)

theorem TypedListE.cases {L : ι → List α} (v : TypedListE e c L) {y : ι → Data}
    (nil : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      (∀ j, L (ρ j) = []) → Build f (fun j => y (ρ j)))
    (cons : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ (a : κ → α) (t : κ → List α), (∀ j, L (ρ j) = a j :: t j) →
        Build f (fun j => c (a j)) → TypedListE f c t → Build f (fun j => y (ρ j))) :
    Build e y := by
  let p := fun i => (listData c (L i)).tag = 0
  refine Build.branch p (v.tag.eq (NatE.lit _ 0)) ?_ ?_
  · apply nil (Over.restrict e p)
    intro i
    have w : (listData c (L i.val)).tag = 0 := i.property
    cases h : L i.val with
    | nil => rfl
    | cons => rw [h] at w; contradiction
  · have h (i : {i // ¬p i}) : ∃ a t, L i.val = a::t := by
      have w : (listData c (L i.val)).tag ≠ 0 := i.property
      cases k : L i.val with
      | nil => exact False.elim (w (by rw [k]; rfl))
      | cons => exact ⟨_,_,rfl⟩
    choose a t g using h
    have z := Over.restrict e (fun i => ¬p i)
    have m : Build (e.pull (Subtype.val : {i // ¬p i} → ι))
        (fun j => .pair (c (a j)) (listData c (t j))) :=
      (v.lift z).congr (fun i => by rw [g]; rfl)
    exact cons z a t g m.fst m.snd

def coeffData (z : List ℤ) := Data.pair (.n z.length) (listData encI z)
abbrev CoeffE (e : Env ι) (z : ι → List ℤ) := Build e (fun i => coeffData (z i))
variable {z y : ι → List ℤ}

theorem CoeffE.length (w : CoeffE e z) : NatE e (fun i => (z i).length) := w.fst

theorem CoeffE.nil (e : Env ι) : CoeffE e (fun _ => []) := (NatE.lit e 0).pair (NatE.lit e 0)

theorem CoeffE.cons {x : ι → ℤ} (w : CoeffE e z) (v : IntE e x) :
    CoeffE e (fun i => x i::z i) := w.length.next.pair (v.pair w.snd)

theorem CoeffE.ofFn {x : ∀ i, Fin (n i) → ℤ} (w : ZVecE e x) (h : NatE e n) :
    CoeffE e (fun i => List.ofFn (x i)) :=
  (h.congr (v:=fun i => (List.ofFn (x i)).length) (fun _ => List.length_ofFn.symm)).pair w.toList

theorem ofFn_vector {z : List ℤ} {n : ℕ} (p : z.length = n) : List.ofFn (vector n z) = z := by
  subst n
  have w : vector z.length z = z.get := by
    funext i
    simp [vector]
  rw [w,List.ofFn_get]

theorem CoeffE.vec (w : CoeffE e z) (p : ∀ i, (z i).length = n i) :
    ZVecE e (fun i => vector (n i) (z i)) := by
  have v : TypedListE e encI z := w.snd
  apply Build.congr v
  intro i
  rw [vector_as_list,ofFn_vector (p i)]

theorem abs_bits (x : ℕ) : (Data.n x).size ≤ x + 2 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.log2_le_self x) 1) 1

def coeffSize (n b : ℕ) := n+2+vectorSize n (signedSize b)+1

theorem coeff_size {z : List ℤ} {n b : ℕ} (p : z.length ≤ n) (v : ListCap z b) :
    (coeffData z).size ≤ coeffSize n b :=
  Nat.add_le_add_right (Nat.add_le_add ((abs_bits _).trans (Nat.add_le_add_right p _))
    (typedList_bound p (fun j w => encI_abs (v j w)))) 1

theorem poly_coeffSize (p : Poly s n) (v : Poly s b) :
    Poly s (fun i => coeffSize (n i) (b i)) :=
  ((p.add (Bound.lit _ 2)).add (poly_vectorSize p (poly_signedSize v))).add (Bound.lit _ 1)

end ECDLP.RAM
