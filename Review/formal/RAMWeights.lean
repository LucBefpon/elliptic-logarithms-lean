import Review.formal.RAMBoundary

/-!
# Sparse weights and rational centers at the actual atoms
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}
variable {α : Type} {m d : ι → ℕ} {c : α → Data}
open ECDLP.Numerics ECDLP.Numerics.Boundary ECDLP.Poisson
variable {t : ι → ℕ} {A : ι → Atom}

namespace AtomE
def index : Atom → ℕ
  | none => 0
  | some ⟨j,_⟩ => j

theorem empty (a : AtomE e A) : BoolE e (fun i => decide (A i = none)) := by
  apply BoolE.congr (a.tag.eq (NatE.lit _ 0))
  intro i
  cases A i with
  | none => rfl
  | some b => cases b; rfl

theorem level (a : AtomE e A) : NatE e (fun i => index (A i)) := by
  apply a.getFirst.congr
  intro i
  dsimp only
  cases A i with
  | none => rfl
  | some b => cases b; rfl

theorem point (a : AtomE e A) : IntE e (fun i => sample (A i)) := by
  apply (Build.ite _ a.empty (IntE.lit e 0) a.getSecond).congr
  intro i
  dsimp only
  cases A i with
  | none => rfl
  | some b => cases b; rfl

theorem levelPoly (p : Poly e.s n) (h : ∀ i, A i ∈ atoms (n i)) :
    Poly e.s (fun i => index (A i)) := by
  apply (Windows.levelPoly p).down
  intro i
  have r := h i
  cases w : A i with
  | none => exact Nat.zero_le _
  | some b =>
    rcases b with ⟨j,s⟩
    rw [w] at r
    simp [atoms] at r
    exact r.1.le

theorem times (a : AtomE e A) (p : Poly e.s n) (h : ∀ i, A i ∈ atoms (n i)) :
    IntE e (fun i => multiplicity (A i)) := by
  have k := (IntE.lit e 2).pow a.level (levelPoly p h)
  apply (IntE.ite _ a.empty (IntE.lit _ 1) ((IntE.lit _ 2).mul k)).congr
  intro i
  cases A i with
  | none => rfl
  | some b => cases b; rfl

theorem coefficient (a : AtomE e A) (v : NatE e n) (p : Poly e.s n)
    (h : ∀ i, A i ∈ atoms (n i)) (u : NatE e t) (q : Poly e.s t) :
    RatE e (fun i => Boundary.coefficient (n i) (t i) (A i)) := by
  have k := (IntE.lit e 2).pow a.level (levelPoly p h)
  have z := Windows.deltaCode v p k a.point u q
  have L := RatE.natCast (Windows.widthCode v)
  apply (RatE.ite _ a.empty ((RatE.lit e 1).div L) (z.div L)).congr
  intro i
  cases A i with
  | none => rfl
  | some b => cases b; rfl

theorem span (a : AtomE e A) (v : NatE e n) (p : Poly e.s n)
    (h : ∀ i, A i ∈ atoms (n i)) (b : IntE e x) :
    RatE e (fun i => Poisson.span (n i) (x i) (A i)) :=
  ((RatE.natCast (Windows.widthCode v)).mul (RatE.intCast b)).div
    (RatE.intCast (a.times p h))

theorem center (a : AtomE e A) (p : Poly e.s n) (h : ∀ i, A i ∈ atoms (n i))
    (l : IntE e x) (b : IntE e y) :
    RatE e (fun i => Poisson.center (x i) (y i) (A i)) :=
  ((RatE.intCast l).sub (RatE.lit e (1/2))).add
    (((RatE.intCast a.point).mul (RatE.intCast b)).div (RatE.intCast (a.times p h)))
end AtomE

variable {f : ∀ i, Fin (d i) → Atom}
abbrev AtomsE (e : Env ι) {d : ι → ℕ} (x : ∀ i, Fin (d i) → Atom) := VecE e atomData x

structure Tiles (e : Env ι) {d : ι → ℕ} (n : ι → ℕ) (f : ∀ i, Fin (d i) → Atom) : Prop where
  hd : NatE e d
  pd : SmallDim e.s d
  len : NatE e n
  room : Poly e.s n
  choices : AtomsE e f
  mem : ∀ i j, f i j ∈ atoms (n i)

namespace Tiles
variable {g : Env κ} {r : κ → ι} {lo B : ∀ i, Fin (d i) → ℤ}

theorem lift (h : Tiles e n f) (w : Over e g r) :
    Tiles g (fun j => n (r j)) (fun j => f (r j)) :=
  ⟨h.hd.lift w,w.smallDim h.pd,h.len.lift w,w.poly h.room,VecE.lift h.choices w,
    fun _ => h.mem _⟩

theorem coeff (h : Tiles e n f) (tE : NatE e t) (pt : Poly e.s t) :
    RatE e (fun i => multiplier (n i) (f i) (t i)) := by
  have l := tE.add ((NatE.lit _ 2).mul h.hd)
  have p : Poly e.s (fun i => t i + 2*d i) := pt.add ((Bound.lit _ 2).mul h.pd.poly)
  apply RatE.prod h.hd h.pd.poly (fun i j => Boundary.coefficient (n i) (t i+2*d i) (f i j))
  have w := tab_over h.hd
  have z := h.lift w
  have a : AtomE (tab h.hd) (fun j => f (row j) j.2) :=
    VecE.get z.choices (fun j => j.2) (tab_index h.hd)
  exact a.coefficient z.len z.room (fun _ => h.mem _ _) (l.lift w) (w.poly p)

theorem spans (h : Tiles e n f) (u : ZVecE e B) :
    QVecE e (fun i j => Poisson.span (n i) (B i j) (f i j)) := by
  apply VecE.generate h.hd h.pd.poly
  intro κ g r w j t
  have z := h.lift w
  have a : AtomE g (fun i => f (r i) (j i)) := VecE.get z.choices j t
  exact a.span z.len z.room (fun _ => h.mem _ _) ((u.lift w).get j t)

theorem centers (h : Tiles e n f) (l : ZVecE e lo) (u : ZVecE e B) :
    QVecE e (fun i j => Poisson.center (lo i j) (B i j) (f i j)) := by
  apply VecE.generate h.hd h.pd.poly
  intro κ g r w j t
  have z := h.lift w
  have a : AtomE g (fun i => f (r i) (j i)) := VecE.get z.choices j t
  exact a.center z.room (fun _ => h.mem _ _) ((l.lift w).get j t) ((u.lift w).get j t)

end Tiles

end ECDLP.RAM

