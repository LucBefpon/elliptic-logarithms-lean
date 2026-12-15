import Review.formal.RAMAnalytic
import Review.formal.RAMAtom

/-!
# The rational boundary kernel

The short integer window is implemented by a loop starting at its left
endpoint, with an explicit mask. Neither the input interval nor a full
dyadic grid is generated.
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

theorem BoolE.conj {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (a : BoolE e (fun i => decide (P i))) (b : BoolE e (fun i => decide (Q i))) :
    BoolE e (fun i => decide (P i ∧ Q i)) :=
  (a.and b).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

theorem BoolE.disj {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (a : BoolE e (fun i => decide (P i))) (b : BoolE e (fun i => decide (Q i))) :
    BoolE e (fun i => decide (P i ∨ Q i)) :=
  (a.or b).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

theorem window_sum (L : ℕ) (s : ℤ) (f : ℤ → ℚ) :
    (∑ j : Fin (2*L+1), f (s-L+j.val)) = ∑ r ∈ Icc (s-L) (s+L), f r := by
  refine sum_bij (fun j _ => s-L+j.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    have := j.isLt
    rw [mem_Icc]
    omega
  · intro j _ k _ u
    exact Fin.ext (by omega)
  intro y r
  rw [mem_Icc] at r
  let j : Fin (2*L+1) := ⟨(y-(s-L)).toNat,by omega⟩
  exact ⟨j,mem_univ _,by dsimp [j]; omega⟩

namespace Windows
theorem varianceCode (h : NatE e n) : RatE e (fun i => variance (n i)) :=
  ((RatE.lit _ 3).mul ((RatE.natCast (widthCode h)).pow_lit 2)).div (RatE.lit _ 4)

theorem kernelCode (h : NatE e n) (a : IntE e x) (b : IntE e y)
    (u : NatE e t) (p : Poly e.s t) :
    RatE e (fun i => kernel (n i) (x i) (y i) (t i)) := by
  have v := varianceCode h
  have r := (((RatE.intCast a).sub ((RatE.intCast b).div (RatE.lit _ 2))).pow_lit 2).div v
  have z := u.add (NatE.lit _ 2)
  have w : Poly e.s (fun i => t i+2) := p.add (Bound.lit _ 2)
  exact (r.gaussian z w).mul (v.invSqrt z w)

def picked (n : ℕ) (m s : ℤ) (t : ℕ) (r : ℤ) : ℚ :=
  let L := (length n:ℤ)
  if 0≤r ∧ r<m ∧ 2*r-L≤s ∧ s<2*r+L then kernel n r s t else 0

theorem pickedCode {z : ι → ℤ} (h : NatE e n) (m : IntE e x) (s : IntE e y)
    (u : NatE e t) (p : Poly e.s t) (r : IntE e z) :
    RatE e (fun i => picked (n i) (x i) (y i) (t i) (z i)) := by
  have a := (IntE.lit _ 2).mul r
  have l := IntE.natCast (lengthCode h)
  have g := ((IntE.lit _ 0).le r).conj
    ((r.lt m).conj (((a.sub l).le s).conj (s.lt (a.add l))))
  exact RatE.ite _ g (kernelCode h r s u p) (RatE.lit _ 0)

def support (n : ℕ) := 2*length n+1

theorem guard_eq (n : ℕ) : guardBits n = bits (support n) := by
  rw [guardBits,length_eq,Int.toNat_natCast];rfl

theorem sum_eq (n : ℕ) (m s : ℤ) (t : ℕ) :
    (∑ j : Fin (support n), picked n m s t (s/2-length n+j.val)) =
      ∑ r ∈ nearby n m s, kernel n r s t := by
  rw [support,window_sum,nearby,length_eq,Finset.sum_filter]
  rfl

theorem deltaCode (h : NatE e n) (pn : Poly e.s n) (m : IntE e x) (s : IntE e y)
    (u : NatE e t) (p : Poly e.s t) :
    RatE e (fun i => Boundary.delta (n i) (x i) (y i) (t i)) := by
  have k : NatE e (fun i => support (n i)) :=
    ((NatE.lit e 2).mul (lengthCode h)).add (NatE.lit e 1)
  have pk : Poly e.s (fun i => support (n i)) :=
    ((Bound.lit _ 2).mul (lengthPoly pn)).add (Bound.lit _ 1)
  have q : NatE e (fun i => guardBits (n i)+t i) :=
    (k.bitLength.add u).congr fun i => by rw [guard_eq]
  have pq : Poly e.s (fun i => guardBits (n i)+t i) := by
    simp_rw [guard_eq]
    exact (poly_bits pk).add p
  have r := (s.div (IntE.lit _ 2)).sub (IntE.natCast (lengthCode h))
  have w := tab_over k
  have a := IntE.add (r.lift w) (IntE.natCast (tab_index k))
  have b := RatE.sum k pk (fun i j => picked (n i) (x i) (y i) (guardBits (n i)+t i)
    (y i/2-length (n i)+j.val)) (pickedCode (h.lift w) (m.lift w) (s.lift w) (q.lift w)
      (w.poly pq) a)
  have c := ((IntE.lit _ 0).le s).conj (s.lt ((IntE.lit _ 2).mul m))
  apply ((RatE.ite _ c (RatE.lit _ 1) (RatE.lit _ 0)).sub b).congr
  intro i
  rw [sum_eq]
  rfl

end Windows

end ECDLP.RAM

