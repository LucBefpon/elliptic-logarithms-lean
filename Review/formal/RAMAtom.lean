import Review.formal.RAMAtomSweep

/-!
# Generating and encoding the boundary atoms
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

def atomData : Atom → Data
  | none => .n 0
  | some ⟨j,s⟩ => .pair (.n j) (encI s)

abbrev AtomE (e : Env ι) (a : ι → Atom) := Build e (fun i => atomData (a i))

namespace Windows
theorem levelCode (h : NatE e n) : NatE e (fun i => levels (n i)) :=
  (NatE.lit e 20).add ((NatE.lit e 6).mul h)

theorem widthCode (h : NatE e n) : NatE e (fun i => Poisson.width (n i)) :=
  (NatE.lit e 256).mul ((h.add (NatE.lit e 1)).pow_lit 2)

theorem lengthCode (h : NatE e n) : NatE e (fun i => length (n i)) :=
  (NatE.lit e 2).mul ((widthCode h).pow_lit 2)

theorem countCode (h : NatE e n) : NatE e (fun i => count (n i)) :=
  (NatE.lit e 1).add ((levelCode h).mul ((NatE.lit e 4).mul (lengthCode h)))

theorem levelPoly {s : Scale ι} (p : Poly s n) : Poly s (fun i => levels (n i)) :=
  (Bound.lit _ 20).add ((Bound.lit _ 6).mul p)

theorem widthPoly {s : Scale ι} (p : Poly s n) : Poly s (fun i => Poisson.width (n i)) :=
  (Bound.lit _ 256).mul ((p.add (Bound.lit _ 1)).pow 2)

theorem lengthPoly {s : Scale ι} (p : Poly s n) : Poly s (fun i => length (n i)) :=
  (Bound.lit _ 2).mul ((widthPoly p).pow 2)

theorem countPoly {s : Scale ι} (p : Poly s n) : Poly s (fun i => count (n i)) :=
  (Bound.lit _ 1).add ((levelPoly p).mul ((Bound.lit _ 4).mul (lengthPoly p)))

theorem sampleCode (a : NatE e n) (b : IntE e x) (t : NatE e u) :
    IntE e (fun i => sampleAt (n i) (x i) (u i)) := by
  have l := IntE.natCast a
  have j := IntE.natCast t
  exact IntE.ite _ (t.lt ((NatE.lit e 2).mul a)) (j.sub l)
    ((j.sub ((IntE.lit e 3).mul l)).add ((IntE.lit e 2).mul b))

theorem goodCode (a : NatE e n) (b : IntE e x) (t : NatE e u) :
    BoolE e (fun i => goodAt (n i) (x i) (u i)) :=
  (t.lt ((NatE.lit e 2).mul a)).or ((IntE.natCast a).le (sampleCode a b t))

theorem sweep (h : NatE e n) (p : Poly e.s n) (d : ι → ℕ) :
    SweepE (s:=fun i (_ : Fin (d i)) => atoms (n i)) e atomData
      (fun i _ => enumeration (n i)) := by
  intro κ g r w j k _ t
  have a : NatE g (fun i => n (r i)) := h.lift w
  have L := lengthCode a
  have diff := t.sub (NatE.lit g 1)
  have div := (NatE.lit g 4).mul L
  have b : NatE g (fun i => level (n (r i)) (k i).val) := diff.div div
  have mask : NatE g (fun i => slot (n (r i)) (k i).val) := diff.mod div
  have bp : Poly g.s (fun i => level (n (r i)) (k i).val) := by
    apply (w.poly (countPoly p)).down
    intro i
    exact (Nat.div_le_self _ _).trans
      ((Nat.sub_le _ _).trans (k i).isLt.le)
  have M := (IntE.lit g 2).pow b bp
  have pos := sampleCode L M mask
  have reg := goodCode L M mask
  have z := t.eq (NatE.lit g 0)
  constructor
  · apply (Build.ite _ z (NatE.lit g 0) (b.pair pos)).congr
    intro i
    change (if (k i).val = 0 then Data.n 0 else _) =
      atomData (atom (n (r i)) (k i).val)
    by_cases u : (k i).val = 0 <;> simp [u,atom,atomData]
  · apply (Build.ite _ z (BoolE.lit g true) reg).congr
    intro i
    change (if (k i).val = 0 then Data.n true.toNat else _) =
      Data.n (keep (n (r i)) (k i).val).toNat
    by_cases u : (k i).val = 0 <;> simp [u,keep]
end Windows

end ECDLP.RAM

