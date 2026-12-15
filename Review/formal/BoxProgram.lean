import Review.formal.BoxApprox
import Review.formal.RAMSharp

/-!
# One first-order program at the requested precision
-/
namespace ECDLP.BoxSum
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM ECDLP.Numerics
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Numerics.Cost
open Finset Matrix
open scoped Matrix

variable {ι : Type} {e : Env ι} {d t n : ι → ℕ}
variable {lo B : ∀ i, Fin (d i) → ℤ} {φ : ∀ i, Phi (d i)}

theorem residueE {p : ι → ℚ} (u : RatE e p) : RatE e (fun i => residue (p i)) :=
  u.sub ((RatE.lit e 2).mul (RatE.intCast (u.div (RatE.lit e 2)).floor))

theorem reduceE (p : PhaseE e φ) (h : NatE e d) (q : Poly e.s d) :
    PhaseE e (fun i => reduce (φ i)) := by
  refine ⟨?_,p.lin,p.scalar⟩
  apply MatE.generate h h q q
  intro κ f ρ w j k v z
  have a : RatE f (fun i => (φ (ρ i)).A (j i) (k i)) := (p.mat.lift w).get j k v z
  exact residueE a

theorem shiftedE (p : PhaseE e φ) :
    PhaseE e (fun i => shifted (φ i)) := ⟨p.mat,p.lin,p.scalar.sub (RatE.lit e (1/4))⟩

theorem mixtureE (R : ReductionE) (hd : NatE e d) (pd : SmallDim e.s d)
    (l : ZVecE e lo) (b : ZVecE e B) (p : PhaseE e φ) (pos : ∀ i j, 0 < B i j)
    (small : ∀ i j k, |(φ i).A j k| ≤ 2)
    (hn : NatE e n) (pn : Poly e.s n) (ht : NatE e t) (pt : Poly e.s t) :
    RatE e (fun i => mixture (φ i) (n i) (lo i) (B i) (t i)) := by
  let k i := tileBits (d i) (n i)+t i+1
  obtain ⟨hk',pk'⟩ := tileCode hd pd hn
  have hk : NatE e k := (hk'.add ht).add (NatE.lit _ 1)
  have pk : Poly e.s k := (pk'.add pt).add (Bound.lit _ 1)
  apply RatE.stream (s:=fun i (_ : Fin (d i)) => atoms (n i)) (c:=atomData) hd pd
    (Windows.countCode hn) (Windows.countPoly pn) hk pk (fun i _ => Windows.enumeration (n i))
    (Windows.sweep hn pn d) (fun i => Numerics.term (φ i) (n i) (lo i) (B i) (k i))
  intro κ g ρ w x q mem
  have r : Tiles g (fun j => n (ρ j)) x :=
    ⟨hd.lift w,w.smallDim pd,hn.lift w,w.poly pn,q,fun j => Fintype.mem_piFinset.mp (mem j)⟩
  exact (p.lift w).cell R r.hd r.pd (r.spans (b.lift w)) (r.centers (l.lift w) (b.lift w))
    (fun i j => Poisson.span_pos _ (pos (ρ i) j) _) (fun i => small (ρ i)) (hk.lift w) (w.poly pk)
    (fun i => Boundary.multiplier (n (ρ i)) (x i)) (fun _ h a => r.coeff h a)

def answerData (x : ℚ × ℚ) : Data := .pair (encQ x.1) (encQ x.2)

theorem evaluateE (R : ReductionE) (hd : NatE e d) (pd : SmallDim e.s d)
    (l : ZVecE e lo) (b : ZVecE e B) (p : PhaseE e φ) (pos : ∀ i j, 0 < B i j)
    (ht : NatE e t) (pt : Poly e.s t) :
    Build e (fun i => answerData (evaluate (φ i) (lo i) (B i) (t i))) := by
  have a := reduceE p hd pd.poly
  obtain ⟨hn,pn⟩ := inputCode hd pd b
  have m := hn.add ht
  have q := pn.add pt
  have k := ht.add (NatE.lit _ 2)
  have r := pt.add (Bound.lit _ 2)
  exact (mixtureE R hd pd l b a pos (fun i => reduced (φ i)) m q k r).pair
    (mixtureE R hd pd l b (shiftedE a) pos (fun i => reduced (φ i)) m q k r)

end ECDLP.BoxSum

