import Review.formal.RAMWord
import Review.formal.NumericalSharp
import Review.formal.RAMWeights

/-!
# Uniform implementation of the public box calculation

The only modular premise is production of the reduction word and the
two basis matrices on the rational input. The calls have no advice.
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
open ECDLP.Gauss ECDLP.Numerics ECDLP.Numerics.Cost DLog.Exponentials DLog.Constants
open Matrix
open scoped Matrix
variable {m d t k l : ι → ℕ}
variable {P : ∀ i, QPacket (Fin (d i))} {z : ∀ i, Fin (d i) → ℤ}
variable {a b : ι → Pair} {w : ι → Radical}
variable {L Y : ∀ i, Fin (d i) → ℚ} {φ : ∀ i, Phi (d i)} {B : ι → ℕ}

theorem PhaseE.cell (a : PhaseE e φ) (R : ReductionE) (u : NatE e d) (pd : SmallDim e.s d)
    (l : QVecE e L) (y : QVecE e Y) (pos : ∀ i j, 0 < L i j)
    (small : ∀ i j k, |(φ i).A j k| ≤ 2) (ht : NatE e t) (pt : Poly e.s t)
    (A : ι → ℕ → ℚ)
    (factor : ∀ k : ι → ℕ, NatE e k → Poly e.s k → RatE e (fun i => A i (k i))) :
    RatE e (fun i => Numerics.cell (φ i) (L i) (Y i) (A i) (t i)) := by
  let S i := Numerics.initial (φ i) (L i) (Y i)
  let F i := Ambient.cachedFrame (L i) (-(φ i).A)
  let B i := Packet.cap (d i) (control (L i))
  have p := a.initial u pd.poly l y
  have pa := a.neg u pd.poly
  have hb : NatE e B := u.frameCap (QVecE.control l u pd.poly)
  have v (i) : (S i).val.Valid := by
    unfold S
    rw [initial_eq]
    exact (φ i).valid (fun j => by exact_mod_cast pos i j) _
  have nz (i) : ∀ j, L i j ≠ 0 := fun j => (pos i j).ne'
  have sym (i) : (-(φ i).A)ᵀ = -(φ i).A := by rw [transpose_neg,(φ i).symm]
  have g (i) : (S i).val.Good (F i) := by
    unfold F
    rw [Ambient.cachedFrame_eq]
    exact Ambient.good (nz i) (sym i) (aligned _ _ _)
  have hf (i) : (F i).Bounded (B i) := by
    have h := Packet.bounded_frame (v i) (g i) (controlled _ _ _ (nz i) (small i))
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨q,U,V⟩ := R u pd hb l pa nz sym hf
  obtain ⟨r,pkt⟩ := p.finish (F:=F) u pd.poly hb v g hf q U V
  obtain ⟨k,kp⟩ := p.gain u pd.poly
  exact pkt.block r u pd k kp ht pt A factor

variable {lo length : ∀ i, Fin (d i) → ℤ}

theorem inputCode (hd : NatE e d) (pd : SmallDim e.s d) (b : ZVecE e length) :
    NatE e (fun i => inputSize (length i)) ∧ Poly e.s (fun i => inputSize (length i)) := by
  have q : IntE (tab hd) (fun j => length j.1 j.2) :=
    (b.lift (tab_over hd)).get (fun j => j.2) (tab_index hd)
  have v := NatE.sum hd pd.poly.time (fun i j => (length i j).natAbs) q.natAbs
  exact ⟨hd.add v.bitLength,pd.poly.add v.width⟩

theorem tileCode (hd : NatE e d) (pd : SmallDim e.s d) (h : NatE e n) :
    NatE e (fun i => tileBits (d i) (n i)) ∧ Poly e.s (fun i => tileBits (d i) (n i)) := by
  have u := (NatE.lit _ 1).add ((Windows.levelCode h).mul
    ((NatE.lit _ 8).mul ((Windows.widthCode h).pow_lit 2)))
  exact ⟨hd.mul u.bitLength,pd.poly.mul u.width⟩

theorem sharpE (R : ReductionE) : OracleE Numerics.sharp := by
  intro ι e d T lo length φ hd pd _ l b p pos small
  let n i := inputSize (length i)
  let k i := tileBits (d i) (n i)+6+1
  obtain ⟨hn,pn⟩ := inputCode hd pd b
  obtain ⟨hk',pk'⟩ := tileCode hd pd hn
  have hk : NatE e k := (hk'.add (NatE.lit _ 6)).add (NatE.lit _ 1)
  have pk : Poly e.s k := (pk'.add (Bound.lit _ 6)).add (Bound.lit _ 1)
  simp only [Numerics.sharp,materialize_eq]
  apply RatE.pack _ (NatE.lit _ 4) (Bound.lit _ 4)
  apply RatE.stream (s:=fun i (_ : Fin (d i)) => atoms (n i)) (c:=atomData) hd pd
    (Windows.countCode hn) (Windows.countPoly pn) hk pk (fun i _ => Windows.enumeration (n i))
    (Windows.sweep hn pn d) (fun i => Numerics.term (φ i) (n i) (lo i) (length i) (k i))
  intro κ g ρ w x q mem
  have r : Tiles g (fun j => n (ρ j)) x :=
    ⟨hd.lift w,w.smallDim pd,hn.lift w,w.poly pn,q,fun j => Fintype.mem_piFinset.mp (mem j)⟩
  exact (p.lift w).cell R r.hd r.pd (r.spans (b.lift w)) (r.centers (l.lift w) (b.lift w))
    (fun i j => Poisson.span_pos _ (pos (ρ i) j) _) (fun i => small (ρ i)) (hk.lift w) (w.poly pk)
    (fun i => Boundary.multiplier (n (ρ i)) (x i)) (fun _ h a => r.coeff h a)

end ECDLP.RAM

