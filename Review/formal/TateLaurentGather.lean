import Review.formal.TateLaurentHistogram

/-!
# Enumeration, modular powers and one sampled Laurent sum
The sum is accumulated in signed integers. The final reduction and all
modular power loops act on single residues.
-/
namespace ECDLP.Tate.Schedule.Integer.Register
set_option autoImplicit false
open Finset
variable {I : Type} [Fintype I] {N P d k : Nat}

def table (e : Transfer.Enumeration I) (n : Fintype.card I≤N)
    {f : I → Int} (u : ∀ i, Register N P d k (f i)) :
    Register N P (d+1) (k+1) (∑ i, f i) := by
  let g := fun i => if h : i<Fintype.card I then f (e ⟨i,h⟩) else 0
  have eq : ∑ i ∈ range (Fintype.card I), g i = ∑ i, f i := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv e _ _ fun i => by simp [g]
  refine cast eq (sum n (fun i hi => ?_))
  simp only [g,dite_eq_left hi]
  exact u _

end ECDLP.Tate.Schedule.Integer.Register

namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Finset Integer
variable {q N P L j d k : Nat} [Fact q.Prime]

def label (hq : q≤N) (x : ZMod q) : Register N P 0 1 x.val :=
  Register.read _ (by have := x.val_lt; unfold size; omega)

def power {g : ZMod q} (hq : q≤N) (x : Register N P d k g.val) (len : j≤N) :
    Register N P (d+1) (k+2) (g^j).val := by
  have eq : SignedCRT.product q (fun _ => g.val) j = ((g^j).val:Int) := by
    rw [SignedCRT.residue_product,prod_const,card_range,←ZMod.val_intCast]
    simp
  have pos := (Fact.out : q.Prime).pos
  rw [←eq,show k+2=1+k+1 by omega]
  exact Register.product len ((Register.nat _ hq).up (Nat.zero_le d) le_rfl)
    (by omega) (fun _ _ => x)

def gather (hq : q≤N) (len : 2*L+1≤N) (g : ZMod q) (samples : Nat → Nat → Int)
    (bound : ∀ j≤L, ∀ a<2*L+1, (samples j a).natAbs≤P) :
    Register N P 7 21 (Deform.sampleSum L g 16 samples).val := by
  let value (j : Nat) := Histogram.extract (2*L+1) 16 (samples j) * ((g^j).val:Int)
  have eq : ((∑ j ∈ range (L+1), value j) % q:Int) =
      ((Deform.sampleSum L g 16 samples).val:Int) := by
    rw [←ZMod.val_intCast,Deform.sampleSum,Interpolation.loop_eq,zero_add]
    simp [value]
  rw [←eq]
  let a : ∀ j, j<L+1 → Register N P 5 18 (value j) := fun j hj =>
    (histogram (samples j) len (bound j (by omega))).mul
      (power hq (label hq g) (by omega))
  exact (Register.sum (by omega) a).mod (Register.nat q hq)

end ECDLP.Tate.Schedule.LaurentReader
