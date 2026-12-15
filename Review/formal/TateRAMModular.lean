import Review.formal.TateRAMContext
import Review.formal.GroupRAMEuclid
import Review.formal.GroupRAMStrip

/-!
# Streaming modular products and cofactor residues for signed CRT

Even the proof of the resource bound keeps the running residue below its
positive modulus. The mathematical product in the correctness statement
is never a register of the constructed program.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.SignedCRT ECDLP.Clear Finset
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {n b cut k j : ι → ℕ} {m d : ι → ℕ → ℤ} {p : ι → ℤ}

structure StreamE (e : Env ι) (n : ι → ℕ) (m : ι → ℕ → ℤ) : Prop where
  len : NatE e n
  time : Subexp e.s n
  read : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : κ → ℕ, NatE f j → (∀ i, j i < n (r i)) → IntE f (fun i => m (r i) (j i))

namespace StreamE
variable (h : StreamE e n m)
include h

theorem lift (w : Over e f r) :
    StreamE f (fun i => n (r i)) (fun i => m (r i)) :=
  ⟨h.len.over w,w.subexp h.time,fun z => h.read (w.trans z)⟩

theorem get (l : NatE e j) (lt : ∀ i, j i<n i) :
    IntE e (fun i => m i (j i)) := h.read (Over.refl _) j l lt

theorem sum : IntE e (fun i => addLoop (m i) (n i) 0) :=
  (IntE.sumRange h.len h.time m
    (h.read (tab_over h.len) _ (tab_index h.len) col_lt)).congr (fun _ => by rw [addLoop_eq,zero_add])

theorem prod (v : IntE e p) (hv : ∀ i, 0<p i) :
    IntE e (fun i => product (p i) (m i) (n i)) := by
  let x := fun i k => (product (p i) (m i) k).toNat
  have val (i k) : (x i k:ℤ)=product (p i) (m i) k := by
    simp only [x,residue_product]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (hv i).ne')
  have start : NatE e (fun i => x i 0) :=
    ((IntE.lit _ 1).mod v).toNat
  have l (i k) (_ : k<n i) : x i k ≤ (p i).toNat := by
    unfold x
    rw [residue_product]
    exact Int.toNat_le_toNat (Int.emod_lt_of_pos _ (hv i)).le
  refine IntE.congr (IntE.natCast (finite_nat h.len h.time x start v.toNat l ?_)) (fun _ => val _ _)
  intro κ f r w j hj lt ht
  refine (((IntE.natCast ht).mul (h.read w j hj lt)).mod (v.over w)).toNat.congr ?_
  intro i
  rw [val]
  unfold x
  rw [residue_product,residue_product,prod_range_succ]
  rw [Int.mul_emod (_ % _),Int.emod_emod,←Int.mul_emod]

theorem cofactor (v : IntE e p) (hv : ∀ i, 0<p i) (l : NatE e j) :
    IntE e (fun i => cofMod (p i) (m i) (n i) (j i)) := by
  refine prod ⟨h.len,h.time,?_⟩ v hv
  intro κ f r w t ht lt
  exact IntE.ite _ (ht.eq (l.over w)) (IntE.lit f 1) (h.read w t ht lt)

end StreamE
end ECDLP.Tate.Uniform
