import Review.formal.TateRAMResidue

/-!
# Prime streaming for signed CRT

The callback is required only at prime ordinals strictly between the cut
and the scan limit. Composite and small ordinals are handled internally.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.SignedCRT ECDLP.Clear Finset
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {n b cut k j : ι → ℕ} {m d : ι → ℕ → ℤ} {p : ι → ℤ}

theorem fromPrimes (v : IntE e p) (hv : ∀ i, 0<p i) (c : NatE e cut) (z : NatE e b)
    (time : Subexp e.s (fun i => SignedCRT.span (cut i) (b i)))
    (read : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : κ → ℕ, NatE f j →
      (∀ i, cut (r i)<j i ∧ j i < SignedCRT.span (cut (r i)) (b (r i)) ∧ (j i).Prime) →
      IntE f (fun i => d (r i) (j i))) :
    IntE e (fun i => SignedCRT.fromPrimes (p i) (cut i) (b i) (d i)) := by
  let len := spanE c z
  have h := auxStream c len time
  have pos (i j) (t : j < SignedCRT.span (cut i) (b i)) : 0 < aux (cut i) j :=
    (aux_good (cut i) _).1 j (mem_range.mpr t)
  refine h.residue ⟨len,time,?_⟩ pos v hv
  intro κ f r w j hj lt
  let b' := fun i => cut (r i)<j i ∧ (j i).Prime
  have test := ((c.over w).lt hj).andTest (hj.prime ((w.subexp time).down (fun i => (lt i).le)))
  refine Build.branch b' test ?_ ?_
  · let y := Over.restrict f b'
    have x := read (w.trans y) _ (hj.over y)
      (fun i => ⟨i.property.1,lt i.val,i.property.2⟩)
    refine Build.congr x ?_
    intro i
    have g := i.property
    have l := g.2.two_le
    simp only [aux_eq,ite_eq_left (show cut (r i.val)<j i.val ∧ (j i.val).Prime from g)]
    rw [ite_eq_right (by omega)]
  refine Build.congr (IntE.lit _ 0) ?_
  intro i
  have h' : ¬ (cut (r i.val)<j i.val ∧ (j i.val).Prime) := i.property
  simp [aux_eq,h']

end ECDLP.Tate.Uniform
