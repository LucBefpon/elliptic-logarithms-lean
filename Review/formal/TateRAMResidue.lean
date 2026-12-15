import Review.formal.TateRAMModular

/-! # Uniform streamed signed CRT, including the rounded global correction -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.SignedCRT ECDLP.Clear Finset
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {n b cut k j : ι → ℕ} {m d : ι → ℕ → ℤ} {p : ι → ℤ}

namespace StreamE
variable (h : StreamE e n m) (values : StreamE e n d)
    (pos : ∀ i j, j<n i → 0<m i j)
include h values pos

theorem digits : StreamE e n (fun i => digit (m i) (d i) (n i)) := by
  refine ⟨h.len,h.time,?_⟩
  intro κ f r w j hj lt
  have u := h.read w j hj lt
  have b := (h.lift w).cofactor u (fun i => pos _ _ (lt i)) hj
  exact ((values.read w j hj lt).mul (b.gcdA u)).mod u

theorem correction :
    IntE e (fun i => SignedCRT.correction (m i) (d i) (n i)) := by
  have v := h.digits values pos
  have t : IntE e (fun i => SignedCRT.scale (n i)) :=
    (IntE.lit e 32).mul ((IntE.natCast h.len).add (IntE.lit e 1))
  have c : StreamE e n (fun i => fixedPoint (m i) (d i) (n i)) := by
    refine ⟨h.len,h.time,?_⟩
    intro κ f r w j hj lt
    exact ((t.over w).mul (v.read w j hj lt)).div (h.read w j hj lt)
  let l := IntE.lit e 2
  exact ((l.mul c.sum).add t).div (l.mul t)

theorem residue (v : IntE e p) (hv : ∀ i, 0<p i) :
    IntE e (fun i => SignedCRT.residue (p i) (m i) (d i) (n i)) := by
  have b := h.digits values pos
  have c : StreamE e n (fun i j => digit (m i) (d i) (n i) j *
      cofMod (p i) (m i) (n i) j % p i) := by
    refine ⟨h.len,h.time,?_⟩
    intro κ f r w j hj lt
    have x := v.over w
    exact ((b.read w j hj lt).mul ((h.lift w).cofactor x (fun i => hv (r i)) hj)).mod x
  exact (c.sum.sub ((h.correction values pos).mul (h.prod v hv))).mod v
end StreamE

theorem spanE (c : NatE e cut) (z : NatE e b) :
    NatE e (fun i => SignedCRT.span (cut i) (b i)) :=
  let t := ((c.add z).add (NatE.lit e 4)).pow (NatE.lit e 2) (Bound.lit _ 2)
  ((NatE.lit e 2).mul ((NatE.lit e 8).mul t)).add (NatE.lit e 1)

theorem spanTime (c : Subexp e.s cut) (z : Subexp e.s b) :
    Subexp e.s (fun i => SignedCRT.span (cut i) (b i)) :=
  let t := ((c.add z).add (Bound.lit _ 4)).pow 2
  ((Bound.lit _ 2).mul ((Bound.lit _ 8).mul t)).add (Bound.lit _ 1)

theorem auxE (c : NatE e cut) (a : NatE e j) (t : Subexp e.s j) :
    IntE e (fun i => aux (cut i) (j i)) :=
  (IntE.ite _ ((c.lt a).andTest (a.prime t)) (IntE.natCast a) (IntE.lit e 1)).congr
    (fun i => by rw [aux_eq]; split <;> simp)

theorem auxStream (c : NatE e cut) (a : NatE e n) (t : Subexp e.s n) :
    StreamE e n (fun i => aux (cut i)) :=
  ⟨a,t,fun w _ hj lt => auxE (c.over w) hj ((w.subexp t).down (fun i => (lt i).le))⟩

end ECDLP.Tate.Uniform
