import Review.formal.GroupRAMFrame

/-!
Uniform realization of the entire group controller after receiving the
annihilator. All fields and models use the same program. Its price is
independent of mathematical correctness of the returned box values.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Signed Parameters
variable {ι : Type} {e : Env ι} {r : ι → Problem} {n k : ι → ℕ}
    {x : ∀ i, Peel.Frame (r i).W.Point} {P Q : ∀ i, (r i).W.Point}

theorem Over.characteristic (w : Over Problem.env e r) (a : NatE e k) (s : Poly e.s k)
    (p : InstancePoint e r P) (q : InstancePoint e r Q) :
    AnswerE e (fun i => primePower (r i).F.p (k i)
      (if (r i).F.p ≤ (r i).bound then fun U V => scan U V (r i).F.p else
        Miller.longDigit (r i).W PolynomialField.decode (r i).F.p) (P i) (Q i)) := by
  let low := fun i => (r i).F.p ≤ (r i).bound
  apply Build.branch low (w.bank.p.le w.boundCode)
  · let g := Over.restrict e low
    let h := w.trans g
    have digits := h.bank.scanDigit h.curve h.bank.p (h.boundTime.down fun i => i.property)
    have c := h.bank.component h.curve digits h.bank.p (a.lift g) (g.poly s) (p.over g) (q.over g)
    refine c.congr ?_
    intro i
    dsimp only
    rw [ite_eq_left i.property]
  · let g := Over.restrict e (fun i => ¬low i)
    let h := w.trans g
    have digits := h.bank.longDigit h.curve
    have c := h.bank.component h.curve digits h.bank.p (a.lift g) (g.poly s) (p.over g) (q.over g)
    refine c.congr ?_
    intro i
    dsimp only
    rw [ite_eq_right i.property]

namespace BoxPlan
variable {B : Boxes} (plan : BoxPlan B) (w : Over Problem.env e r)
include plan w

theorem peel (a : FrameE e r x)
    (v : ∀ i, Peel.Valid (r i).F.p (r i).bits (r i).bound (r i).bits (x i)) :
    AnswerE e (fun i => Peel.answer (r i).bound
      (Guarded.residual (r i).bits (B (r i)).queries) (r i).bits (x i)) := by
  let f := fun i => Peel.walk (r i).bound (r i).bits (x i)
  let R := fun i => Guarded.residual (r i).bits (B (r i)).queries
  let out := fun i j => Peel.answer (r i).bound (R i) ((r i).bits-j) (f i j)
  have last (i : ι) :
      Peel.Valid (r i).F.p (r i).bits (r i).bound 0 (f i (r i).bits) := by
    have z := (v i).index le_rfl
    rwa [Nat.sub_self] at z
  have u := a.address w v w.size (fun _ => le_rfl)
  have terminal := plan.residual w u.first u.second u.modulus (fun i => (last i).pos)
    (fun i => (last i).size) (fun i => (last i).away) (fun i => (last i).last)
  have start : AnswerE e (fun i => out i (r i).bits) :=
    terminal.change fun i => by dsimp only [out]; rw [Nat.sub_self]; rfl
  refine Build.reverseSteps w.size w.length.time (fun i j => answerData (out i j)) start ?_ ?_
  · intro κ d l g j le
    exact answer_size ((g.poly w.length).add (g.poly w.length))
      (a:=fun z => out (l z) (j z))
      (fun z => Peel.valid_size (B (r (l z))).queries ((v (l z)).index (le z)))
  · intro κ d l g j hj lt old
    let h := w.trans g
    have rest : AnswerE d (fun z => out (l z) (j z+1)) := old
    have addr := (a.lift g).address h (fun z => v (l z)) hj (fun z => (lt z).le)
    have component := addr.component h (h.size.sub hj) (h.length.down fun _ => Nat.sub_le ..)
    refine (AnswerE.ite _ (addr.scan h).isNone rest (component.merge rest)).change
      (b:=fun z => out (l z) (j z)) ?_
    intro z
    have decr : (r (l z)).bits-j z=(r (l z)).bits-(j z+1)+1 := by have := lt z; omega
    dsimp only [out,f]
    rw [Peel.walk,decr]
    exact Peel.descend ..

theorem controller (a : NatE e n) (pos : ∀ i, 0<n i) (size : ∀ i, n i≤2^(r i).bits)
    (p : InstancePoint e r P) (q : InstancePoint e r Q) :
    AnswerE e (fun i => Guarded.solve (r i).bits (r i).F.p (n i)
      (Miller.longDigit (r i).W PolynomialField.decode (r i).F.p)
      (B (r i)).queries (P i) (Q i)) := by
  obtain ⟨exp,rest⟩ := w.bank.p.strip w.size w.length.time a
  have short := w.length.down (g:=fun i => (strip (r i).F.p (r i).bits (n i)).1)
    fun i => (Strip.bounds ..).1
  have power := w.bank.p.pow exp short
  have head := w.characteristic exp short (w.bank.pointMul w.curve rest p)
    (w.bank.pointMul w.curve rest q)
  have tail := FrameE.make rest (w.bank.pointMul w.curve power p) (w.bank.pointMul w.curve power q)
  have done := plan.peel w tail (by
    intro i
    obtain ⟨_,_,positive,away⟩ := strip_spec (r i).F.prime (pos i) (size i)
    have le := (Strip.bounds (r i).F.p (r i).bits (n i)).2.trans (size i)
    exact ⟨positive,le,away,Or.inl le⟩)
  exact head.merge done

end BoxPlan

theorem BoxPlan.withAnnihilator {B : Boxes} (plan : BoxPlan B)
    (h : NatE Problem.env (fun i => Trace.Dense.schoof i.W i.F.p i.F.q i.bits)) :
    AnswerE Problem.env (fun i => RadixBox.solve i.F.p i.F.q PolynomialField.decode
      (B i) i.P i.Q) := by
  have ok (i : Problem) := Trace.Dense.schoof_correct i.W (PolynomialField.size i.F.c) i.room
  exact plan.controller (Over.refl Problem.env) h (fun i => (ok i).1)
    (fun i => (ok i).2.1) Problem.first Problem.second

end ECDLP.RAM

