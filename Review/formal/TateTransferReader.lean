import Review.formal.TateTransferResidue
import Review.formal.TateCRTScans

/-!
# Guarded calls to the auxiliary residue oracle
A trial-division program tests before dispatch. Only an eligible prime
can enter the field evaluator, and the residue returned is a field
representative below the prime.
-/
namespace ECDLP.Tate.Schedule.Transfer
set_option autoImplicit false
open ECDLP.Clear ECDLP.SignedCRT
open Integer (fan)
noncomputable section
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (p : Plan I) (enum : Enumeration I) (L : BasisLift R p.n)
    (W : WeierstrassCurve.Affine R) (d : Curve.Data I R)
    (sym : ∀ i j, d.cp i j=d.cp j i) (box : BoxFeeds I p.cut p.bits)

structure Answer where
  val : Int
  time : Nat → Nat
  space : Nat → Nat

def reject : Answer := ⟨0,fun _ => 1,fun _ => 1⟩

def accept (e : p.Prime) (j : Nat) : Answer :=
  let a := query p enum L W d sym box e j
  ⟨a.run.val,fun t => a.code.elapsed t,fun s => a.code.peak s⟩

def prepend (g : Integer.Program) (a : Answer) : Answer :=
  ⟨a.val,fun t => g.elapsed 1+2+a.time t,fun s => g.peak 1+4+a.space s⟩

omit [DecidableEq I] in
theorem good {q : Nat} (h : q<p.scans)
    (g : (Integer.modulus (p:=0) p.cut h).code.run≠1) :
    p.cut<q ∧ q.Prime := by
  rw [(Integer.modulus (p:=0) p.cut h).exact,aux_eq] at g
  split at g
  · assumption
  simp at g

def read (j q : Nat) : Answer :=
  if h : q<p.scans then
    let g := (Integer.modulus (p:=0) p.cut h).code
    prepend g (if u : g.run=1 then reject
      else accept p enum L W d sym box ⟨q,(good p h u).1,h,(good p h u).2⟩ j)
  else reject

theorem read_eq (j q : Nat) :
    (read p enum L W d sym box j q).val=Entry.residueAt (values p L W d sym box) j q := by
  unfold read Entry.residueAt
  split
  · rename_i h
    dsimp only [prepend]
    split
    · rename_i u
      rw [(Integer.modulus (p:=0) p.cut h).exact,aux_eq] at u
      have bad : ¬(p.cut<q ∧ q<span p.cut p.bits ∧ q.Prime) := by
        rintro ⟨a,_,b⟩
        rw [ite_eq_left (And.intro a b)] at u
        have := b.two_le
        omega
      rw [dite_eq_right bad]
      rfl
    · rename_i u
      obtain ⟨a,b⟩ := good p h u
      rw [dite_eq_left (show p.cut<q ∧ q<span p.cut p.bits ∧ q.Prime from ⟨a,h,b⟩)]
      let : Fact q.Prime := ⟨b⟩
      change (↑(query p enum L W d sym box ⟨q,a,h,b⟩ j).run.val:Int)=_
      rw [query_eq]
  rename_i h
  rw [dite_eq_right (fun e => h e.2.1)]
  rfl

theorem read_small (j q : Nat) (h : q<p.scans) :
    (read p enum L W d sym box j q).val.natAbs≤p.scans := by
  rw [read_eq,Entry.residueAt]
  split
  · rename_i e
    let u : p.Prime := ⟨q,e.1,e.2.1,e.2.2⟩
    let : Fact q.Prime := ⟨e.2.2⟩
    have t := ZMod.val_lt (Interpolation.recover j (values p L W d sym box u))
    exact t.le.trans h.le
  simp

end
end ECDLP.Tate.Schedule.Transfer
