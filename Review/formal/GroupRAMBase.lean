import Review.formal.GroupRAMBlock
import Review.formal.GroupRAMBinary
import Review.formal.GroupRAMPack
import Review.formal.GroupWorkResidue

/-! Polynomial field descriptions and all ring-valued primitives. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Trace Parameters

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {F : ι → Extension} {x y : ∀ i, (F i).K}

theorem FieldE.get (h : FieldE e (F:=F) x) (a : ∀ i, Fin (F i).degree)
    (idx : NatE e (fun i => (a i).val)) :
    NatE e (fun i => ((x i).get (a i)).val) :=
  Build.lookup (F:=fun i j => .n ((x i).get j).val) h a idx

theorem FieldE.change (h : FieldE e (F:=F) x) (eq : ∀ i, x i=y i) : FieldE e y :=
  funext eq ▸ h

theorem FieldE.over (h : FieldE e (F:=F) x) (w : Over e d r) :
    FieldE d (F:=fun j => F (r j)) (fun j => x (r j)) := h.lift w

theorem FieldE.ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : FieldE e (F:=F) x) (b : FieldE e y) :
    FieldE e (F:=F) (fun i => if p i then x i else y i) :=
  (Build.ite p h a b).congr fun i => by by_cases v : p i <;> simp [v]

abbrev residues (F : ι → Extension) : RingCode ι :=
  ⟨fun i => ZMod (F i).p,fun _ => inferInstance,fun _ x => .n x.val⟩

abbrev vectors (F : ι → Extension) :=
  (residues F).block (n:=fun i => (F i).n) (fun i => (F i).c)

namespace BankE
variable (B : BankE e F)
include B

theorem lift (w : Over e d r) : BankE d (fun j => F (r j)) :=
  ⟨B.p.lift w,B.degree.lift w,w.poly B.length,B.relation.lift w⟩

theorem q : NatE e (fun i => (F i).q) := B.p.pow B.degree B.length

theorem coeff (a : ∀ i, Fin (F i).degree) (idx : NatE e (fun i => (a i).val)) :
    NatE e (fun i => (F i).c[(a i).val].val) :=
  Build.lookup (F:=fun i j => .n (F i).c[j.val].val) B.relation a idx

theorem base : RingPlan e (residues F) := by
  constructor
  · intro κ d r w x
    exact ((w.poly B.p.width).add (Bound.lit _ 1)).down fun _ =>
      Nat.succ_le_succ (bits_monotone (ZMod.val_lt _).le)
  · exact (NatE.lit e 0).congr (v:=fun i => (0 : ZMod (F i).p).val)
      fun _ => ZMod.val_zero.symm
  · exact ((NatE.lit e 1).mod B.p).congr (v:=fun i => (1 : ZMod (F i).p).val)
      fun i => (Work.Residue.ring_bound (F i).p).one.1
  · intro κ d r w x y a b
    have u : NatE d (fun j => (x j).val) := a
    have v : NatE d (fun j => (y j).val) := b
    exact ((u.add v).mod (B.p.lift w)).congr (v:=fun j => (x j+y j).val)
      fun _ => (ZMod.val_add ..).symm
  · intro κ d r w x a
    have u : NatE d (fun j => (x j).val) := a
    have p : NatE d (fun j => (F (r j)).p) := B.p.lift w
    exact ((p.sub u).mod p).congr (v:=fun j => (-x j).val)
      fun j => ((Work.Residue.ring_bound _).neg (x j)).1
  · intro κ d r w x y a b
    have u : NatE d (fun j => (x j).val) := a
    have v : NatE d (fun j => (y j).val) := b
    exact ((u.mul v).mod (B.p.lift w)).congr (v:=fun j => (x j*y j).val)
      fun _ => (ZMod.val_mul ..).symm

theorem tower : BlockPlan e (residues F) (n:=fun i => (F i).n) (fun i => (F i).c) :=
  ⟨B.base,B.degree,B.length,B.relation⟩

theorem ring : RingPlan e (vectors F) := B.tower.ring

theorem room (x : ∀ i, (F i).K) : Poly e.s (fun i => (Extension.value (x i)).size) :=
  B.ring.room x

theorem zero : FieldE e (F:=F) (fun _ => 0) := B.ring.zero

theorem one : FieldE e (F:=F) (fun _ => 1) := B.ring.one

theorem add (a : FieldE e (F:=F) x) (b : FieldE e y) :
    FieldE e (F:=F) (fun i => x i + y i) := B.ring.add a b

theorem sub (a : FieldE e (F:=F) x) (b : FieldE e y) :
    FieldE e (F:=F) (fun i => x i - y i) := B.ring.sub a b

theorem mul (a : FieldE e (F:=F) x) (b : FieldE e y) :
    FieldE e (F:=F) (fun i => x i * y i) := B.ring.mul a b

theorem neg (a : FieldE e (F:=F) x) :
    FieldE e (F:=F) (fun i => -x i) := B.ring.neg a

theorem pow {n : ι → ℕ} (a : FieldE e (F:=F) x) (h : NatE e n) :
    FieldE e (F:=F) (fun i => x i ^ n i) := B.ring.pow a h

theorem natCast {n : ι → ℕ} (h : NatE e n) :
    FieldE e (F:=F) (fun i => ↑(n i)) := B.ring.natCast h

theorem intCast {n : ι → ℤ} (h : IntE e n) :
    FieldE e (F:=F) (fun i => ↑(n i)) := B.ring.intCast h

theorem shift (a : FieldE e (F:=F) x) : FieldE e (F:=F) (fun i => (x i).shift) :=
  B.tower.shift a

theorem smul {a : ∀ i, ZMod (F i).p} (h : NatE e (fun i => (a i).val))
    (u : FieldE e (F:=F) x) : FieldE e (F:=F) (fun i => a i • x i) :=
  by
    refine B.tower.ofGet (fun i => a i • x i) ?_
    intro κ d r w j hj
    have v := (u.over w).get j hj
    have t : NatE d (fun b => (a (r b)).val) := h.lift w
    refine ((t.mul v).mod (B.p.lift w)).congr
      (v:=fun b => ((a (r b) • x (r b)).get (j b)).val) ?_
    intro b
    rw [Block.get_smul,smul_eq_mul,ZMod.val_mul]

theorem fold {n : ι → ℕ} (h : NatE e n) (t : Subexp e.s n)
    (u : ∀ i, ℕ → (F i).K) (z : FieldE e (F:=F) (fun i => u i 0))
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → (∀ j, k j < n (r j)) →
      FieldE d (F:=fun j => F (r j)) (fun j => u (r j) (k j)) →
      FieldE d (F:=fun j => F (r j)) (fun j => u (r j) (k j+1))) :
    FieldE e (F:=F) (fun i => u i (n i)) := B.ring.fold h t u z step

end BankE
end ECDLP.RAM

