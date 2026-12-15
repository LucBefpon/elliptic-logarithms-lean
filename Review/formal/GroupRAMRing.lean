import Review.formal.RAMTable
import Review.formal.RAMInt
import Review.formal.GroupBlockRing

/-!
A represented family of commutative rings. Uniform realizations of
the ring operations survive restriction, extension of the input, and
passage to a power basis of polynomial degree. This file gives the
interfaces and the ordinary one-register loop rule.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace

structure RingCode (ι : Type) where
  R : ι → Type
  ring : ∀ i, CommRing (R i)
  enc : ∀ i, R i → Data

attribute [instance] RingCode.ring

variable {ι κ μ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}

abbrev RingCode.atMap (A : RingCode ι) (r : κ → ι) : RingCode κ :=
  ⟨fun j => A.R (r j),fun j => A.ring (r j),fun j => A.enc (r j)⟩

abbrev ElemE (e : Env ι) (A : RingCode ι) (x : ∀ i, A.R i) :=
  Build e (fun i => A.enc i (x i))

variable {A : RingCode ι} {x y : ∀ i, A.R i}

theorem ElemE.change (h : ElemE e A x) (eq : ∀ i, x i=y i) : ElemE e A y :=
  funext eq ▸ h

theorem ElemE.over (h : ElemE e A x) (w : Over e d r) :
    ElemE d (A.atMap r) (fun j => x (r j)) := h.lift w

theorem ElemE.ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : ElemE e A x) (b : ElemE e A y) :
    ElemE e A (fun i => if p i then x i else y i) :=
  (Build.ite p h a b).congr fun i => by by_cases a : p i <;> simp [a]

structure RingPlan (e : Env ι) (A : RingCode ι) : Prop where
  sizes : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ x : ∀ j, A.R (r j), Poly d.s (fun j => (A.enc (r j) (x j)).size)
  zero : ElemE e A (fun _ => 0)
  one : ElemE e A (fun _ => 1)
  plus : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ {x y : ∀ j, A.R (r j)}, ElemE d (A.atMap r) x → ElemE d (A.atMap r) y →
      ElemE d (A.atMap r) (fun j => x j+y j)
  negative : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ {x : ∀ j, A.R (r j)}, ElemE d (A.atMap r) x →
      ElemE d (A.atMap r) (fun j => -x j)
  times : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ {x y : ∀ j, A.R (r j)}, ElemE d (A.atMap r) x → ElemE d (A.atMap r) y →
      ElemE d (A.atMap r) (fun j => x j*y j)

namespace RingPlan
variable (P : RingPlan e A)
include P

theorem lift (w : Over e d r) : RingPlan d (A.atMap r) where
  sizes v := P.sizes (w.trans v)
  zero := P.zero.over w
  one := P.one.over w
  plus v := P.plus (w.trans v)
  negative v := P.negative (w.trans v)
  times v := P.times (w.trans v)

theorem room (x : ∀ i, A.R i) : Poly e.s (fun i => (A.enc i (x i)).size) :=
  P.sizes (Over.refl e) x

theorem add (a : ElemE e A x) (b : ElemE e A y) :
    ElemE e A (fun i => x i+y i) := P.plus (Over.refl e) a b

theorem neg (a : ElemE e A x) : ElemE e A (fun i => -x i) :=
  P.negative (Over.refl e) a

theorem sub (a : ElemE e A x) (b : ElemE e A y) :
    ElemE e A (fun i => x i-y i) :=
  (P.add a (P.neg b)).change fun _ => (sub_eq_add_neg ..).symm

theorem mul (a : ElemE e A x) (b : ElemE e A y) :
    ElemE e A (fun i => x i*y i) := P.times (Over.refl e) a b

theorem fold {n : ι → ℕ} (h : NatE e n) (t : Subexp e.s n)
    (u : ∀ i, ℕ → A.R i) (z : ElemE e A (fun i => u i 0))
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι} (_w : Over e d r) (k : κ → ℕ),
      NatE d k → (∀ j, k j < n (r j)) →
      ElemE d (A.atMap r) (fun j => u (r j) (k j)) →
      ElemE d (A.atMap r) (fun j => u (r j) (k j+1))) :
    ElemE e A (fun i => u i (n i)) := by
  let x := fun i k => A.enc i (u i k)
  have size : ShortStates e n x :=
    P.sizes (Over.pull e (row (n:=n))) (fun j => u (row j) (col j))
  exact Build.fold h t x z size
    (step (visit_over h size) col (visit_index h size) col_lt (visit_state h size))

end RingPlan

variable {n : ι → ℕ} {c : ∀ i, Vector (A.R i) (n i+1)}

abbrev RingCode.block (A : RingCode ι) {n : ι → ℕ}
    (c : ∀ i, Vector (A.R i) (n i+1)) : RingCode ι :=
  ⟨fun i => Block (c i),fun _ => inferInstance, fun i x =>
    table (fun j : Fin (n i+1) => A.enc i (x.get j))⟩

structure BlockPlan (e : Env ι) (A : RingCode ι) {n : ι → ℕ}
    (c : ∀ i, Vector (A.R i) (n i+1)) : Prop where
  base : RingPlan e A
  degree : NatE e (fun i => n i+1)
  length : Poly e.s (fun i => n i+1)
  relation : Build e (fun i => table (fun j : Fin (n i+1) => A.enc i (c i)[j.val]))

namespace BlockPlan
variable (B : BlockPlan e A c)
include B

theorem lift (w : Over e d r) :
    BlockPlan d (A.atMap r) (n:=fun j => n (r j)) (fun j => c (r j)) :=
  ⟨B.base.lift w,B.degree.lift w,w.poly B.length,B.relation.lift w⟩

theorem room (x : ∀ i, Block (c i)) :
    Poly e.s (fun i => ((A.block c).enc i (x i)).size) :=
  poly_table (F:=fun i j => A.enc i ((x i).get j)) B.length
    (B.base.sizes (Over.pull e (row (n:=fun i => n i+1))) (fun j => (x j.1).get j.2))

theorem coeff (a : ∀ i, Fin (n i+1)) (h : NatE e (fun i => (a i).val)) :
    ElemE e A (fun i => (c i)[(a i).val]) := B.relation.lookup a h

omit B in
theorem get {x : ∀ i, Block (c i)} (v : ElemE e (A.block c) x)
    (a : ∀ i, Fin (n i+1)) (h : NatE e (fun i => (a i).val)) :
    ElemE e A (fun i => (x i).get (a i)) :=
  Build.lookup (F:=fun i j => A.enc i ((x i).get j)) v a h

theorem ofGet (x : ∀ i, Block (c i))
    (read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ a : ∀ j, Fin (n (r j)+1), NatE d (fun j => (a j).val) →
      ElemE d (A.atMap r) (fun j => (x (r j)).get (a j))) :
    ElemE e (A.block c) x :=
  Build.tabulate B.degree B.length (fun i j => A.enc i ((x i).get j))
    (read (tab_over B.degree) Sigma.snd (tab_index B.degree))

end BlockPlan
end ECDLP.RAM

