import Review.formal.GroupRAMTower

/-!
Direct ring arithmetic for the finite Kummer ladder. This includes
the integral b-invariants of a general Weierstrass equation.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {A : RingCode ι} {W : ∀ i, Affine (A.R i)} {x : ∀ i, A.R i}
  {u v : ∀ i, Fin 2 → A.R i} {z : ∀ i, Fin 3 → A.R i}

def RingCode.pair2 (A : RingCode ι) (i : ι) (p : Fin 2 → A.R i) :=
  Data.pair (A.enc i (p 0)) (A.enc i (p 1))

abbrev Pair2E (e : Env ι) (A : RingCode ι) (u : ∀ i, Fin 2 → A.R i) :=
  Build e (fun i => A.pair2 i (u i))

theorem Pair2E.left (a : Pair2E e A u) : ElemE e A (fun i => u i 0) := a.fst
theorem Pair2E.right (a : Pair2E e A u) : ElemE e A (fun i => u i 1) := a.snd

theorem Pair2E.ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (a : Pair2E e A u) (b : Pair2E e A v) :
    Pair2E e A (fun i => if p i then u i else v i) :=
  (Build.ite p h a b).congr fun i => by by_cases c : p i <;> simp [c]

structure TripleE (e : Env ι) (A : RingCode ι) (z : ∀ i, Fin 3 → A.R i) : Prop where
  lo : ElemE e A (fun i => z i 0)
  mid : ElemE e A (fun i => z i 1)
  hi : ElemE e A (fun i => z i 2)

namespace RingPlan
variable (P : RingPlan e A)
include P

theorem pairSpace (u : ∀ i, Fin 2 → A.R i) :
    Poly e.s (fun i => (A.pair2 i (u i)).size) :=
  polyPair (P.room fun i => u i 0) (P.room fun i => u i 1)

theorem b₂ (w : ModelE e A W) : ElemE e A (fun i => (W i).b₂) :=
  P.add (P.pow w.a₁ (NatE.lit _ 2)) (P.mul P.four w.a₂)

theorem b₄ (w : ModelE e A W) : ElemE e A (fun i => (W i).b₄) :=
  P.add (P.mul P.two w.a₄) (P.mul w.a₁ w.a₃)

theorem b₆ (w : ModelE e A W) : ElemE e A (fun i => (W i).b₆) :=
  P.add (P.pow w.a₃ (NatE.lit _ 2)) (P.mul P.four w.a₆)

theorem b₈ (w : ModelE e A W) : ElemE e A (fun i => (W i).b₈) :=
  P.sub (P.add (P.sub (P.add (P.mul (P.pow w.a₁ (NatE.lit _ 2)) w.a₆)
    (P.mul (P.mul P.four w.a₂) w.a₆)) (P.mul (P.mul w.a₁ w.a₃) w.a₄))
    (P.mul w.a₂ (P.pow w.a₃ (NatE.lit _ 2)))) (P.pow w.a₄ (NatE.lit _ 2))

theorem symmetric (a : Pair2E e A u) (b : Pair2E e A v) :
    TripleE e A (fun i => sym (u i) (v i)) :=
  ⟨P.mul a.left b.left,P.add (P.mul a.left b.right) (P.mul a.right b.left),P.mul a.right b.right⟩

theorem kummer (w : ModelE e A W) (t : TripleE e A z) :
    TripleE e A (fun i => kum (W i) (z i)) := by
  have a := P.mul t.lo t.hi
  have b := P.mul t.mid t.hi
  have c := P.mul t.hi t.hi
  exact ⟨P.sub (P.sub (P.sub (P.mul t.lo t.lo) (P.mul (P.b₄ w) a))
      (P.mul (P.b₆ w) b)) (P.mul (P.b₈ w) c),
    P.add (P.add (P.add (P.mul P.two (P.mul t.mid t.lo)) (P.mul (P.b₂ w) a))
      (P.mul (P.b₄ w) b)) (P.mul (P.b₆ w) c),
    P.sub (P.mul t.mid t.mid) (P.mul P.four a)⟩

theorem double (w : ModelE e A W) (a : Pair2E e A u) :
    Pair2E e A (fun i => Ladder.dbl (W i) (u i)) := by
  have z := P.kummer w (P.symmetric a a)
  exact z.lo.pair z.mid

theorem neighbor (w : ModelE e A W) (c : ElemE e A x) (a : Pair2E e A u) (b : Pair2E e A v) :
    Pair2E e A (fun i => Ladder.next (W i) (x i) (u i) (v i)) := by
  have z := P.kummer w (P.symmetric a b)
  exact (P.sub z.mid (P.mul z.hi c)).pair z.hi

end RingPlan
end ECDLP.RAM
