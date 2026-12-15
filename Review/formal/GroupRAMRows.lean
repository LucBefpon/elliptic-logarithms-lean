import Review.formal.GroupRAMFind
import Review.formal.GroupRAMProduct
import Review.formal.GroupRAMField
import Review.formal.GroupQuotient

/-!
A uniform family of Gaussian eliminations. The actual linear forms
are implemented by an ordinal read callback. Every column consists of
the value and the coefficient of the distinguished generator.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {A : RingCode ι} {F : ι → Extension}

def RingCode.column (A : RingCode ι) (i : ι) (x : A.R i × A.R i) :=
  Data.pair (A.enc i x.1) (A.enc i x.2)

abbrev ColumnE (e : Env ι) (A : RingCode ι) (x : ∀ i, A.R i × A.R i) :=
  Build e (fun i => A.column i (x i))

theorem RingPlan.columnRoom (P : RingPlan e A) (x : ∀ i, A.R i × A.R i) :
    Poly e.s (fun i => (A.column i (x i)).size) :=
  polyPair (P.room fun i => (x i).1) (P.room fun i => (x i).2)

theorem ColumnE.left {x : ∀ i, A.R i × A.R i} (a : ColumnE e A x) :
    ElemE e A (fun i => (x i).1) := a.fst

theorem ColumnE.right {x : ∀ i, A.R i × A.R i} (a : ColumnE e A x) :
    ElemE e A (fun i => (x i).2) := a.snd

theorem ColumnE.over {x : ∀ i, A.R i × A.R i} (a : ColumnE e A x) (w : Over e d r) :
    ColumnE d (A.atMap r) (fun j => x (r j)) := a.lift w

theorem RingPlan.columns (P : RingPlan e A) {I : ι → Type}
    (v : ∀ i, I i → A.R i) (L : ∀ i, List (I i))
    (vs : SeqE e A.enc (fun i => (L i).map (v i)))
    {h : ∀ i, A.R i} {J : ∀ i, List (A.R i)} (a : ElemE e A h) (b : SeqE e A.enc J) :
    SeqE e A.column (fun i =>
      ((L i).map fun j => (h i * v i j,-v i j)) ++
      (J i).flatMap fun g => (L i).map fun j => (g * v i j,(0 : A.R i))) := by
  have f : SeqE e A.column (fun i =>
      ((L i).map (v i)).map fun t => (h i*t,-t)) := by
    refine vs.map _ ?_
    intro κ d r w x hx
    exact ((P.lift w).mul (a.over w) hx).pair ((P.lift w).neg hx)
  have g : SeqE e A.column (fun i =>
      (J i ×ˢ (L i).map (v i)).map fun t => (t.1*t.2,(0 : A.R i))) := by
    refine (b.product vs).map _ ?_
    intro κ d r w x hx
    exact ((P.lift w).mul hx.fst hx.snd).pair (P.lift w).zero
  refine (f.append g).change fun i => ?_
  rw [map_product _ _ (fun a b => (a*b,(0 : A.R i)))]
  simp only [List.map_map,Function.comp_def]

variable [∀ i, Algebra (F i).K (A.R i)]

structure RowsE (e : Env ι) (F : ι → Extension) (A : RingCode ι)
    [∀ i, Algebra (F i).K (A.R i)]
    (ls : ∀ i, List (A.R i →ₗ[(F i).K] (F i).K)) : Prop where
  bank : BankE e F
  arithmetic : RingPlan e A
  number : NatE e (fun i => (ls i).length)
  length : Poly e.s (fun i => (ls i).length)
  scale : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
    ∀ {s : ∀ j, (F (r j)).K} {x : ∀ j, A.R (r j)},
    FieldE d (F:=fun j => F (r j)) s → ElemE d (A.atMap r) x →
    ElemE d (A.atMap r) (fun j => s j • x j)
  read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
    NatE d k → ∀ valid : ∀ j, k j < (ls (r j)).length,
    ∀ {x : ∀ j, A.R (r j)}, ElemE d (A.atMap r) x →
    FieldE d (F:=fun j => F (r j)) (fun j => ((ls (r j))[k j]'(valid j)) (x j))

namespace RowsE
variable {ls : ∀ i, List (A.R i →ₗ[(F i).K] (F i).K)} (P : RowsE e F A ls)
include P

theorem eliminate (w : Over e d r) {k : κ → ℕ} (u : NatE d k)
    (valid : ∀ j, k j < (ls (r j)).length) {p q : ∀ j, A.R (r j) × A.R (r j)}
    (a : ColumnE d (A.atMap r) p) (b : ColumnE d (A.atMap r) q) :
    ColumnE d (A.atMap r) (fun j => Trace.Gauss.step ((ls (r j))[k j]'(valid j)) (p j) (q j)) := by
  have m := (P.bank.lift w).div (P.read w k u valid b.left) (P.read w k u valid a.left)
  let h := P.arithmetic.lift w
  exact (h.sub b.left (P.scale w m a.left)).pair (h.sub b.right (P.scale w m a.right))

end RowsE
end ECDLP.RAM
