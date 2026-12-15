import Review.formal.GaussRAMPivot

/-!
# Uniform dispatch for tagged unions and variable ranks

All branch code is uniform over its legal inputs. The branch predicate
is computed from the encoded value rather than supplied by a proof.
-/

namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open ECDLP.Gauss.Stack

def tagged (a : α → Data) (b : β → Data) : α ⊕ β → Data
  | .inl x => .pair (.n 0) (a x)
  | .inr y => .pair (.n 1) (b y)

theorem Build.sumCases {A B : ι → Type} (x : ∀ i, A i ⊕ B i)
    (c : ∀ i, A i → Data) (d : ∀ i, B i → Data)
    (v : Build e (fun i => tagged (c i) (d i) (x i))) {y : ι → Data}
    (l : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ a : ∀ j, A (ρ j), (∀ j, x (ρ j) = .inl (a j)) →
        Build f (fun j => c (ρ j) (a j)) → Build f (fun j => y (ρ j)))
    (r : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ b : ∀ j, B (ρ j), (∀ j, x (ρ j) = .inr (b j)) →
        Build f (fun j => d (ρ j) (b j)) → Build f (fun j => y (ρ j))) :
    Build e y := by
  let p := fun i => kind (x i) = 0
  have t : NatE e (fun i => kind (x i)) := v.getFirst.congr fun i => by dsimp only; cases x i <;> rfl
  refine Build.branch p (t.eq (NatE.lit _ 0)) ?_ ?_
  · have hx (i : Subtype p) : ∃ a, x i.val = .inl a := by
      have w : kind (x i.val) = 0 := i.property
      cases z : x i.val with
      | inl a => exact ⟨_,rfl⟩
      | inr b => rw [z] at w; contradiction
    choose a ha using hx
    exact l (Over.restrict e p) a ha ((v.pull Subtype.val).getSecond.congr
      (fun i => by rw [ha]; rfl))
  · have hx (i : {i // ¬p i}) : ∃ b, x i.val = .inr b := by
      have w : kind (x i.val) ≠ 0 := i.property
      cases z : x i.val with
      | inr b => exact ⟨_,rfl⟩
      | inl a => exact False.elim (w (by rw [z]; rfl))
    choose b hb using hx
    exact r (Over.restrict e (fun i => ¬p i)) b hb ((v.pull Subtype.val).getSecond.congr
      (fun i => by rw [hb]; rfl))

theorem Build.rankCases {A : ℕ → Type} (x : ∀ i, A (n i)) (c : ∀ n, A n → Data)
    (g : ∀ n, A n → Data) (v : Build e (fun i => c (n i) (x i)))
    (h : NatE e n) (q : Poly e.s n)
    (zero : ∀ {κ : Type} {f : Env κ}, ∀ y : κ → A 0,
      Build f (fun i => c 0 (y i)) → Build f (fun i => g 0 (y i)))
    (succ : ∀ {κ : Type} {f : Env κ} {m : κ → ℕ}, ∀ y : ∀ i, A (m i+1),
      Build f (fun i => c (m i+1) (y i)) → NatE f m → Poly f.s m →
        Build f (fun i => g (m i+1) (y i))) :
    Build e (fun i => g (n i) (x i)) := by
  have aux {κ : Type} {f : Env κ} {m : κ → ℕ} (y : ∀ i, A (m i))
      (w : Build f (fun i => c (m i) (y i))) (a : NatE f m) (t : Poly f.s m)
      (u : (∀ i, m i = 0) ∨ (∀ i, m i ≠ 0)) : Build f (fun i => g (m i) (y i)) := by
    rcases u with u|u
    · have um : m = fun _ => 0 := funext u
      subst m
      exact zero y w
    · obtain ⟨r,rfl⟩ : ∃ r : κ → ℕ, m = fun i => r i+1 :=
        ⟨fun i => m i-1,funext (fun i => (Nat.sub_add_cancel (Nat.pos_of_ne_zero (u i))).symm)⟩
      exact succ y w (NatE.dropOne a) (t.down (fun _ => Nat.le_succ _))
  refine Build.branch (fun i => n i = 0) (h.eq (NatE.lit e 0)) ?_ ?_
  · have z := Over.restrict e (fun i => n i = 0)
    exact aux _ (v.lift z) (h.lift z) (z.poly q) (.inl (fun i => i.property))
  · have z := Over.restrict e (fun i => n i ≠ 0)
    exact aux _ (v.lift z) (h.lift z) (z.poly q) (.inr (fun i => i.property))

variable {A K R : ι → Type} (w : ∀ i, Encoders (A i) (K i) (R i))

theorem doneE (r : ∀ i, R i) (v : Build e (fun i => (w i).result (r i))) :
    Build e (fun i => (w i).action (.done (r i))) :=
  ((NatE.lit e 1).pair v).pair (NatE.lit e 0)

theorem jumpE (a : ∀ i, A i) (v : Build e (fun i => (w i).active (a i))) :
    Build e (fun i => (w i).action (.jump (a i))) :=
  ((NatE.lit e 0).pair v).pair (NatE.lit e 0)

theorem callE (a : ∀ i, A i) (k : ∀ i, K i) (v : Build e (fun i => (w i).active (a i)))
    (h : Build e (fun i => (w i).stored (k i))) :
    Build e (fun i => (w i).action (.call (a i) (k i))) :=
  ((NatE.lit e 0).pair v).pair (h.pair (NatE.lit e 0))

end ECDLP.RAM
