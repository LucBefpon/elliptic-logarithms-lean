import Review.formal.GroupRAMMerge
import Review.formal.GroupRAMPrefix

/-!
Single-register search over a subexponential range. Even when no
numerical bound on the successful values has been supplied, uniform
space for the callback bounds the retained result of any earlier call.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Signed Parameters

namespace Search
variable {α : Type} {x : α} {f : ℕ → Option α} {n : ℕ}

def scan (rev : Bool) (f : ℕ → Option α) : ℕ → Option α
  | 0 => none
  | k+1 =>
    let old := scan rev f k
    if rev then prefer (f k) (fun _ => old) else prefer old (fun _ => f k)

theorem prefer_some {u v : Option α} (h : prefer u (fun _ => v)=some x) :
    u=some x ∨ v=some x := by
  cases u with
  | none => exact Or.inr h
  | some z => exact Or.inl h

theorem scan_some {rev : Bool} (h : scan rev f n=some x) : ∃ j<n, f j=some x := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    have a : scan rev f n=some x ∨ f n=some x := by
      cases rev
      · exact prefer_some h
      · exact (prefer_some h).symm
    rcases a with u|u
    · obtain ⟨k,hk,q⟩ := ih u
      exact ⟨k,by omega,q⟩
    · exact ⟨n,by omega,u⟩

theorem pair (f : ℕ → Option α) (n : ℕ) :
    scan false f (2*n) =
      scan false (fun i => prefer (f (2*i)) (fun _ => f (2*i+1))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,scan,scan,ih,scan]
    simp only [Bool.false_eq_true,ite_false]
    cases scan false (fun i => prefer (f (2*i)) (fun _ => f (2*i+1))) n <;> rfl

end Search

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {n : ι → ℕ} {x y : ι → Option ℕ}

theorem OptionE.prefer (a : OptionE e x) (b : OptionE e y) :
    OptionE e (fun i => Signed.prefer (x i) (fun _ => y i)) := by
  refine (OptionE.ite (fun i => x i=none) a.isNone b a).change ?_
  intro i
  cases x i <;> rfl

theorem OptionE.scan (rev : Bool) (h : NatE e n) (t : Subexp e.s n)
    (f : ι → ℕ → Option ℕ)
    (test : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → (∀ j, k j<n (r j)) → OptionE d (fun j => f (r j) (k j))) :
    OptionE e (fun i => Search.scan rev (f i) (n i)) := by
  let s := fun i k => Data.n (optionNat (Search.scan rev (f i) k))
  have room : ShortStates e n s := by
    obtain ⟨c,hc⟩ := (test (tab_over h) col (tab_index h) col_lt).size
    have p : Poly e.s (fun i => (e.s.poly.size i)^c) := ⟨c,fun _ => le_rfl⟩
    refine ((poly_pull p row).add (Bound.lit _ 2)).down ?_
    intro j
    dsimp only [s]
    cases eq : Search.scan rev (f (row j)) (col j) with
    | none => exact Nat.le_add_left ..
    | some z =>
      obtain ⟨k,lt,hk⟩ := Search.scan_some eq
      have m : (Data.n (optionNat (f (row j) k))).size ≤ (e.s.poly.size (row j))^c :=
        hc ⟨row j,k,lt.trans (col_lt j)⟩
      rw [hk] at m
      exact m.trans (Nat.le_add_right ..)
  refine Build.fold h t s (OptionE.absent e) room ?_
  have old : OptionE (visit h room) (fun j => Search.scan rev (f j.1) (col j)) :=
    visit_state h room
  have now := test (visit_over h room) col (visit_index h room) col_lt
  cases rev
  · exact old.prefer now
  · exact now.prefer old

theorem OptionE.mapE {f : ι → ℕ → ℕ} (a : OptionE e x)
    (b : NatE e (fun i => f i ((x i).getD 0))) :
    OptionE e (fun i => (x i).map (f i)) := by
  refine (OptionE.ite (fun i => x i=none) a.isNone (OptionE.absent e)
    (OptionE.present b)).change ?_
  intro i
  cases x i <;> rfl

end ECDLP.RAM

