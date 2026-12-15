import Review.formal.RAMSum

/-!
# Length of a packed list from a computable upper bound
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}

theorem ListE.length {l : ι → List Data} (a : ListE e l) (h : NatE e n)
    (b : Subexp e.s n) (p : ∀ i, (l i).length ≤ n i) :
    NatE e (fun i => (l i).length) := by
  let z := fun i k => min k (l i).length
  let x := fun i k => Data.pair (.n (z i k)) (pack ((l i).drop k))
  have r : ShortStates e n x := by
    have q : Poly (scaleAt e.s (row (n:=n))) (fun j => z (row j) (col j)) :=
      (poly_pull a.length_poly row).down (fun _ => min_le_right _ _)
    refine ((((poly_bits q).add (Bound.lit _ 1)).add
      (poly_pull a.size row)).add (Bound.lit _ 1)).down ?_
    intro j
    exact Nat.add_le_add_right (Nat.add_le_add_left (pack_drop _ _) _) _
  have seed : Build e (fun i => x i 0) :=
    ((NatE.lit e 0).pair a).congr fun _ => by simp [x,z]
  have u : NatE (current r) (fun j => z (row j) (col j)) := (current_state r).fst
  have v : ListE (current r) (fun j => (l (row j)).drop (col j)) := (current_state r).snd
  have k : NatE (current r) (fun j => z (row j) (col j+1)) := by
    apply (u.add (BoolE.not v.isEmpty)).congr
    intro j
    have m : ((l (row j)).drop (col j)).isEmpty = true ↔ (l (row j)).length ≤ col j := by
      rw [List.isEmpty_iff_length_eq_zero,List.length_drop,Nat.sub_eq_zero_iff_le]
    unfold z
    by_cases y : (l (row j)).length ≤ col j
    · simp only [m.mpr y,Bool.not_true,Bool.toNat_false];omega
    · simp only [Bool.eq_false_iff.mpr (mt m.mp y),Bool.not_false,Bool.toNat_true];omega
  have step : Build (current r) (fun j => x (row j) (col j+1)) :=
    (k.pair v.tail).congr fun _ => by simp only [x,List.tail_drop]
  have w : NatE e (fun i => z i (n i)) := (Build.loop h b x seed r step).fst
  exact w.congr fun i => min_eq_right (p i)

end ECDLP.RAM

