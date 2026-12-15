import Review.formal.GroupRAMKummer

/-!
The recursive polynomial specification is realized by updating adjacent
pairs once per digit. The transitions at prefix zero are identities in
the ring, including in characteristic two.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction.Trace WeierstrassCurve

namespace Adjacent
variable {R : Type} [CommRing R]

theorem even (W : Affine R) (x : R) (j : ℕ) :
    Ladder.pair W x (2*j) = Ladder.dbl W (Ladder.pair W x j) := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j
    ext k
    fin_cases k <;> simp [Ladder.pair_zero,Ladder.dbl,kum,sym]
  · exact Ladder.pair_even W x h

theorem odd (W : Affine R) (x : R) (j : ℕ) :
    Ladder.pair W x (2*j+1) =
      Ladder.next W x (Ladder.pair W x (j+1)) (Ladder.pair W x j) := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j
    ext k
    fin_cases k <;> simp [Ladder.pair_zero,Ladder.pair_one,Ladder.next,kum,sym,two_mul]
  · exact Ladder.pair_odd W x h

theorem step (W : Affine R) (x : R) (m : ℕ) :
    let u := Ladder.pair W x (m/2)
    let v := Ladder.pair W x (m/2+1)
    let t := Ladder.next W x v u
    (if m%2=0 then Ladder.dbl W u else t) = Ladder.pair W x m ∧
    (if m%2=0 then t else Ladder.dbl W v) = Ladder.pair W x (m+1) := by
  dsimp only
  by_cases h : m%2=0
  · have e : 2*(m/2)=m := by omega
    simp only [h,ite_true,← even,← odd,e,and_self]
  · have e : 2*(m/2)+1=m := by omega
    have f : 2*(m/2+1)=m+1 := by omega
    simp only [h,ite_false,← even,← odd,e,f,and_self]

end Adjacent

variable {ι : Type} {e : Env ι} {A : RingCode ι} {W : ∀ i, Affine (A.R i)}
    {x : ∀ i, A.R i} {n : ι → ℕ}

theorem RingPlan.ladder (P : RingPlan e A) (w : ModelE e A W) (a : ElemE e A x)
    (h : NatE e n) : Pair2E e A (fun i => Ladder.pair (W i) (x i) (n i)) := by
  let p := fun i m => Ladder.pair (W i) (x i) m
  let s := fun i (_ : ℕ) m =>
    Data.pair (A.pair2 i (p i m)) (A.pair2 i (p i (m+1)))
  have y : Build e (fun i => s i (Parameters.bits (n i)) (n i)) := by
    refine Build.binaryChain h s ?_ ?_ ?_
    · refine ((P.one.pair P.zero).pair (a.pair P.one)).congr ?_
      intro i
      simp only [s,p,Nat.zero_add,Ladder.pair_zero,Ladder.pair_one]
      rfl
    · intro κ d r v k m _ _
      let Q := P.lift v
      exact polyPair (Q.pairSpace (fun j => p (r j) (m j)))
        (Q.pairSpace (fun j => p (r j) (m j+1)))
    · intro κ d r v k m _ hm _ _ old
      let Q := P.lift v
      have u : Pair2E d (A.atMap r) (fun j => p (r j) (m j/2)) := old.fst
      have t : Pair2E d (A.atMap r) (fun j => p (r j) (m j/2+1)) := old.snd
      have y := Q.neighbor (w.lift v) (a.over v) t u
      have test := (hm.mod (NatE.lit _ 2)).eq (NatE.lit _ 0)
      have f := Pair2E.ite _ test (Q.double (w.lift v) u) y
      have g := Pair2E.ite _ test y (Q.double (w.lift v) t)
      refine (f.pair g).congr fun j => ?_
      have u := Adjacent.step (W (r j)) (x (r j)) (m j)
      dsimp only [s,p]
      rw [u.1,u.2]
      rfl
  exact y.fst

end ECDLP.RAM
