import Review.formal.GroupRAMRing

/-!
Binary chains under the uniform RAM semantics. The state can depend on
both the number of bits already processed and the represented prefix.
Only the prefix and the current state need to be kept.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth Parameters

variable {ι : Type} {e : Env ι} {n : ι → ℕ}

def headBits (n j : ℕ) : ℕ := n / 2^(bits n-j)

theorem headBits_le (n j : ℕ) : headBits n j ≤ n := Nat.div_le_self ..

theorem headBits_start (n : ℕ) : headBits n 0=0 := Nat.div_eq_of_lt (floor n)

theorem headBits_end (n : ℕ) : headBits n (bits n)=n := by simp [headBits]

theorem headBits_step {n j : ℕ} (h : j<bits n) :
    headBits n (j+1) / 2 = headBits n j := by
  rw [headBits,Nat.div_div_eq_div_mul,← Nat.pow_succ,
    show (bits n-(j+1)).succ=bits n-j by omega]
  rfl

theorem NatE.headBits {k : ι → ℕ} (h : NatE e n) (v : NatE e k) :
    NatE e (fun i => RAM.headBits (n i) (k i)) :=
  h.div ((NatE.lit e 2).pow (h.bitLength.sub v)
    (h.width.down fun _ => Nat.sub_le ..))

theorem Build.binaryChain (h : NatE e n) (s : ι → ℕ → ℕ → Data)
    (z : Build e (fun i => s i 0 0))
    (room : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ k m : κ → ℕ, (∀ j, k j < bits (n (r j))) → (∀ j, m j ≤ n (r j)) →
      Poly d.s (fun j => (s (r j) (k j) (m j)).size))
    (step : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ k m : κ → ℕ, NatE d k → NatE d m →
      (∀ j, k j < bits (n (r j))) → (∀ j, m j ≤ n (r j)) →
      Build d (fun j => s (r j) (k j) (m j/2)) →
      Build d (fun j => s (r j) (k j+1) (m j))) :
    Build e (fun i => s i (bits (n i)) (n i)) := by
  let b := fun i => bits (n i)
  let x := fun i k => s i k (headBits (n i) k)
  have size : ShortStates e b x :=
    room (Over.pull e (row (n:=b))) col (fun j => headBits (n j.1) (col j))
      col_lt (fun _ => headBits_le ..)
  have start : Build e (fun i => x i 0) := z.congr fun _ => by simp [x,headBits_start]
  refine (Build.fold h.bitLength h.width.time x start size ?_).congr ?_
  · let w := visit_over h.bitLength size
    have cur := visit_index h.bitLength size
    have now : NatE (visit h.bitLength size) (fun j => headBits (n j.1) (col j+1)) :=
      NatE.headBits (h.lift w) (cur.add (NatE.lit _ 1))
    exact step w col _ cur now col_lt (fun _ => headBits_le ..)
      ((visit_state h.bitLength size).congr fun j => by
        dsimp only [x]
        rw [headBits_step (col_lt j)])
  · intro i
    simp only [x,headBits_end]

namespace RingPlan
variable {A : RingCode ι} (P : RingPlan e A) {x : ∀ i, A.R i}
include P

theorem pow (a : ElemE e A x) (h : NatE e n) :
    ElemE e A (fun i => x i ^ n i) := by
  refine Build.binaryChain h (fun i _ m => A.enc i (x i ^ m)) ?_ ?_ ?_
  · exact P.one.congr fun _ => by rw [pow_zero]
  · intro κ d r w k m _ _
    exact P.sizes w _
  · intro κ d r w k m _ hm _ _ prev
    have u : ElemE d (A.atMap r) (fun j => x (r j)^(m j/2)) := prev
    have t := P.times w u u
    refine (ElemE.ite (fun j => m j%2=0) ((hm.mod (NatE.lit _ 2)).eq (NatE.lit _ 0))
      t (P.times w t (a.over w))).congr ?_
    intro j
    apply congrArg (A.enc (r j))
    simp only [← pow_add,← pow_succ]
    split <;> congr 1 <;> omega

theorem natCast (h : NatE e n) :
    ElemE e A (fun i => ↑(n i)) := by
  refine Build.binaryChain h (fun i _ m => A.enc i (m:A.R i)) ?_ ?_ ?_
  · exact P.zero.congr fun _ => by rw [Nat.cast_zero]
  · intro κ d r w k m _ _
    exact P.sizes w _
  · intro κ d r w k m _ hm _ _ prev
    have u : ElemE d (A.atMap r) (fun j => ↑(m j/2)) := prev
    have t := P.plus w u u
    refine (ElemE.ite (fun j => m j%2=0) ((hm.mod (NatE.lit _ 2)).eq (NatE.lit _ 0))
      t (P.plus w t (P.one.over w))).congr ?_
    intro j
    apply congrArg (A.enc (r j))
    simp only [← Nat.cast_add,← Nat.cast_succ]
    split <;> congr 1 <;> omega

theorem intCast {z : ι → ℤ} (h : IntE e z) : ElemE e A (fun i => ↑(z i)) := by
  refine (P.sub (P.natCast h.toNat) (P.natCast h.negNat)).change ?_
  intro i
  have a : (z i).toNat - ((-z i).toNat:ℤ) = z i := by omega
  exact_mod_cast congrArg (Int.cast (R:=A.R i)) a

end RingPlan
end ECDLP.RAM

