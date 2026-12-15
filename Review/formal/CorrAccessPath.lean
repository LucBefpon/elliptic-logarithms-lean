import Review.formal.CorrAccess

/-!
# Oracle calls used by a path of adaptively chosen references

Allow full recomputation of both packets before every use. In particular
the bound does not require maintaining a table of previously evaluated modes.
-/
namespace Correlation.Reduction
open Finset Window
set_option autoImplicit false
variable {d p R L N : ℕ} {A : Form d}

def PerEstimate (A : Form d) (p R N : ℕ) : Prop :=
  ∀ (X Y : Packet d) (e : Fin d → ℕ),
    Access (fun O : Oracle d p => estimate A O R X Y e) N

theorem greedy_access (h : PerEstimate A p R N) (s r k : Fin d → ℕ) (l : List (Fin d)) :
    Access (fun O : Oracle d p => (Twist.run (compare p (estimate A O R) s) l r k).1)
      (2*l.length*N) := by
  induction l generalizing r k with
  | nil => exact Access.pure k _
  | cons i l ih =>
    let u := Twist.advance r i
    let v := Twist.setBit r k i
    let Answers := fun k (O : Oracle d p) => compare p (estimate A O R) s u k
    have read (z : Fin d → ℕ) : Access (Answers z) N :=
      (h (reference p s z) (reference p s z) (fun j => Twist.widths p s j - u j)).map Prod.fst
    have decideBit : Access (fun O => Twist.choose (compare p (estimate A O R) s) r k i)
        (N+N) :=
      (read k).zip (read v) (fun a b => if a < b then v else k)
    rw [List.length_cons, show 2*(l.length+1)*N=N+N+2*l.length*N by ring]
    simp only [Twist.run]
    exact decideBit.bind (fun b O => (Twist.run (compare p (estimate A O R) s) l u b).1)
      (fun b => ih u b)

theorem packet_access (b : Budget d p R) (h : PerEstimate A p R N)
    (L j : ℕ) {X : Packet d} (hx : Allowed p R X) :
    Access (fun O : Oracle d p => path p L (estimate A O R) X j) (2*R*N) := by
  unfold path
  by_cases hj : j ≤ L
  · simp only [hj, ↓reduceIte]
    let s := stage X j
    let m := Twist.widths p s
    have g := greedy_access h s 0 0 (Twist.schedule m)
    have hs := stage_fits hx j
    have hp : 0 < p := by have := b.ord; have := b.pos; omega
    have cost : (Twist.schedule m).length ≤ R := by
      rw [Twist.schedule_length]
      exact Twist.widths_cost hp hs.1 hs.2.1
    exact (g.map (reference p s)).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost))
  · simp only [hj, ↓reduceIte]
    exact Access.pure X _

def pairCost (R N : ℕ) := 2*R*N + 2*R*N + N

theorem path_estimate_access (b : Budget d p R) (h : PerEstimate A p R N) (L j k : ℕ)
    {X : Packet d} (hx : Allowed p R X) :
    Access (fun O : Oracle d p => estimate A O R
      (path p L (estimate A O R) X j) (path p L (estimate A O R) X k) 0) (pairCost R N) := by
  have inputs := (packet_access b h L j hx).zip (packet_access b h L k hx) Prod.mk
  exact inputs.bind (fun z O => estimate A O R z.1 z.2 0) (fun z => h z.1 z.2 0)

def targetCost (L R N : ℕ) := pairCost R N + L * (pairCost R N + pairCost R N)

theorem target_access (b : Budget d p R) (h : PerEstimate A p R N)
    (L : ℕ) {X : Packet d} (hx : Allowed p R X) :
    Access (fun O : Oracle d p => targetQ p L (estimate A O R) X) (targetCost L R N) := by
  let corr := fun (O : Oracle d p) j k => estimate A O R (path p L (estimate A O R) X j)
    (path p L (estimate A O R) X k) 0
  have hq (j k : ℕ) : Access (fun O => corr O j k) (pairCost R N) :=
    path_estimate_access b h L j k hx
  let f := fun O (i : Fin L) => divQ (corr O (i.val+1) i.val) (corr O (i.val+1) (i.val+1))
  have all := Access.times f (fun i =>
    (hq (i.val+1) i.val).zip (hq (i.val+1) (i.val+1)) divQ)
  exact (hq (L+1) L).zip all pairMul

def totalCost (d p L R N : ℕ) := (1+2*p*L)^d * targetCost L R N

theorem algorithm_access (h : PerEstimate A (order L) (budget L) N)
    {B : Fin d → ℕ} (hb : ∀ i, 0 < B i) (hd : d ≤ L)
    (he : (∑ i, Nat.clog 2 (B i)) ≤ L) (a : Vec d) (v : Fin d → ℚ) (c : ℚ) :
    Access (fun O : Oracle d (order L) =>
      algorithm (order L) L (budget L) (estimate A O (budget L)) a B v c)
      (totalCost d (order L) L (budget L) N) := by
  have depth (i : Fin d) : Nat.clog 2 (B i) ≤ L :=
    (single_le_sum (f := fun j => Nat.clog 2 (B j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he
  have allowed (q : BoxIndex (order L) B) :=
    (packet_bound a v c (caps L).1 hb depth (period_budget hd he) (side_budget depth) q).1
  unfold algorithm totalCost
  apply Access.weaken (n := (univ : Finset (BoxIndex (order L) B)).card * targetCost L (budget L) N)
  · apply Access.sum
    exact fun q _ => (target_access (scheduled hd) h L (allowed q)).map
      (fun w => pairMul (factorQ (order L) a B q) (rounded (10*budget L) w))
  · rw [card_univ]
    exact Nat.mul_le_mul_right _ (boxIndex_bound (order L) depth)

end Correlation.Reduction
