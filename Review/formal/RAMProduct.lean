import Review.formal.RAMSum

/-!
# Products of polynomially many integers and rationals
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

theorem digit_prod {m k : ℕ} (F : Fin m → ℚ) (s : Finset (Fin m))
    (h : ∀ i, Digit (F i) k k) :
    Digit (∏ i ∈ s, F i) (k*s.card) (k*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,Nat.mul_zero]
    exact ⟨by simp,by rw [Rat.den_one]; exact le_rfl⟩
  | @insert i s l ih =>
    rw [prod_insert l,card_insert_of_notMem l,Nat.mul_succ,Nat.add_comm]
    exact (h i).mul ih

theorem RatE.prod (h : NatE e n) (t : Poly e.s n) (F : ∀ i, Fin (n i) → ℚ)
    (b : RatE (tab h) (fun j => F j.1 j.2)) :
    RatE e (fun i => ∏ j, F i j) := by
  let z (i : ι) (k : ℕ) := ∏ j ∈ front (n i) k, F i j
  let x (i : ι) (k : ℕ) := encQ (z i k)
  obtain ⟨k,hk,hF⟩ := RatE.envelope (tab_over h) b
  have r : ShortStates e n x := by
    have size := poly_pull (hk.mul t) (row (n:=n))
    apply poly_digit (p:=fun j => z (row j) (col j)) size size
    intro j
    have l := front_card (n (row j)) (col j)
    exact (digit_prod (F (row j)) _ (fun v => hF ⟨row j,v⟩)).raise
      (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul_left _ l)
  have a : Build e (fun i => x i 0) :=
    (RatE.lit e 1).congr (q:=fun i => z i 0) (fun _ => by simp [z])
  have w : RatE (visit h r) (fun j => z (row j) (col j)) := visit_state h r
  have q : RatE (visit h r) (fun j => F j.1 j.2) := b.lift (visit_tab h r)
  have l : Build (visit h r) (fun j => x (row j) (col j+1)) := by
    apply (q.mul w).congr (q:=fun j => z (row j) (col j+1))
    intro j
    unfold z
    rw [front_next (col_lt j),prod_insert (front_fresh (col_lt j))]
    rfl
  exact (Build.fold h t.time x a r l).congr fun _ => by simp only [x,z,front_all]

theorem IntE.prod (h : NatE e n) (t : Poly e.s n) (F : ∀ i, Fin (n i) → ℤ)
    (b : IntE (tab h) (fun j => F j.1 j.2)) :
    IntE e (fun i => ∏ j, F i j) :=
  (RatE.prod h t (fun i j => (F i j:ℚ)) (RatE.intCast b)).num.congr
    fun _ => by rw [←Int.cast_prod,Rat.num_intCast]

theorem NatE.prod (h : NatE e n) (t : Poly e.s n) (F : ∀ i, Fin (n i) → ℕ)
    (b : NatE (tab h) (fun j => F j.1 j.2)) :
    NatE e (fun i => ∏ j, F i j) :=
  (IntE.prod h t (fun i j => (F i j:ℤ)) (IntE.natCast b)).toNat.congr
    fun _ => by rw [←Nat.cast_prod,Int.toNat_natCast]

theorem NatE.sumRange (h : NatE e n) (t : Subexp e.s n) (F : ι → ℕ → ℕ)
    (b : NatE (tab h) (fun j => F (row j) (col j))) :
    NatE e (fun i => ∑ j ∈ range (n i), F i j) :=
  (NatE.sum h t (fun i j => F i j) b).congr fun i => Fin.sum_univ_eq_sum_range (F i) _

theorem IntE.sumRange (h : NatE e n) (t : Subexp e.s n) (F : ι → ℕ → ℤ)
    (b : IntE (tab h) (fun j => F (row j) (col j))) :
    IntE e (fun i => ∑ j ∈ range (n i), F i j) :=
  (IntE.sum h t (fun i j => F i j) b).congr fun i => Fin.sum_univ_eq_sum_range (F i) _

theorem RatE.sumRange (h : NatE e n) (t : Poly e.s n) (F : ι → ℕ → ℚ)
    (b : RatE (tab h) (fun j => F (row j) (col j))) :
    RatE e (fun i => ∑ j ∈ range (n i), F i j) :=
  (RatE.sum h t (fun i j => F i j) b).congr fun i => Fin.sum_univ_eq_sum_range (F i) _

theorem NatE.prodRange (h : NatE e n) (t : Poly e.s n) (F : ι → ℕ → ℕ)
    (b : NatE (tab h) (fun j => F (row j) (col j))) :
    NatE e (fun i => ∏ j ∈ range (n i), F i j) :=
  (NatE.prod h t (fun i j => F i j) b).congr fun i => Fin.prod_univ_eq_prod_range (F i) _

theorem IntE.prodRange (h : NatE e n) (t : Poly e.s n) (F : ι → ℕ → ℤ)
    (b : IntE (tab h) (fun j => F (row j) (col j))) :
    IntE e (fun i => ∏ j ∈ range (n i), F i j) :=
  (IntE.prod h t (fun i j => F i j) b).congr fun i => Fin.prod_univ_eq_prod_range (F i) _

theorem RatE.prodRange (h : NatE e n) (t : Poly e.s n) (F : ι → ℕ → ℚ)
    (b : RatE (tab h) (fun j => F (row j) (col j))) :
    RatE e (fun i => ∏ j ∈ range (n i), F i j) :=
  (RatE.prod h t (fun i j => F i j) b).congr fun i => Fin.prod_univ_eq_prod_range (F i) _

end ECDLP.RAM

