import Review.formal.RAMPowers

/-!
# Streaming sums in the fixed program model

Integer sums permit subexponentially many terms. For reduced rationals
without a common denominator we use polynomially many terms. Each
bound controls the partial sums, including those before cancellation.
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

theorem envelope {s : Scale ι} {r : κ → ι} {q : κ → ℕ}
    (h : Poly (scaleAt s r) q) :
    ∃ b : ι → ℕ, Poly s b ∧ ∀ j, q j ≤ b (r j) := by
  obtain ⟨k,p⟩ := h
  exact ⟨fun i => (s.poly.size i)^k,⟨k,fun _ => le_rfl⟩,p⟩

def front (m k : ℕ) := univ.filter (fun i : Fin m => i.val < k)

@[simp] theorem front_zero (m : ℕ) : front m 0 = ∅ := by ext; simp [front]

@[simp] theorem front_all (m : ℕ) : front m m = univ := by ext i; simp [front]

theorem front_next {m k : ℕ} (h : k < m) :
    front m (k+1) = insert ⟨k,h⟩ (front m k) := by
  ext i
  simp only [front,mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
  omega

theorem front_fresh {m k : ℕ} (h : k < m) : (⟨k,h⟩ : Fin m) ∉ front m k := by
  simp [front]

theorem front_card (m k : ℕ) : (front m k).card ≤ m :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem visit_tab (h : NatE e n) {x : ι → ℕ → Data} (room : ShortStates e n x) :
    Over (tab h) (visit h room) id :=
  ⟨rfl,(visit_over h room).arg.pair (visit_index h room)⟩

theorem two_budget {m k : ℕ} (h : bits m ≤ k) : m ≤ 2^k :=
  (Nat.le_succ m).trans ((Parameters.floor _).trans (Nat.pow_le_pow_right (by decide) h))

theorem int_sum_bits {m k : ℕ} (s : Finset (Fin m)) (F : Fin m → ℤ)
    (b : ∀ j, bits (F j).natAbs ≤ k) :
    bits (∑ j ∈ s, F j).natAbs ≤ bits m+k+1 := by
  apply bits_upper
  rw [pow_add]
  refine (Int.natAbs_sum_le s F).trans ?_
  apply (sum_le_card_nsmul _ _ (2^k) (fun j _ => two_budget (b j))).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (((card_le_univ _).trans_eq (Fintype.card_fin _)).trans
    (two_budget le_rfl))

theorem IntE.sum (h : NatE e n) (t : Subexp e.s n) (F : ∀ i, Fin (n i) → ℤ)
    (b : IntE (tab h) (fun j => F j.1 j.2)) :
    IntE e (fun i => ∑ j, F i j) := by
  let z (i : ι) (k : ℕ) := ∑ j ∈ front (n i) k, F i j
  let x (i : ι) (k : ℕ) := encI (z i k)
  obtain ⟨k,hk,hF⟩ := envelope (s:=e.s) (r:=row) b.natAbs.width
  have r : ShortStates e n x := by
    apply poly_encI (x:=fun j => z (row j) (col j))
    exact (poly_pull ((h.width.add hk).add (Bound.lit _ 1)) row).down
      (fun j => int_sum_bits _ _ (fun l => hF ⟨row j,l⟩))
  have a : Build e (fun i => x i 0) :=
    (IntE.lit e 0).congr (y:=fun i => z i 0) (fun _ => by simp [z])
  have w : IntE (visit h r) (fun j => z (row j) (col j)) := visit_state h r
  have q : IntE (visit h r) (fun j => F j.1 j.2) := b.lift (visit_tab h r)
  have l : Build (visit h r) (fun j => x (row j) (col j+1)) := by
    apply (q.add w).congr (y:=fun j => z (row j) (col j+1))
    intro j
    unfold z
    rw [front_next (col_lt j),sum_insert (front_fresh (col_lt j))]
    rfl
  exact (Build.fold h t x a r l).congr fun _ => by simp only [x,z,front_all]

theorem NatE.sum (h : NatE e n) (t : Subexp e.s n) (F : ∀ i, Fin (n i) → ℕ)
    (b : NatE (tab h) (fun j => F j.1 j.2)) :
    NatE e (fun i => ∑ j, F i j) :=
  (IntE.sum h t (fun i j => (F i j:ℤ)) (IntE.natCast b)).toNat.congr
    fun _ => by rw [←Nat.cast_sum,Int.toNat_natCast]



theorem poly_digit {s : Scale ι} {a b : ι → ℕ} (u : Poly s a) (v : Poly s b)
    (h : ∀ i, Digit (p i) (a i) (b i)) :
    Poly s (fun i => (encQ (p i)).size) := by
  have c := (v.add u).add (Bound.lit _ 1)
  exact poly_encQ (c.down (fun i => bits_upper (h i).sizes.2))
    (c.down (fun i => bits_upper (h i).sizes.1))

theorem RatE.envelope {r : κ → ι} {d : Env κ} (h : Over e d r) {F : κ → ℚ}
    (b : RatE d F) :
    ∃ k : ι → ℕ, Poly e.s k ∧ ∀ j, Digit (F j) (k (r j)) (k (r j)) := by
  have s := b.num.natAbs.width.max b.den.width
  rw [h.scale] at s
  obtain ⟨k,p,q⟩ := RAM.envelope s
  exact ⟨k,p,fun j => Digit.of_size
    ⟨two_budget (le_trans (le_max_right _ _) (q j)),
     two_budget (le_trans (le_max_left _ _) (q j))⟩⟩

theorem RatE.sum (h : NatE e n) (t : Poly e.s n) (F : ∀ i, Fin (n i) → ℚ)
    (b : RatE (tab h) (fun j => F j.1 j.2)) :
    RatE e (fun i => ∑ j, F i j) := by
  let z (i : ι) (k : ℕ) := ∑ j ∈ front (n i) k, F i j
  let x (i : ι) (k : ℕ) := encQ (z i k)
  obtain ⟨k,hk,hF⟩ := RatE.envelope (tab_over h) b
  have r : ShortStates e n x := by
    apply poly_digit (p:=fun j => z (row j) (col j))
      (poly_pull (hk.add t) row) (poly_pull (hk.mul t) row)
    intro j
    have l := front_card (n (row j)) (col j)
    exact (Digit.sum (F (row j)) _ (fun v => hF ⟨row j,v⟩)).raise
      (Nat.add_le_add_left l _) (Nat.mul_le_mul_left _ l)
  have a : Build e (fun i => x i 0) :=
    (RatE.lit e 0).congr (q:=fun i => z i 0) (fun _ => by simp [z])
  have w : RatE (visit h r) (fun j => z (row j) (col j)) := visit_state h r
  have q : RatE (visit h r) (fun j => F j.1 j.2) := b.lift (visit_tab h r)
  have l : Build (visit h r) (fun j => x (row j) (col j+1)) := by
    apply (q.add w).congr (q:=fun j => z (row j) (col j+1))
    intro j
    unfold z
    rw [front_next (col_lt j),sum_insert (front_fresh (col_lt j))]
    rfl
  exact (Build.fold h t.time x a r l).congr fun _ => by simp only [x,z,front_all]

end ECDLP.RAM

