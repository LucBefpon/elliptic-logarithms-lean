import Review.formal.ClearPool

/-!
The small denominator pool suffices for all stages of the halving
recurrence. The factor 20m+54 in the degree exponent is paid once.
-/
namespace ECDLP.Clear.Model
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice

variable {I R : Type} [CommRing R] [DecidableEq I] [Fintype I]
    (M : Model I R) (pick : Picker I)

omit [Fintype I] in
theorem inverse_det {v w : I → ℤ} (a : Small (v+w)) (b : Small (v-w)) :
    M.inv ((M.k v).det (M.k w)) =
      (M.k v).det (M.k w) * (M.inv (M.k (v+w)).e * M.inv (M.k (v-w)).e) := by
  have u := M.admiss.det M.family a b
  apply u.mul_left_cancel
  rw [M.valid _ u,←mul_assoc,←pow_two,←(M.family.addition v w).square,
    mul_mul_mul_comm,M.valid _ (M.admiss _ a),M.valid _ (M.admiss _ b),mul_one]

theorem stored_det {v w : I → ℤ} {m : ℕ} (a : Small (v+w)) (b : Small (v-w))
    (h : (M.scale pick).Stored m ((M.k v).det (M.k w))) :
    (M.scale pick).Stored (m+2) (M.inv ((M.k v).det (M.k w))) := by
  rw [M.inverse_det a b]
  let s := M.scale pick
  have p := s.up (M.inv_small pick a) (Nat.zero_le m)
  have q := s.up (M.inv_small pick b) (Nat.zero_le m)
  exact s.mul (s.raise h) (s.mul p q)

theorem store_atom (i : Key I) : (M.scale pick).Stored 0 (M.env i) := by
  simpa [Scale.Stored] using (M.scale pick).bound.mul (Height.atom i)

def scaled : (M.scale pick).budget.ReadyAt 8 (Curve.cubic M.W) M.k M.inv :=
  let s := M.scale pick
  let inputCost : ∀ i, s.budget.C 0 (M.env i) := fun i => ⟨M.store_atom pick i⟩
  { coefs := M.coefs (B := s.budget) inputCost
    single := M.single (B := s.budget) inputCost
    pair := fun _ _ ne => M.pair (B := s.budget) inputCost _ _ ne
      ⟨s.up (M.inv_gap pick ne) (by decide)⟩
    ie := fun h _ => ⟨s.up (M.inv_small pick h) (Nat.zero_le _)⟩
    idet := fun a b h => ⟨M.stored_det pick a b h.down⟩ }

abbrev cost (I : Type) [Fintype I] (b : ℕ) := 8+9*(Fintype.card I+2+b)

def index (b : ℕ) (v : I → ℤ) (size : ∀ i, (v i).natAbs ≤ 2^b) :
    (M.scale pick).budget.Pair (cost I b) (M.k v) :=
  let r := vectorRecipe pick b v size
  (M.scaled pick).recipe M.family M.valid M.admiss r.val _ r.property

theorem uniform (b : ℕ) (v : I → ℤ) (size : ∀ i, (v i).natAbs ≤ 2^b) :
    let w := (M.scale pick).w
    let n := cost I b
    IsUnit w ∧ Height M.env (20*Fintype.card I+54) w ∧
    Height M.env (38*Fintype.card I+18*b+107) (w^(2^n)*(M.k v).e) ∧
    Height M.env (38*Fintype.card I+18*b+107) (w^(2^n)*(M.k v).h) := by
  let a := M.index pick b v size
  have e : (M.scale pick).limit+1+2*cost I b=38*Fintype.card I+18*b+107 := by
    rw [limit_eq]; unfold cost; omega
  refine ⟨(M.scale pick).unit, ?_, ?_, ?_⟩
  · rw [←M.limit_eq pick]; exact (M.scale pick).bound
  · rw [←e]; exact a.e.down
  · rw [←e]; exact a.h.down

end ECDLP.Clear.Model
