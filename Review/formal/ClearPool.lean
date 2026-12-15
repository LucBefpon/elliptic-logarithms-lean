import Review.formal.ClearSeeds

/-!
# One scale for all the lattice vectors

The only numerator factors needed are those for all nonzero signed
subsets and all squared pair gaps. For an inverse determinant use
D / (e₊ e₋). Thus the product is taken once. Its size does not multiply
the depth at every halving.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice
variable {A I J R : Type} [CommRing R] {X : A → R}

structure Pool (X : A → R) (J : Type) (n : ℕ) where
  val : J → R
  frac : ∀ j, Frac X n (val j)
  unit : ∀ j, IsUnit (val j)

namespace Pool
variable {n b : ℕ} (P : Pool X J n)

def factor (j : J) := (P.frac j).num.eval X

theorem small (j : J) : Height X (2*n) (P.factor j) :=
  ⟨_,(P.frac j).small.1,rfl⟩

variable [Fintype J] (h : Fintype.card J ≤ 2^b)

def scale (P : Pool X J n) (h : Fintype.card J ≤ 2^b) : Scale X where
  w := ∏ j, P.factor j
  limit := 2*n+b+1
  bound := Height.prod h (fun j _ => P.small j)
  unit := IsUnit.prod_iff.mpr (fun j _ => (P.frac j).unit_num (P.unit j))

theorem inverse (j : J) {v : R} (hv : P.val j * v = 1) :
    (P.scale h).Stored 0 v := by
  classical
  have m : (Finset.univ.erase j).card ≤ 2^b :=
    (Finset.card_le_univ _).trans h
  have left := Height.prod m (fun i _ => P.small i)
  have right : Height X (2*n) ((P.frac j).den.eval X) :=
    ⟨_,(P.frac j).small.2,rfl⟩
  change Height X (2*n+b+1+1+2*0) ((∏ i, P.factor i)^(2^0)*v)
  rw [pow_zero,pow_one,←Finset.prod_erase_mul _ _ (Finset.mem_univ j),mul_assoc]
  have e : P.factor j * v = (P.frac j).den.eval X := by
    rw [factor,(P.frac j).valid,mul_assoc,hv,mul_one]
  rw [e]
  exact left.mul (right.up (by omega))

end Pool

abbrev Places (I : Type) := (I → Fin 3) ⊕ (I × I)

def decode (u : I → Fin 3) (i : I) : ℤ := (u i).val-1

theorem signed_decode (u : I → Fin 3) : Signed (decode u) := by
  intro i
  unfold decode
  omega

theorem decode_all {v : I → ℤ} (h : Signed v) : ∃ u, decode u = v := by
  let u : I → Fin 3 := fun i => ⟨(v i+1).toNat,by have := h i; omega⟩
  refine ⟨u,?_⟩
  funext i
  have := h i
  simp only [decode,u]
  omega

variable [Fintype I] [DecidableEq I]

theorem places_card (I : Type) [DecidableEq I] [Fintype I] :
    Fintype.card (Places I) ≤ 2^(2*Fintype.card I+1) := by
  simp only [Places,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  let m := Fintype.card I
  have a : 3^m ≤ 2^(2*m) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have b : m*m ≤ 2^(2*m) := by
    rw [mul_comm 2,pow_mul,pow_two]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  rw [pow_succ, mul_two]
  exact Nat.add_le_add a b

namespace Model
variable (M : Model I R) (pick : Picker I)

def value : Places I → R
  | .inl z => if decode z = 0 then 1 else (M.k (decode z)).e
  | .inr (i,j) => if i=j then 1 else M.gap i j

theorem value_unit (j : Places I) : IsUnit (M.value j) := by
  rcases j with z | ⟨i,j⟩
  · rw [value]
    split
    · exact isUnit_one
    · exact M.admiss _ ⟨by assumption,signed_decode z⟩
  · rw [value]
    split
    · exact isUnit_one
    · exact M.gap_unit (by assumption)

abbrev base (I : Type) [Fintype I] := 8+9*(Fintype.card I+2)

def value_frac (j : Places I) : Frac M.env (base I) (M.value j) :=
  let B := Frac.budget M.env
  match j with
  | .inl z =>
    if h : decode z = 0 then B.cast (by simp [value,h]) B.one
    else B.cast (by simp [value,h])
      (M.frac _ (signedRecipe pick _ _ (signed_decode z) (Finset.card_le_univ _)))
  | .inr (i,j) =>
    if h : i=j then B.cast (by simp [value,h]) B.one
    else B.cast (by simp [value,h])
      (B.up (M.gap_rep (B := B) Frac.atom i j) (by unfold base; omega))

def pool : Pool M.env (Places I) (base I) :=
  ⟨M.value,M.value_frac pick,M.value_unit⟩

def scale := (M.pool pick).scale (places_card I)

theorem limit_eq : (M.scale pick).limit = 20*Fintype.card I+54 := by
  change 2*base I+(2*Fintype.card I+1)+1 = _
  unfold base
  omega

theorem pool_inv {x : R} (h : ∃ j, M.value j=x) : (M.scale pick).Stored 0 (M.inv x) := by
  obtain ⟨j,rfl⟩ := h
  exact (M.pool pick).inverse (places_card I) j (M.valid _ (M.value_unit j))

theorem inv_small {v : I → ℤ} (h : Small v) : (M.scale pick).Stored 0 (M.inv (M.k v).e) := by
  obtain ⟨z,hz⟩ := decode_all (show Signed v from h.2)
  exact M.pool_inv pick ⟨.inl z,by rw [value,hz,ite_eq_right h.1]⟩

theorem inv_gap {i j : I} (h : i≠j) : (M.scale pick).Stored 0 (M.inv (M.gap i j)) :=
  M.pool_inv pick ⟨.inr (i,j),by rw [value,ite_eq_right h]⟩

end Model
end ECDLP.Clear
