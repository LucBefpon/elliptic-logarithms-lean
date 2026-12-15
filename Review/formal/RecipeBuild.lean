import Review.formal.RecipeSplit

/-!
Construction of the homogeneous-coordinate formulas for every requested
index. Two recursions, first by coordinate precision and then by support,
suffice. For execution in small space the tree is traversed one path at a
time, as discussed in the cost model. The datatype here specifies its
contents and proves the uniform bounds.
-/
namespace ECDLP.Tate.Lattice
variable {I : Type} [DecidableEq I] [Fintype I]

abbrev Picker (I : Type) := ∀ S : Finset I, S.Nonempty → {i : I // i ∈ S}

def pickFrom {I : Type} [DecidableEq I] (list : List I) (S : Finset I)
    (hit : ∃ i ∈ list, i ∈ S) : { i // i ∈ S } := by
  match list with
  | [] => exact False.elim (by simp at hit)
  | i :: tail =>
    if h : i ∈ S then exact ⟨i,h⟩
    else
      exact pickFrom tail S (by
        obtain ⟨x,hx,u⟩ := hit
        rcases List.mem_cons.mp hx with e|e
        · exact False.elim (h (e ▸ u))
        · exact ⟨x,e,u⟩)

def listPicker (list : List I) (all : ∀ i, i ∈ list) : Picker I :=
  fun S h => pickFrom list S (by obtain ⟨i,hi⟩ := h; exact ⟨i,all _,hi⟩)

variable (choose : Picker I)

def signedRecipe (k : ℕ) (v : I → ℤ) (h : Signed v) (lim : (support v).card ≤ k) :
    Ready v (k+2) := by
  if h0 : (support v).Nonempty then
    let i := (choose _ h0).val
    have hi : v i ≠ 0 := mem_support.mp (choose _ h0).property
    if h1 : ((support v).erase i).Nonempty then
      let j := (choose _ h1).val
      have em : j ∈ (support v).erase i := (choose _ h1).property
      have hj : v j ≠ 0 := mem_support.mp (Finset.mem_of_mem_erase em)
      have ne := (Finset.mem_erase.mp em).1.symm
      let q := signBasis i (v i)
      let r := signBasis j (v j)
      let p := v - q - r
      have eq : p + q + r = v := by unfold p; abel
      if z : p = 0 then
        rw [z, zero_add] at eq
        exact eq ▸ pad (signTwo i j ne (v i) (v j)) (by omega : 2 ≤ k+2)
      else
        match k with
        | 0 => exact False.elim ((Finset.card_pos.mpr h0).not_ge lim)
        | k+1 =>
          have part : Split v p q r ∧ q ≠ 0 ∧ r ≠ 0 := split_off h hi hj ne
          have units := part.1.units h part.2.1 part.2.2
          obtain ⟨a,b,c,d,e,f,g⟩ := part.1.decrease h z part.2.1 part.2.2
          let go (x : I → ℤ) (hx : Before v x) : Ready x (k+2) :=
            signedRecipe k x hx.1 (Nat.le_of_lt_succ (hx.2.trans_le lim))
          let T := Recipe.triple (go p a).val (go q b).val (go r c).val (go (p+q) d).val
            (go (p+r) e).val (go (q+r) f).val (go (q-r) g).val
            units.1 units.2.1 units.2.2.1 units.2.2.2.1 units.2.2.2.2
          have bound : T.depth ≤ k+1+2 := by
            change T.depth ≤ k+2+1
            unfold T
            rw [Recipe.depth]
            apply Nat.succ_le_succ
            exact max_le (max_le (max_le (go p a).property (go q b).property)
              (max_le (go r c).property (go _ d).property))
              (max_le (go _ e).property (max_le (go _ f).property (go _ g).property))
          exact eq ▸ (⟨T,bound⟩ : Ready (p+q+r) (k+1+2))
    else
      have eq : signBasis i (v i) = v := by
        funext j
        rw [sign_at hi (h i)]
        by_cases hij : j=i
        · simp [hij]
        have hj : v j = 0 := by
          by_contra nz
          exact h1 ⟨j,Finset.mem_erase.mpr ⟨hij,mem_support.mpr nz⟩⟩
        simp [hij,hj]
      exact eq ▸ pad (signOne i (v i)) (by omega : 1 ≤ k+2)
  else
    have eq : (0 : I → ℤ) = v := by
      funext i
      by_contra ne
      exact h0 ⟨i,mem_support.mpr (Ne.symm ne)⟩
    exact eq ▸ (⟨.zero,by simp [Recipe.depth]⟩ : Ready (0 : I → ℤ) (k+2))
termination_by k

def vectorRecipe (k : ℕ) (v : I → ℤ) (size : ∀ i, (v i).natAbs ≤ 2^k) :
    Ready v (Fintype.card I + 2 + k) := by
  match k with
  | 0 => exact signedRecipe choose _ _ (by simpa [Signed] using size) (Finset.card_le_univ _)
  | k+1 =>
    let p : I → ℤ := fun i => v i - v i / 2
    let q : I → ℤ := fun i => v i / 2
    have eq : p+q = v := by ext i; simp [p,q]
    have hp (i : I) : (p i).natAbs ≤ 2^k := by
      have := size i
      rw [pow_succ] at this
      unfold p
      omega
    have hq (i : I) : (q i).natAbs ≤ 2^k := by
      have := size i
      rw [pow_succ] at this
      unfold q
      omega
    let a := vectorRecipe k p hp
    if zero : p-q=0 then
      have e : p+p = v := by rw [sub_eq_zero.mp zero] at eq ⊢; exact eq
      have d : Ready (p+p) (Fintype.card I+2+(k+1)) :=
        ⟨.double a.val, Nat.succ_le_succ a.property⟩
      exact e ▸ d
    else
      let b := vectorRecipe k q hq
      have h : Signed (p-q) := by
        intro i
        simp only [Pi.sub_apply,p,q]
        omega
      let c := signedRecipe choose (Fintype.card I) (p-q) h (Finset.card_le_univ _)
      have d : Ready (p+q) (Fintype.card I+2+(k+1)) :=
        ⟨.add a.val b.val c.val ⟨zero,h⟩,
         Nat.succ_le_succ (max_le a.property (max_le b.property
            (c.property.trans (Nat.le_add_right _ _))))⟩
      exact eq ▸ d
termination_by k

end ECDLP.Tate.Lattice
