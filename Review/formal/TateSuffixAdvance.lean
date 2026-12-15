import Review.formal.TateSuffixCells

/-! # Exact transition from one retained suffix row to the next -/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Schedule.Lazy ECDLP.Clear
variable {I K : Type} [DecidableEq I] [Fintype I] [CommRing K]
    (E : Key I → K) (pick : Picker I) {v : I → ℤ}
open ECDLP.Tate.Uniform ECDLP.Tate.Schedule.Exec

def advance (i j : I) (ne : i≠j) (s t : ℤ) (blank : Bool)
    (base current next : Four K) :=
  let together := pair E i j ne s t
  if blank then together
  else combine base (single E i s) (single E j t) current next together (pair E i j ne s (-t))

def row (a : Axes I) (v : I → ℤ) (k b : ℕ) := value E pick (keep a v k b)
variable {a : Axes I} {pick} {i j : I}

theorem Ordered.advance (ord : Ordered a pick) (h : Lattice.Signed v)
    (l : rank a i < rank a j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    let b := rank a i
    let k := rank a j
    let old := row E pick a v (k+1)
    row E pick a v k b = Suffix.advance E i j (fun e => l.ne (congrArg _ e)) (v i) (v j)
      (decide (tail a v (k+1)=0)) (old a.size) (old b) (old k) := by
  let V := keep a v (rank a j) (rank a i)
  have vi : V i = v i := by simp [V,keep]
  have vj : V j = v j := by simp [V,keep]
  have ne : i ≠ j := fun e => l.ne (congrArg _ e)
  have fst : i ∈ support V := mem_support.mpr (by rwa [vi])
  have snd : j ∈ (support V).erase i := Finset.mem_erase.mpr ⟨ne.symm,mem_support.mpr (by rwa [vj])⟩
  have idx (x : I) (hx : x ∈ support V) : rank a j ≤ rank a x ∨ x=i := by
    have q := mem_support.mp hx
    unfold V keep at q
    split at q
    · rename_i hx'
      exact hx'.imp_right (fun h => rank_injective a h)
    contradiction
  have low (x : I) (hx : x ∈ support V) : rank a i ≤ rank a x := by
    rcases idx x hx with k|rfl
    · exact l.le.trans k
    exact le_rfl
  have mid (x : I) (hx : x ∈ (support V).erase i) : rank a j ≤ rank a x := by
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hx
    exact (idx x m).resolve_right n
  have w := ord.split E (signed a v h _ _) fst snd low mid
  dsimp only at w
  have sub : V-signBasis i (v i)-signBasis j (v j) = tail a v (rank a j+1) := by
    rw [show V = _ from add_two a v h i j l hi hj]
    abel
  unfold V at vi vj sub
  rw [vi,vj,sub,singleton E pick i hi (h _), singleton E pick j hj (h _),
    ord.two E l hi (h _) hj (h _),sub_eq_add_neg,sign_flip hj (h _),
    ord.two E l hi (h _) (neg_ne_zero.mpr hj) (by simpa using h j)] at w
  dsimp only [row,Suffix.advance]
  rw [←add_one a v h i hi (Nat.lt_succ_of_lt l),←add_one a v h j hj (Nat.lt_succ_self _)] at w
  by_cases z : tail a v (rank a j+1)=0
  · rw [ite_eq_left (decide_eq_true z)]
    rw [ite_eq_left z] at w
    exact w
  rw [ite_eq_right (show ¬ decide (tail a v (rank a j+1) = 0) = true from
       fun y => z (of_decide_eq_true y))]
  rw [ite_eq_right z] at w
  exact w

end ECDLP.Tate.Suffix
