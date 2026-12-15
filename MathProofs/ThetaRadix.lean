import MathProofs.ThetaTerms

/-! Standalone selection of the finite combinatorics from the supplied snapshot. -/
namespace MathProofs.EllipticThreshold.ThetaMarker

def factor (m : Nat) (odd : m%2=1) : Factor :=
  ⟨m,m*m/2,by
    have e : (m*m)%2=1 := by rw [Nat.mul_mod,odd]
    omega⟩

def one : Factor := factor 1 rfl

def splitDigit (m : Nat) : List (List Factor) :=
  if z : m=0 then [] else
    if h : m%2=1 then [[factor m h]] else [[one],[factor (m-1) (by omega)]]

def size (ls : List (List Factor)) : Nat := (ls.map weight).sum
def Ok (D d : Nat) (ls : List (List Factor)) : Prop :=
  ∀ l ∈ ls, Small D l ∧ l.length ≤ d

private theorem size_split (m : Nat) : size (splitDigit m)=m := by
  unfold splitDigit
  split
  · subst m; rfl
  · split
    · simp [size,weight,factor]
    · simp [size,weight,one,factor]; omega

private theorem len_split (m : Nat) : (splitDigit m).length≤2 := by
  unfold splitDigit; split
  · decide
  · split <;> simp

private theorem ok_split {m D d : Nat} (lt : m<D) : Ok D (d+1) (splitDigit m) := by
  unfold splitDigit; split
  · simp [Ok]
  · split
    · simp [Ok,Small,factor]; omega
    · simp [Ok,Small,factor,one] <;> omega

def blocks (base : Factor) : Nat → Nat → List (List Factor)
  | 0, _ => []
  | d+1, n =>
    splitDigit (n%base.m) ++ (blocks base d (n/base.m)).map (· ++ [base])

private theorem weight_snoc (base : Factor) (l : List Factor) :
    weight (l ++ [base]) = base.m * weight l := by
  induction l with
  | nil => rfl
  | cons f fs ih => rw [List.cons_append,weight,ih,weight,Nat.mul_left_comm]

private theorem size_next (base : Factor) (l : List (List Factor)) :
    size (l.map (· ++ [base])) = base.m * size l := by
  unfold size
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      weight_snoc,ih,Nat.mul_add]

theorem blocks_size (base : Factor) (pos : 0<base.m) (d n : Nat) (bound : n<base.m^d) :
    size (blocks base d n)=n := by
  induction d generalizing n with
  | zero =>
    rw [Nat.pow_zero] at bound
    rw [show n=0 by omega]; rfl
  | succ d ih =>
    rw [blocks,show ∀ a b, size (a++b)=size a+size b by
      intros; simp only [size,List.map_append,List.sum_append]]
    rw [size_split,size_next,ih _ ((Nat.div_lt_iff_lt_mul pos).mpr
      (by rw [Nat.pow_succ] at bound; exact bound)),Nat.mod_add_div]

theorem blocks_len (base : Factor) (d n : Nat) :
    (blocks base d n).length≤2*d := by
  induction d generalizing n with
  | zero => simp [blocks]
  | succ d ih =>
    rw [blocks,List.length_append,List.length_map]
    have := ih (n/base.m)
    have := len_split (n%base.m)
    omega

theorem blocks_ok (base : Factor) (pos : 0<base.m) (d n : Nat) :
    Ok base.m d (blocks base d n) := by
  induction d generalizing n with
  | zero => simp [blocks,Ok]
  | succ d ih =>
    rw [blocks,Ok,List.forall_mem_append]
    refine ⟨ok_split (Nat.mod_lt n pos),?_⟩
    intro l hl
    obtain ⟨fs,hfs,rfl⟩ := List.mem_map.mp hl
    obtain ⟨sm,le⟩ := ih (n/base.m) fs hfs
    refine ⟨?_,by simpa⟩
    intro f hf
    rcases List.mem_append.mp hf with e|e
    · exact sm f e
    · rw [List.mem_singleton] at e
      exact e ▸ Nat.le_refl _

def assemble (l : List Factor) : List (List Factor) → Tree
  | [] => .leaf l
  | h::t => .join (.leaf h) (assemble l t)

private theorem assembled (D d : Nat) (l : List Factor) (ls : List (List Factor))
    (ok : Ok D d (l::ls)) :
    (assemble l ls).order=size (l::ls) ∧ (assemble l ls).leaves=ls.length+1 ∧
    (assemble l ls).Bounded D ∧ (assemble l ls).depthOK d := by
  induction ls with
  | nil =>
    obtain ⟨sm,le⟩ := ok l (by simp)
    simp [assemble,Tree.order,Tree.leaves,size,Tree.Bounded,Tree.depthOK,sm,le]
  | cons h t ih =>
    obtain ⟨sm,le⟩ := ok h (by simp)
    obtain ⟨wt,len,b,dep⟩ := ih (fun f hf=>ok f (by simp at hf ⊢; exact hf.imp_right Or.inr))
    have same : size (l::h::t) = weight h+size (l::t) := by
      simp only [size,List.map_cons,List.sum_cons]; omega
    rw [assemble,Tree.order,Tree.leaves,Tree.order,Tree.leaves,same,wt,len]
    exact ⟨rfl,by simp;omega,⟨sm,b⟩,⟨le,dep⟩⟩

def radix (base : Factor) (d n : Nat) : Tree :=
  match blocks base d n with
  | [] => .leaf []
  | l::ls => assemble l ls

theorem radix_spec (base : Factor) (pos : 0<base.m) (d n : Nat) (lo : 0<n)
    (hi : n<base.m^d) :
    let t := radix base d n
    t.order=n ∧ t.Bounded base.m ∧ t.depthOK d ∧ t.terms.length≤2*d ∧
      ∀ z ∈ t.terms, z.length+3≤7*d := by
  have len := blocks_len base d n
  have ok := blocks_ok base pos d n
  have wt := blocks_size base pos d n hi
  unfold radix
  cases e : blocks base d n with
  | nil =>
    rw [e] at wt
    change 0=n at wt
    omega
  | cons l ls =>
    rw [e] at ok wt len
    have a := assembled _ _ _ _ ok
    have count : (assemble l ls).leaves ≤ 2*d := by
      rw [a.2.1]; exact len
    refine ⟨a.1.trans wt,a.2.2.1,a.2.2.2,?_,?_⟩
    · rw [Tree.term_count];exact count
    · intro z hz
      have := (assemble l ls).term_size a.2.2.2 z hz
      omega


private theorem split_shape {m D : Nat} (lt : m<D) (l : List Factor) (h : l ∈ splitDigit m) :
    ∃ f : Factor, 0<f.m ∧ f.m<D ∧ l=[f] := by
  unfold splitDigit at h
  split at h
  · simp at h
  · split at h
    · rename_i odd
      rw [List.mem_singleton] at h
      exact ⟨factor m odd,by simp [factor];omega,lt,h⟩
    · rcases List.mem_cons.mp h with e|e
      · exact ⟨one,by decide,by simp [one,factor];omega,e⟩
      · rw [List.mem_singleton] at e
        exact ⟨factor (m-1) (by omega),by simp [factor];omega,by simp [factor];omega,e⟩

/-- The digit is first. Therefore every suffix strictly following a factor
has weight a pure power of the base, even if the digit exceeds one. -/
def DigitShape (base : Factor) (d : Nat) (l : List Factor) : Prop :=
  ∃ (f : Factor) (j : Nat), 0<f.m ∧ f.m<base.m ∧ j<d ∧ l=f::List.replicate j base

theorem blocks_shape (base : Factor) (pos : 0<base.m) (d n : Nat) :
    ∀ l ∈ blocks base d n, DigitShape base d l := by
  induction d generalizing n with
  | zero => simp [blocks]
  | succ d ih =>
    intro l h
    rw [blocks,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨f,lo,hi,e⟩ := split_shape (Nat.mod_lt n pos) l h
      exact ⟨f,0,lo,hi,by omega,e⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      obtain ⟨f,j,lo,hi,lt,e⟩ := ih (n/base.m) y hy
      exact ⟨f,j+1,lo,hi,by omega,by rw [e,List.cons_append,List.replicate_succ']⟩

def Tree.shaped (base : Factor) (d : Nat) : Tree → Prop
  | .leaf l => DigitShape base d l
  | .join t u => t.shaped base d ∧ u.shaped base d

private theorem assemble_shaped (base : Factor) (d : Nat) (l : List Factor)
    (ls : List (List Factor)) (ok : ∀ y ∈ l::ls, DigitShape base d y) :
    (assemble l ls).shaped base d := by
  induction ls with
  | nil => exact ok l (by simp)
  | cons h t ih =>
    exact ⟨ok h (by simp),ih (fun y hy=>ok y (by simp at hy ⊢; exact hy.imp_right Or.inr))⟩

theorem radix_shaped (base : Factor) (pos : 0<base.m) (d n : Nat) (lo : 0<n)
    (hi : n<base.m^d) : (radix base d n).shaped base d := by
  have wt := blocks_size base pos d n hi
  have ok := blocks_shape base pos d n
  unfold radix
  cases e : blocks base d n with
  | nil =>
    rw [e] at wt
    change 0=n at wt
    omega
  | cons l ls =>
    rw [e] at ok
    exact assemble_shaped base d l ls ok


/-- Every multiplier of v used in an expanded term has a short radix
expansion. For regular factors the multiplier is exactly a radix power. -/
def Symbol.indexOK (D d n : Nat) : Symbol → Prop
  | .a i | .b i => i.natAbs ≤ n
  | .reg f u => f.m ≤ D ∧ ∃ j : Nat, j<d ∧ u=D^j

theorem weight_replicate (base : Factor) (j : Nat) :
    weight (List.replicate j base)=base.m^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,weight,ih,Nat.pow_succ']

private theorem replicate_indices (base : Factor) (d n j : Nat) (le : j≤d) :
    ∀ z ∈ leafTerm (List.replicate j base), z.indexOK base.m d n := by
  induction j with
  | zero => simp [leafTerm]
  | succ j ih =>
    intro z hz
    rw [List.replicate_succ,leafTerm,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact ⟨Nat.le_refl _,j,le,weight_replicate base j⟩
    · exact ih (by omega) z hz

private theorem Tree.factors_indices (t : Tree) (D d n : Nat) (le : t.order≤n) :
    ∀ z ∈ t.factors, z.indexOK D d n := by
  induction t with
  | leaf => simp [factors]
  | join l r il ir =>
    rw [order] at le
    intro z hz
    rw [factors,List.mem_cons,List.mem_append] at hz
    rcases hz with rfl|hz|hz
    · rw [Symbol.indexOK]; omega
    · exact il (by omega) z hz
    · exact ir (by omega) z hz

theorem Tree.shaped_indices {base : Factor} {d n : Nat} (t : Tree)
    (sh : t.shaped base d) (le : t.order≤n) :
    ∀ u ∈ t.terms, ∀ z ∈ u, z.indexOK base.m d n := by
  induction t with
  | leaf l =>
    change DigitShape base d l at sh
    obtain ⟨f,j,_,hi,lt,rfl⟩ := sh
    intro u hu z hz
    rw [terms,List.mem_singleton] at hu
    rw [hu,leafTerm,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact ⟨Nat.le_of_lt hi,j,lt,weight_replicate base j⟩
    · exact replicate_indices base d n j (by omega) z hz
  | join l r il ir =>
    rw [order] at le
    intro u hu z hz
    rw [terms,List.mem_append] at hu
    rcases hu with hu|hu
    · obtain ⟨u,hinner,rfl⟩ := List.mem_map.mp hu
      rw [List.mem_append] at hz
      rcases hz with hz|hz
      · simp only [first,List.mem_cons] at hz
        rcases hz with rfl|rfl|rfl|hz
        · rw [Symbol.indexOK];omega
        · rw [Symbol.indexOK];omega
        · rw [Symbol.indexOK];omega
        · exact r.factors_indices _ _ n (by omega) z hz
      · exact il sh.1 (by omega) u hinner z hz
    · obtain ⟨u,hinner,rfl⟩ := List.mem_map.mp hu
      rw [List.mem_append] at hz
      rcases hz with hz|hz
      · simp only [second,List.mem_cons] at hz
        rcases hz with rfl|rfl|rfl|hz
        · rw [Symbol.indexOK];omega
        · rw [Symbol.indexOK];omega
        · rw [Symbol.indexOK];omega
        · exact l.factors_indices _ _ n (by omega) z hz
      · exact ir sh.2 (by omega) u hinner z hz

theorem radix_indices (base : Factor) (pos : 0<base.m) (d n : Nat) (lo : 0<n)
    (hi : n<base.m^d) :
    ∀ u ∈ (radix base d n).terms, ∀ z ∈ u, z.indexOK base.m d n := by
  exact Tree.shaped_indices _ (radix_shaped base pos d n lo hi)
    (Nat.le_of_eq (radix_spec base pos d n lo hi).1)

end MathProofs.EllipticThreshold.ThetaMarker
