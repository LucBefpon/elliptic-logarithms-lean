import Review.formal.TateRecipe
import Mathlib.Tactic

/-!
Tree height and occurrence estimates for homogeneous-coordinate formulas.
The budget is in terms of the support size plus the binary precision of
the index. A selection function is supplied, so the recursion need not
choose an arbitrary order on a possibly structured finite index set.
-/

namespace ECDLP.Tate.Lattice
variable {I : Type} [DecidableEq I] {v : I → ℤ}

namespace Recipe

def depth : {v : I → ℤ} → Recipe I v → ℕ
  | _, .zero | _, .single _ | _, .pair _ _ _ => 0
  | _, .neg x | _, .double x => x.depth + 1
  | _, .add x y d _ => max x.depth (max y.depth d.depth) + 1
  | _, .triple x y z xy xz yz dm _ _ _ _ _ =>
      max (max (max x.depth y.depth) (max z.depth xy.depth))
        (max xz.depth (max yz.depth dm.depth)) + 1

def nodes : {v : I → ℤ} → Recipe I v → ℕ
  | _, .zero | _, .single _ | _, .pair _ _ _ => 1
  | _, .neg x | _, .double x => x.nodes + 1
  | _, .add x y d _ => x.nodes + y.nodes + d.nodes + 1
  | _, .triple x y z xy xz yz dm _ _ _ _ _ =>
      x.nodes + y.nodes + z.nodes + xy.nodes + xz.nodes + yz.nodes + dm.nodes + 1

theorem nodes_le (r : Recipe I v) : r.nodes ≤ 8^r.depth := by
  induction r with
  | zero | single | pair => simp [nodes,depth]
  | neg a ih | double a ih => rw [nodes,depth,pow_succ]; have h : 0<8^a.depth := by positivity
                              omega
  | add a b c _ ha hb hc =>
    let k := max a.depth (max b.depth c.depth)
    have h (l : ℕ) (e : l ≤ k) := Nat.pow_le_pow_right (by decide : 0<8) e
    have := h a.depth (by unfold k; omega)
    have := h b.depth (by unfold k; omega)
    have := h c.depth (by unfold k; omega)
    have ph : 0 < 8^k := by positivity
    change a.nodes+b.nodes+c.nodes+1 ≤ 8^(k+1)
    rw [pow_succ]
    omega
  | triple a b c d e f g _ _ _ _ _ ha hb hc hd he hf hg =>
    let k := max (max (max a.depth b.depth) (max c.depth d.depth))
      (max e.depth (max f.depth g.depth))
    have h (l : ℕ) (u : l ≤ k) := Nat.pow_le_pow_right (by decide : 0<8) u
    have := h a.depth (by unfold k; omega)
    have := h b.depth (by unfold k; omega)
    have := h c.depth (by unfold k; omega)
    have := h d.depth (by unfold k; omega)
    have := h e.depth (by unfold k; omega)
    have := h f.depth (by unfold k; omega)
    have := h g.depth (by unfold k; omega)
    have ph : 0 < 8^k := by positivity
    change a.nodes+b.nodes+c.nodes+d.nodes+e.nodes+f.nodes+g.nodes+1 ≤ 8^(k+1)
    rw [pow_succ]
    omega

end Recipe

abbrev Ready (v : I → ℤ) (h : ℕ) := { t : Recipe I v // t.depth ≤ h }

def pad {k l : ℕ} (t : Ready v k) (h : k ≤ l) : Ready v l := ⟨t.val,t.property.trans h⟩

def signBasis (i : I) (a : ℤ) := if a=1 then basis i else -basis i

theorem sign_at {a : ℤ} (ha : a ≠ 0) (u : a.natAbs ≤ 1) (i j : I) :
    signBasis i a j = if j=i then a else 0 := by
  by_cases b : a=1
  · simp [signBasis,b,basis_apply]
  · have e : a = -1 := by omega
    simp [e,signBasis,basis_apply]
    split <;> simp

def signOne (i : I) (a : ℤ) : Ready (signBasis i a) 1 := by
  unfold signBasis
  split
  · exact ⟨.single i,by simp [Recipe.depth]⟩
  · exact ⟨.neg (.single i),by simp [Recipe.depth]⟩

theorem small_one (i : I) : Small (basis i) := by
  constructor
  · intro e
    have := congrFun e i
    simp [basis_apply] at this
  intro j
  simp [basis_apply]
  split <;> simp

theorem small_pair (i j : I) (h : i≠j) : Small (basis i + basis j) := by
  constructor
  · intro e
    have := congrFun e i
    simp [basis_apply,h] at this
  intro l
  simp only [Pi.add_apply,basis_apply]
  split <;> split <;> first | decide | grind

def mixedPair (i j : I) (ne : i≠j) : Ready (basis i + -basis j) 2 := by
  let d : Ready (basis i - -basis j) 0 := by
    rw [sub_neg_eq_add]
    exact ⟨.pair i j ne,by simp [Recipe.depth]⟩
  exact ⟨.add (.single i) (.neg (.single j)) d.val
    (by rw [sub_neg_eq_add]; exact small_pair i j ne),
    by simp [Recipe.depth]; exact Nat.le_trans d.property (by decide)⟩

def signTwo (i j : I) (ne : i≠j) (a b : ℤ) :
    Ready (signBasis i a + signBasis j b) 2 := by
  unfold signBasis
  split <;> split
  · exact ⟨.pair i j ne,by simp [Recipe.depth]⟩
  · exact mixedPair i j ne
  · rw [add_comm]; exact mixedPair j i ne.symm
  · rw [←neg_add]; exact ⟨.neg (.pair i j ne),by simp [Recipe.depth]⟩

end ECDLP.Tate.Lattice
