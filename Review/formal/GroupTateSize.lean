import Review.formal.GroupConvolutionBounds
import Review.formal.TateMarker
import Review.formal.RecipeBuild

/-!
The actual inputs of the Kummer operation in every marker gate.
Bounds include intermediate offsets, both doubled denominators,
and the use of two independently encoded digit polynomials.
-/
namespace ECDLP.GroupReduction.RadixBox
open ECDLP.Tate ECDLP.Parameters
open MathProofs.EllipticThreshold.ThetaMarker

variable {I : Type} {d D b n p M : ℕ}

/-- These are precisely the indices read by the four gate formulas. -/
def arguments {G : Type} [AddCommGroup G] (g : G) (x : ℕ → G) : Marker.Gate → List G
  | .step j _ => [x j+x j]
  | .delta i j => [x i-x j+(g+g)+g, x i-x j+(g+g)-g, g+g]
  | .left i j => [x i+(g+g)+g, x i+(g+g)-g, (x j-g)+(x j-g)]
  | .right i j => [x j-(g+g)+g, x j-(g+g)-g, (x i+g)+(x i+g)]

lemma arguments_suffice {G K : Type} [AddCommGroup G] [Field K] (C : Tate.Cubic K)
    {r s : G → Coordinate K} (g : G) (x : ℕ → G) (z : Marker.Gate)
    (h : ∀ y ∈ arguments g x z, r y = s y) :
    (Reads.coded r C g x).read z = (Reads.coded s C g x).read z := by
  cases z <;> simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at h
  · rw [Marker.read, Marker.read]
    simp only [Reads.coded, Reads.O, h _ rfl]
  · simp only [Marker.read, Reads.coded, Reads.delta, Reads.B, Reads.E, h _ (.inl rfl),
      h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))]
  · simp only [Marker.read, Reads.coded, Reads.left, Reads.B, Reads.E, h _ (.inl rfl),
      h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))]
  · simp only [Marker.read, Reads.coded, Reads.right, Reads.B, Reads.E, h _ (.inl rfl),
      h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))]

lemma arguments_bound {g : I → ℤ} {x : ℕ → I → ℤ} (small : ∀ i, (g i).natAbs ≤ 1)
    (bounded : ∀ j ≤ n, ∀ i, (x j i).natAbs ≤ M) (z : Marker.Gate) (fit : z.fits n D)
    (y : I → ℤ) (hy : y ∈ arguments g x z) (i : I) :
    (y i).natAbs ≤ 2*M+3 := by
  have hg := small i
  cases z with
  | step j f =>
    have hj := bounded j fit.1 i
    simp only [arguments, List.mem_singleton] at hy
    rw [hy, Pi.add_apply]
    omega
  | delta u v | left u v | right u v =>
    have e : u+v ≤ n := fit
    have hu := bounded u (by omega) i
    have hv := bounded v (by omega) i
    simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp only [Pi.add_apply, Pi.sub_apply] <;> omega

def precision (b : ℕ) := 5*width b + 23

lemma precision_bound (hb : 0 < b) (radix : RadixData b p n D) :
    2*budget (dim b) D + 3 ≤ 2^precision b := by
  have bound := budget_bits hb radix
  have low : 2 ≤ 2^(5*width b+21) := by
    exact (show 2 = 2^1 by rfl).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show precision b = 5*width b + 21 + 2 from rfl, pow_add]
  omega

theorem inputs_fit (hb : 0 < b) (radix : RadixData b p n D)
    {g : I → ℤ} {x : ℕ → I → LinearIndex (Fin (dim b))} (small : ∀ i, (g i).natAbs ≤ 1)
    (bound : ∀ j ≤ n, ∀ i, Narrow D (x j i))
    {r : Fin (dim b) → ℤ} (valid : Valid D r)
    {T : Tree} (ord : T.order ≤ n) (bd : T.Bounded D)
    (u : List Marker.Gate) (hu : u ∈ Marker.code T) (z : Marker.Gate) (hz : z ∈ u)
    (v : I → ℤ) (hv : v ∈ arguments g (fun j => eval (x j) r) z) :
    ∀ i, (v i).natAbs ≤ 2^precision b := by
  intro i
  exact (arguments_bound small (fun j hj k => (bound j hj k).evaluated valid)
    z (Marker.code_fit T ord bd u hu z hz) v hv i).trans (precision_bound hb radix)

def orderPicker (d : ℕ) : Lattice.Picker (Axis d) :=
  Lattice.listPicker (List.finRange (2*d)) (by simp)

def logPicker (d : ℕ) : Lattice.Picker (Axes d) :=
  Lattice.listPicker ((List.finRange (2*d)).map Sum.inl ++
    (List.finRange (2*d)).map Sum.inr) (by intro i; cases i <;> simp)

variable [Fintype I] [DecidableEq I]

/-- This total extension also handles vectors outside the specified bound.
On every call in a valid gate the first branch suffices. -/
def chooseRecipe (pick : Lattice.Picker I) (k : ℕ) (v : I → ℤ) : Lattice.Recipe I v :=
  if h : ∀ i, (v i).natAbs ≤ 2^k then (Lattice.vectorRecipe pick k v h).val
  else
    let m := Finset.univ.sup (fun i => (v i).natAbs)
    (Lattice.vectorRecipe pick (m.log2+1) v fun i =>
      (Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)).trans
        (Nat.lt_log2_self (n := m)).le).val

lemma chooseRecipe_depth (pick : Lattice.Picker I) {k : ℕ} {v : I → ℤ}
    (h : ∀ i, (v i).natAbs ≤ 2^k) :
    (chooseRecipe pick k v).depth ≤ Fintype.card I + 2 + k := by
  rw [chooseRecipe, dite_eq_left h]
  exact (Lattice.vectorRecipe pick k v h).property

lemma chooseRecipe_nodes (pick : Lattice.Picker I) {k : ℕ} {v : I → ℤ}
    (h : ∀ i, (v i).natAbs ≤ 2^k) :
    (chooseRecipe pick k v).nodes ≤ 8^(Fintype.card I + 2 + k) :=
  (chooseRecipe pick k v).nodes_le.trans
    (Nat.pow_le_pow_right (by decide) (chooseRecipe_depth pick h))

end ECDLP.GroupReduction.RadixBox
