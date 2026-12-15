import Review.formal.LaurentGate

/-!
# Reindexing one monomial as a family of sharp boxes

There are exactly four choices per gate including padded zeros. Cartesian
products of rectangles are flattened without copying the digit coordinates.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Tate Finset

abbrev Gates := List Marker.Gate
abbrev Row (a : Gates) := Fin a.length
abbrev Choice (a : Gates) := Row a → Fin 4
abbrev Ax (D : Type) (a : Gates) := D ⊕ (Row a × Fin 4)
abbrev Vec (D : Type) := D → ℤ

variable {I D R : Type} [CommRing R] {a : Gates}

def rest (y : Vec (Ax D a)) : Vec D := fun i => y (.inl i)
def slots (y : Vec (Ax D a)) (i : Row a) : Slots := fun j => y (.inr (i,j))
def merge (v : Vec D) (s : Row a → Slots) : Vec (Ax D a) :=
  Sum.elim v (fun i => s i.1 i.2)

def sheets (H : ℕ) (a : Gates) (b : Choice a) (i : Row a) := rect H (a.get i) (b i)
def lower (H : ℕ) (a : Gates) (b : Choice a) (lo : Vec D) :=
  merge lo (fun i => (sheets H a b i).lo)
def length (H : ℕ) (a : Gates) (b : Choice a) (B : Vec D) :=
  merge B (fun i => (sheets H a b i).len)

def factor (c r : R) (a : Gates) (b : Choice a) :=
  ∏ i : Row a, scalar c r (a.get i) (b i)

def entry (g : Vec I) (x : Vec D → ℕ → Vec I) (a : Gates) (b : Choice a)
    (y : Vec (Ax D a)) : Word I :=
  ∑ i : Row a, gate g (x (rest y)) (a.get i) (b i) (slots y i)

theorem choices (a : Gates) : Fintype.card (Choice a) = 4^a.length := by
  simp [Choice,Row]

variable [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem axes (D : Type) [Fintype D] (a : Gates) :
    Fintype.card (Ax D a) = Fintype.card D + a.length*4 := by simp [Ax,Row]

def region (lo B : Vec D) (H : ℕ) (a : Gates) (b : Choice a) :=
  Poisson.box (lower H a b lo) (length H a b B)

def internal (H : ℕ) (a : Gates) (b : Choice a) :=
  Fintype.piFinset (fun i => (sheets H a b i).points)

variable {lo B : Vec D} {H : ℕ} {b : Choice a}

theorem mem_region (y : Vec (Ax D a)) :
    y ∈ region lo B H a b ↔ rest y ∈ Poisson.box lo B ∧ slots y ∈ internal H a b := by
  simp only [region,Poisson.box,internal,Rect.points,Fintype.mem_piFinset]
  refine ⟨fun h => ⟨fun i => h (.inl i),fun i j => h (.inr (i,j))⟩,?_⟩
  rintro ⟨h,k⟩ (i|⟨i,j⟩)
  · exact h i
  · exact k i j

theorem merge_sum (f : Vec (Ax D a) → R) :
    ∑ y ∈ region lo B H a b, f y =
      ∑ v ∈ Poisson.box lo B, ∑ s ∈ internal H a b, f (merge v s) := by
  rw [←Finset.sum_product']
  refine sum_bij' (fun y _ => (rest y,slots y)) (fun z _ => merge z.1 z.2)
    (fun _ h => mem_product.mpr ((mem_region _).mp h))
    (fun _ h => (mem_region _).mpr (mem_product.mp h)) ?_ (fun _ _ => rfl) ?_
  · intro y _
    funext i
    rcases i with i|⟨i,j⟩ <;> rfl
  · intro y _
    apply congrArg f
    funext i
    rcases i with i|⟨i,j⟩ <;> rfl

theorem entry_integral (g : Vec I) (x : Vec D → ℕ → Vec I) {y : Vec (Ax D a)}
    (hy : y ∈ region lo B H a b) : integral (entry g x a b y) := by
  have h := Fintype.mem_piFinset.mp ((mem_region _).mp hy).2
  unfold entry integral order
  rw [Finset.sum_apply]
  exact sum_nonneg (fun i _ => gate_integral _ _ _ _ (h i))

theorem list_prod (a : Gates) (f : Marker.Gate → R) :
    Clear.product f a = ∏ i : Row a, f (a.get i) := by
  have e := List.map_ofFn (f := a.get) (g := f)
  rw [List.ofFn_get] at e
  rw [Clear.product,e,List.prod_ofFn]
  rfl

variable [Fintype I] [DecidableEq I]
  {t : Tate.Trunc R} {A : t.Anchors} {W : WeierstrassCurve.Affine R} {d : Curve.Data I R}
  {U : I → Tate.Char R} {s r z k : R} (h : Curve.Alignment A W d U s r z k)
  (inv : R → R) (u : ∀ a, IsUnit a → a*inv a=1) (rank : I → ℕ)
  (g : Vec I) (x : Vec D → ℕ → Vec I)

omit [Fintype D] [DecidableEq D] in
theorem expand (a : Gates) (v : Vec D) :
    Clear.product (Clear.read (h.net inv u rank) (Curve.cubic W) g (x v)) a =
    ∑ b : Choice a, factor t.c r a b *
    ∑ y ∈ internal t.H a b, (datum t U (h.matrix inv u rank)).term (entry g x a b (merge v y)) := by
  rw [list_prod]
  simp only [gate_eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib,prod_univ_sum]
  congr 1
  refine sum_congr rfl (fun y hy => ?_)
  exact ((datum t U (h.matrix inv u rank)).sum _ (fun i _ =>
    gate_integral _ _ _ _ (Fintype.mem_piFinset.mp hy i))).symm

theorem box_eq (lo B : Vec D) (a : Gates) :
    (∑ v ∈ Poisson.box lo B, Clear.product
      (Clear.read (h.net inv u rank) (Curve.cubic W) g (x v)) a) =
    ∑ b : Choice a, factor t.c r a b *
    ∑ y ∈ region lo B t.H a b, (datum t U (h.matrix inv u rank)).term (entry g x a b y) := by
  simp only [expand]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [merge_sum,Finset.mul_sum]

end ECDLP.Laurent
