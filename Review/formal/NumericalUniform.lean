import Review.formal.NumericalOuter

/-!
# One arithmetic price for all phase calls of a public size
The origin, lengths and the rational data share one binary bound. Use
the supremum over the permitted dimension and input size only in the
proof of the uniform price.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open Scalar
variable {ι : Type} {s : Scale ι} {d n t k u a b e r j : ι → ℕ}
variable {q : ι → Fee}

local macro "polyfee" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

variable (D : Reduction)

theorem growth_tile (p : SmallDim s d) (w : Poly s n) (h : Poly s t) (v : Poly s a) :
    Affordable s (fun i => tileFee D (d i) (n i) (t i) (a i)) := by
  have g := p.poly
  have l : Poly s (fun i => inputBits (n i) (a i)) := by
    unfold inputBits atomBits levels width
    polyfee
  have x : Poly s (fun i => d i*(levels (n i)+7)) := by unfold levels;polyfee
  exact (growth_prepare D p w h l).scalar x l ((Bound.lit _ 4).mul g)

theorem growth_mix (p : SmallDim s d) (w : Poly s n) (h : Poly s t) (v : Poly s a) :
    Affordable s (fun i => mixFee D (d i) (n i) (t i) (a i)) := by
  have g := p.poly
  have u : Poly s (fun i => bandCount (n i)) := by unfold bandCount levels width;polyfee
  have l : Poly s (fun i => tileBits (d i) (n i)+t i+1) := by
    unfold tileBits Parameters.bits levels width
    polyfee
  exact (growth_tile D p w l v).stream p u l

theorem growth_table (p : SmallDim s d) (w : Poly s n) (v : Poly s a) :
    Reasonable s (fun i => tablePrice D (d i) (n i) (a i)) := by
  obtain ⟨t,r,y,o⟩ := growth_mix D p w (Bound.lit _ 6) v
  exact ⟨t.add (Bound.lit _ 8),r.max (Bound.lit _ 8),
    y.max (((Bound.lit _ 2).mul (o.add (Bound.lit _ 4))).add (Bound.lit _ 5))⟩

def Price.upper (n : ℕ) (f : ℕ → Price) : Price where
  time := (Finset.range (n+1)).sup fun j => (f j).time
  space := (Finset.range (n+1)).sup fun j => (f j).space
  word := (Finset.range (n+1)).sup fun j => (f j).word

def Priced {α : Type} (r : Run α) (v : α) (p : Price) :=
  Paid r v p.time p.space p.word

theorem Priced.upper {α : Type} {f : ℕ → Price} {n j : ℕ} {p : Run α} {y : α}
    (h : Priced p y (f j)) (l : j ≤ n) : Priced p y (Price.upper n f) := by
  have m : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le l)
  exact Paid.up h (Finset.le_sup (f:=fun k => (f k).time) m)
    (Finset.le_sup (f:=fun k => (f k).space) m) (Finset.le_sup (f:=fun k => (f k).word) m)

theorem upper_price {f : ι → ℕ → Price}
    (h : Reasonable (subscale s n) (fun x : Child n => f x.1 x.2.val)) :
    Reasonable s (fun i => Price.upper (n i) (f i)) := by
  obtain ⟨t,pt⟩ := h.time
  obtain ⟨a,pa⟩ := h.space
  obtain ⟨b,pb⟩ := h.word
  exact ⟨⟨t,sup_bound (g:=fun i j => (f i j).time) (v:=s.exp.size) t pt⟩,
    ⟨a,sup_bound (g:=fun i j => (f i j).space) (v:=s.poly.size) a pa⟩,
    ⟨b,sup_bound (g:=fun i j => (f i j).word) (v:=s.poly.size) b pb⟩⟩

def nPrice (d a : ℕ) := Price.upper (d+(d+a+1)) (fun n => tablePrice D d n a)
def uniform (d a : ℕ) := Price.upper d (fun m => nPrice D m a)

theorem growth_n (p : SmallDim s d) (v : Poly s a) :
    Reasonable s (fun i => nPrice D (d i) (a i)) := by
  let f := fun i => d i+(d i+a i+1)
  have g := p.poly
  have u : Poly s f := by unfold f;polyfee
  unfold nPrice
  refine upper_price (n:=f) ?_
  exact growth_table D (pull_dim p Sigma.fst) (pick_poly u) (pull v Sigma.fst)

theorem growth_uniform (p : SmallDim s d) (v : Poly s a) :
    Reasonable s (fun i => uniform D (d i) (a i)) := by
  unfold uniform
  refine upper_price (n:=d) ?_
  exact growth_n D (pick_dim p) (pull v Sigma.fst)

theorem uniform_paid {m d a : ℕ} {lo B : Fin m → ℤ} {p : Phi m}
    (l : m ≤ d) (h : Ready lo B p a) (T : ℕ) :
    Priced (tableRun D p lo B a) (sharp lo B T p) (uniform D d a) :=
  Priced.upper (f:=fun m => nPrice D m a)
    (Priced.upper (f:=fun n => tablePrice D m n a) (table_paid D h T) (size_le h.side)) l

end ECDLP.Numerics.Cost
