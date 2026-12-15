import Review.formal.NumericalGrowthScalar

/-!
# The two dimension-sensitive factors in the weighted block
A polynomial number of choices per coordinate gives the requisite
subexponential cardinality. The partial sums have polynomial bit size.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open Scalar
variable {ι κ : Type*} {s : Scale ι} {d n t k u a b e r j : ι → ℕ}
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

theorem growth_side (p : Poly s d) (v : Poly s r) :
    Poly s (fun i => sideCount (d i) (r i)) := by
  unfold sideCount Packet.radius Packet.tax
  polyfee

theorem growth_cube (p : SmallDim s d) (v : Poly s r) (l : Poly s k) (h : Poly s t)
    (q : Poly s a) (u : Poly s b) (w : Poly s j) :
    Affordable s (fun i => cubeFee (d i) (r i) (k i) (t i) (a i) (b i) (j i)) := by
  have x : Poly s (fun i => j i+j i+0+0) := by polyfee
  exact (growth_point p.poly v q u x h).stream p (growth_side p.poly v) l

theorem growth_scale (p : Poly s d) (v : Poly s e) (u : Poly s t) :
    Poly s (fun i => scale (d i) (e i) (t i)) := by
  have l := growth_side p (v.add (u.add (Bound.lit _ 1)))
  unfold scale cubeBits Parameters.bits
  polyfee

theorem growth_block (p : SmallDim s d) (w : Poly s n) (v : Poly s e) (h : Poly s t)
    (q : Poly s a) (u : Poly s b) :
    Affordable s (fun i => blockFee (d i) (n i) (e i) (t i) (a i) (b i)) := by
  let m (i : ι) := e i+scale (d i) (e i) (t i)+4
  let r (i : ι) := e i+scale (d i) (e i) (t i)+2
  have k := growth_scale p.poly v h
  have l : Poly s m := by unfold m;polyfee
  have g : Poly s r := by unfold r;polyfee
  have j : Poly s (fun i => rootBits (b i) (r i)) := by unfold rootBits;polyfee
  have z : Poly s (fun i => 6*r i+44) := by polyfee
  obtain ⟨x,y,f⟩ := growth_weight p.poly w l
  have c := growth_cube p (v.add (h.add (Bound.lit _ 1))) k l q j y
  exact (c.scalar x f (Bound.lit _ 2)).scalar z j (Bound.lit _ 4)

theorem growth_pivot (p : Poly s d) (q : Poly s a) (v : Poly s b) :
    Poly s (fun i => radicalBits (d i) (a i) (b i)) := by
  have u := p.moves v
  have h := p.pivot q (p.shear v) u
  unfold radicalBits turnBits
  polyfee

theorem growth_path (p : Poly s d) (q : Poly s a) (v : Poly s b) :
    Poly s (fun i => pathTime (d i) (b i)) ∧ Poly s (fun i => pathWord (d i) (a i) (b i)) := by
  have u := p.moves v
  have g := p.shear v
  have l := growth_pivot p q v
  have h := p.prefix q g u
  constructor
  · unfold pathTime letterTime turnTime slideTime packetTime innerTime foldTime
    polyfee
  · simp only [pathWord,letterWord,Cost.wordBits,turnWord,slideWord,innerWord,foldWord,dotBits]
    polyfee

theorem growth_inverse (p : Poly s d) (v : Poly s b) :
    Poly s (fun i => inverseWidth (d i) (b i)) ∧ Poly s (fun i => inverseCost (d i) (b i)) := by
  have g := p.shear v
  have h := p.moves v
  have w : Poly s (fun i => Frame.selectedWordBits (d i) (b i)) := by
    unfold Frame.selectedWordBits Quotient.wordBits growthBits
    polyfee
  have u := p.elimWidth w (Bound.lit s.poly 0)
  exact ⟨u,by
    have t := p.invPrice u
    unfold inverseCost inverseWidth
    polyfee⟩

theorem growth_basis (p : Poly s d) (q : Poly s a) (v : Poly s b) :
    Poly s (fun i => basisTime (d i)) ∧ Poly s (fun i => basisLimit (d i) (a i) (b i)) := by
  have h := p.shear v
  have g := p.moves v
  have u := p.reindex v h g
  have l := p.prefix q h g
  have w : Poly s (fun i => Frame.selectedWordBits (d i) (b i)) := by
    unfold Frame.selectedWordBits Quotient.wordBits growthBits
    polyfee
  constructor
  · unfold basisTime dotTime innerTime foldTime
    polyfee
  · unfold basisLimit Cost.wordBits inverseBits basisWord innerWord foldWord dotBits
    polyfee

theorem growth_core (p : SmallDim s d) (w : Poly s n) (v : Poly s e) (h : Poly s t)
    (q : Poly s a) (u : Poly s b) :
    Affordable s (fun i => coreFee (d i) (n i) (e i) (t i) (a i) (b i)) := by
  have g := p.poly
  have f := growth_block p w v h (g.selected q u) (growth_pivot g q u)
  obtain ⟨a₀,a₁⟩ := growth_basis g q u
  obtain ⟨b₀,b₁⟩ := growth_inverse g u
  obtain ⟨c₀,c₁⟩ := growth_path g q u
  have r : Poly s (fun i => packetSlots (d i)) := by unfold packetSlots QPacket.count;polyfee
  exact ((f.scalar a₀ a₁ r).before b₁.time b₁ (b₁.add b₀) (g.mul g)).scalar c₀ c₁ r

end ECDLP.Numerics.Cost
