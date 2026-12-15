import Review.formal.LaurentFrequency
import Review.formal.LiftTransfer

/-!
# All unscaled Laurent coefficients for a public tree
The two outer sums enumerate a short list of products and four choices
per gate, respectively. No coefficient vector is returned.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open MathProofs.EllipticThreshold.ThetaMarker ECDLP.Tate Finset
noncomputable section

variable {I K : Type} [Field K] {d H n D q : ℕ} [Fact q.Prime]

def coeffHom (K : Type) [Field K] (H j : ℕ) : Jet K H →+ K :=
  (Polynomial.lcoeff K j).toAddMonoidHom.comp
    (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (H+1) (R:=K))).toAddMonoidHom

structure Job (I : Type) (d : ℕ) where
  lo : Vec (Fin d)
  B : Vec (Fin d)
  g : Vec I
  x : ℕ → I → LinearIndex (Fin d)
  tree : Tree

namespace Job
variable (u : Job I d)

def expr (a : Gates) (b : Choice a) := entry u.g (indices u.x) a b

structure Valid (H n D : ℕ) : Prop where
  size : ∀ i, 0 ≤ u.lo i ∧ 0 < u.B i ∧ u.lo i+u.B i ≤ D
  small : ∀ a ∈ Marker.code u.tree, Small a H n D
  hg : ∀ i, Tiny H 1 (u.g i)
  hx : ∀ v ∈ Poisson.box u.lo u.B, ∀ j i, Tiny H 1 (indices u.x v j i)

variable [Fintype I] (o : FourierBox.Oracle) (V : Inputs I (ZMod q) H)

def one (a : Gates) (b : Choice a) (j : ℕ) :=
  V.extract o (FourierBox.layout d a) (lower H a b u.lo) (length H a b u.B)
    (u.expr a b) a b j

def monomial (a : Gates) (j : ℕ) := ∑ b : Choice a, u.one o V a b j

def output (j : ℕ) := ((Marker.code u.tree).map (fun a => u.monomial o V a j)).sum

theorem one_spec (ok : FourierBox.Accurate o) (h : u.Valid H n D)
    (room : allowance (Fintype.card I) H < q-1) (a : Gates) (ha : a ∈ Marker.code u.tree)
    (b : Choice a) {j : ℕ} (hj : j ≤ H) :
    u.one o V a b j =
    coeffHom (ZMod q) H j (factor V.c V.r a b *
      ∑ y ∈ region u.lo u.B H a b, value V (u.expr a b y)) :=
  V.extract_eq o _ _ _ _ ok (fun i => ((h.small a ha).shape h.size b i).2.1)
    (degree_entry _ _ _ _) (fun _ hy => entry_integral _ _ hy)
    (fun _ hy => (h.small a ha).on_box h.hg h.hx hy) a b (h.small a ha).len room hj

variable [DecidableEq I] (p : Path.Stage (ZMod q) H) (a : I → Path.Node (ZMod q))
    (z : Curve.Data I (ZMod q)) (s : I → Bool)
    (ha : Path.Independent a) (sym : ∀ i j, z.cp i j=z.cp j i)
    (rank : I → ℕ) (inj : Function.Injective rank)

def branch := inputs p (p.args a z.X s) ((p.alignment a z s ha sym).matrix Tate.Path.inv Tate.Path.inv_eq rank)

theorem monomial_spec (ok : FourierBox.Accurate o) (h : u.Valid H n D)
    (room : allowance (Fintype.card I) H < q-1) (v : Gates) (hv : v ∈ Marker.code u.tree)
    {j : ℕ} (hj : j ≤ H) :
    u.monomial o (branch p a z s ha sym rank) v j =
    coeffHom (ZMod q) H j (∑ y ∈ Poisson.box u.lo u.B, Clear.product
      ((p.model a z s ha sym rank inj).gate u.g (indices u.x y)) v) := by
  let X := (p.alignment a z s ha sym).matrix Tate.Path.inv Tate.Path.inv_eq rank
  let U := p.args a z.X s
  change _ = coeffHom (ZMod q) H j
    (∑ y ∈ Poisson.box u.lo u.B, Clear.product (Clear.read
     ((p.alignment a z s ha sym).net Tate.Path.inv Tate.Path.inv_eq rank) (Curve.cubic p.target)
        u.g (indices u.x y)) v)
  rw [box_eq (p.alignment a z s ha sym) Tate.Path.inv Tate.Path.inv_eq rank u.g (indices u.x),map_sum]
  apply sum_congr rfl
  intro b _
  rw [one_spec _ _ _ ok h room _ hv _ hj]
  apply congrArg (coeffHom _ _ _)
  apply congrArg ((factor p.t.c p.r v b) * ·)
  exact sum_congr rfl (fun y hy => value_eq p U X (entry_integral _ _ hy))

theorem output_spec (ok : FourierBox.Accurate o) (h : u.Valid H n D)
    (room : allowance (Fintype.card I) H < q-1) {j : ℕ} (hj : j ≤ H) :
    u.output o (branch p a z s ha sym rank) j =
    Jet.coeff (∑ y ∈ Poisson.box u.lo u.B, Clear.total
      ((p.model a z s ha sym rank inj).gate u.g (indices u.x y)) u.tree) j := by
  change _ = coeffHom (ZMod q) H j _
  unfold output Clear.total
  generalize eq : Marker.code u.tree = l
  have sub : ∀ v ∈ l, v ∈ Marker.code u.tree := by rw [eq];simp
  clear eq
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.sum_cons]
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,map_add]
    rw [monomial_spec _ _ _ _ _ _ _ _ _ _ ok h room v (sub v (by simp)) hj,
      ih (fun x hx => sub x (by simp [hx]))]

end Job
end
end ECDLP.Laurent
