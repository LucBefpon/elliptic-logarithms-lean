import Review.formal.TateLazyQuery

/-!
# Tree-free clearing through signed reconstruction
The integer program reads the field result of the tree-free query.
Equality of the supplied numerators gives equality of the two integer
programs. Their charged field readers have the same upper envelope.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open Clear Transfer LaurentReader Integer Finset
noncomputable section
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (p : Plan I) (enum : Enumeration I) (L : BasisLift R p.n)
    (W : WeierstrassCurve.Affine R) (d : Curve.Data I R)
    (sym : ∀ i j, d.cp i j=d.cp j i) (box : BoxFeeds I p.cut p.bits)
    {char : Nat} (hp : 0<char) (z : Price) (hi : Fintype.card I≤4*p.d)

theorem code_ext {N p cut : Nat} (h : 0<p) {f g : Nat → Int}
    (a : ∀ i<N, (f i).natAbs≤N) (b : ∀ i<N, (g i).natAbs≤N) (e : f=g) :
    (reconstruct a cut h).code=(reconstruct b cut h).code := by subst g; rfl

def coefficient (j : Nat) : Program :=
  let f := fun q => (readPrime p enum L W d sym box char z hi j q).val
  let h : ∀ q<p.scans, (f q).natAbs≤p.scans := fun q hq => by
    rw [show f q=_ from readPrime_eq p enum L W d sym box char z hi j q]
    exact read_small p enum L W d sym box j q hq
  (reconstruct h p.cut hp).code

theorem coefficient_eq (j : Nat) : coefficient p enum L W d sym box hp z hi j=
    (Transfer.register p enum L W d sym box char hp j).code := by
  let f := fun q => (readPrime p enum L W d sym box char z hi j q).val
  let g := fun q => (Transfer.read p enum L W d sym box j q).val
  have e : f=g := funext (readPrime_eq p enum L W d sym box char z hi j)
  have b : ∀ i<p.scans, (g i).natAbs≤p.scans := read_small p enum L W d sym box j
  have a : ∀ i<p.scans, (f i).natAbs≤p.scans := by rw [e]; exact b
  simp only [coefficient,Transfer.register,Register.cast]
  exact code_ext (cut:=p.cut) hp a b e

def execute :=
  horner L.alpha (fun j => (coefficient p enum L W d sym box hp z hi j).run) (p.bits+1) 0

def time (t : Nat) :=
  t+∑ j ∈ range (p.bits+1),
    ((coefficient p enum L W d sym box hp z hi j).elapsed (readerTime p.scans t)+3*t)

def spaceTransfer (s : Nat) :=
  8+max s ((range (p.bits+1)).sup (fun j =>
    (coefficient p enum L W d sym box hp z hi j).peak (Transfer.live I+s+40)))

theorem bounds (t s : Nat) (ht : 1≤t) :
    execute p enum L W d sym box hp z hi =
      Clear.transfer char L.alpha p.pick p.power (p.charts L W d sym) box ∧
    time p enum L W d sym box hp z hi t≤fan p.scans^7844*t ∧
    spaceTransfer p enum L W d sym box hp z hi s≤Transfer.live I+s+180 ∧
    ∀ j, (coefficient p enum L W d sym box hp z hi j).magnitude≤Integer.size p.scans char^274 := by
  simp only [execute,time,spaceTransfer,coefficient_eq]
  exact Transfer.bounds p enum L W d sym box char hp t s ht

end
end ECDLP.Tate.Schedule.Lazy
