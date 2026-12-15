import Review.formal.TateRAMLimits
import Review.formal.GroupRAMCurve
import Review.formal.GroupRAMPublic

/-!
# The precision plan and the scalar path reader

The data on a sheet are public coefficient callbacks. Only a single
auxiliary sample is active. No table of entire deformations is passed
as part of a machine input.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open ECDLP.Laurent ECDLP.FourierBox ECDLP.Tate.Schedule.LaurentReader ECDLP.Clear
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I : ι → Type} [∀ i, Fintype (I i)] {a : ∀ i, Axes (I i)}
    {P : ∀ i, Plan (I i)} {m b : ι → ℕ}
open ECDLP.GroupReduction
variable [∀ i, DecidableEq (I i)]
    {u : ∀ i, Job (I i) (P i).d}
    {F : ι → Extension} {W : ∀ i, WeierstrassCurve.Affine (F i).K}
    {d : ∀ i, Curve.Data (I i) (F i).K} {s : ∀ i, I i → Bool}
    {v : ∀ i, (P i).Prime} {z : ∀ i, (v i).F}
    {G : TableOracle}
noncomputable section

section
variable {J : Type} [Fintype J] [DecidableEq J] (p : Plan J) (E : Extension)

omit [DecidableEq J] in
def Fits (p : Plan J) (E : Extension) : Prop := E.p ≤ 2^p.n ∧ E.degree ≤ p.n

def presentation (h : Fits p E) : BasisLift E.K p.n :=
  PolynomialField.lift E.c h.1 h.2

def lab (h : Fits p E) (W : WeierstrassCurve.Affine E.K) (d : Curve.Data J E.K)
    (sym : ∀ i j, d.cp i j=d.cp j i) (v : p.Prime) (z : v.F) :
    Lab J (primeOf v) where
  H := p.H
  W := p.curve (presentation p E h) v z W
  g := Aux.generator v.q
  i := (12:v.F)⁻¹
  unit := p.invertible v
  d := p.data (presentation p E h) v z d
  sym i j := congrArg (p.reduce (presentation p E h) v z) (sym i j)
  idx := p.rank
  lt := p.lt
  inj := p.inj
  pos := Nat.succ_pos _
  bound := p.order v
  independent := p.independent v
end

structure Planned (e : Env ι) {I : ι → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] (a : ∀ i, Axes (I i)) (P : ∀ i, Plan (I i))
    (u : ∀ i, Job (I i) (P i).d) : Prop extends LimitsE e P where
  axis : AxisE e a
  job : JobE e a u
  ordered : ∀ i, Suffix.Ordered (a i) (P i).pick
  order : ∀ i, (P i).rank = rank (a i)
  ready : ∀ i, ∃ N D, Nonempty (Prepared (P i) (u i) N D)

namespace Planned
variable (h : Planned e a P u)
include h

theorem lift (w : Over e f r) :
    Planned f (fun j => a (r j)) (fun j => P (r j)) (fun j => u (r j)) :=
  ⟨h.toLimitsE.lift w,h.axis.lift w,h.job.lift w,fun i => h.ordered (r i),
    fun i => h.order (r i),fun i => h.ready (r i)⟩

theorem sheet (bank : BankE e F) (curve : CurveE e (F:=F) W)
    (pub : PublicE e (F:=F) a d) (fit : ∀ i, Fits (P i) (F i))
    (prime : PrimeE e (fun i => primeOf (v i)))
    (value : Elem e (p:=fun i => primeOf (v i)) z)
    (sign : IndexE e (fun i => (a i).signs) s) :
    SheetE e (fun i => primeOf (v i)) (fun i => (P i).H)
      (fun i => (P i).curve (presentation (P i) (F i) (fit i)) (v i) (z i) (W i))
      (fun i => (Aux.generator (v i).q).val) a
      (fun i => (P i).data (presentation (P i) (F i) (fit i)) (v i) (z i) (d i)) s where
  toPrecision := ⟨prime,h.precision,h.height⟩
  root := prime.base
  w₁ := source (u:=v) bank (CurveE.a₁ curve) value
  w₂ := source (u:=v) bank (CurveE.a₂ curve) value
  w₃ := source (u:=v) bank (CurveE.a₃ curve) value
  w₄ := source (u:=v) bank (CurveE.a₄ curve) value
  w₆ := source (u:=v) bank (CurveE.a₆ curve) value
  axis := h.axis
  signs := sign
  readX {_} {_} {r} w j hj :=
    source (u:=fun i => v (r i)) (bank.lift w) (pub.X w j hj.ord) (value.lift w)
  readY {_} {_} {r} w j hj :=
    source (u:=fun i => v (r i)) (bank.lift w) (pub.Y w j hj.ord) (value.lift w)
  readC {_} {_} {r} w j hj :=
    source (u:=fun i => v (r i)) (bank.lift w) (pub.c w j hj.ord) (value.lift w)
  readCP {_} {_} {r} w j hj k hk :=
    source (u:=fun i => v (r i)) (bank.lift w) (pub.cp w j hj.ord k hk.ord) (value.lift w)

end Planned
end
end ECDLP.Tate.Uniform
