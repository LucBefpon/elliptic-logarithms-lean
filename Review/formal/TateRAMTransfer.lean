import Review.formal.TateRAMPlan

/-!
# Uniform transfer on a public grid

The box may be asked about an exceptional point or about an argument
outside the target subgroup. The construction concerns the exact value
of the total formula. Its resource proof needs no promise on that value.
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

namespace Planned
variable (h : Planned e a P u)
include h

theorem laboratory (bank : BankE e F) (curve : CurveE e (F:=F) W)
    (pub : PublicE e (F:=F) a d) (fit : ∀ i, Fits (P i) (F i))
    (sym : ∀ i j k, (d i).cp j k = (d i).cp k j)
    (prime : PrimeE e (fun i => primeOf (v i)))
    (value : Elem e (p:=fun i => primeOf (v i)) z) :
    LabE e (p:=fun i => primeOf (v i)) a
      (fun i => lab (P i) (F i) (fit i) (W i) (d i) (sym i) (v i) (z i))
      u (fun i => (P i).pick) (fun i => (P i).power) where
  data := ⟨prime,h.precision,h.height⟩
  axis := h.axis
  job := h.job
  exponent := h.exponent
  time := h.power
  ordered := h.ordered
  order := h.order
  fit i := by
    obtain ⟨_,_,⟨r⟩⟩ := h.ready i
    exact r.fit (v i)
  counts i := by
    obtain ⟨_,_,⟨r⟩⟩ := h.ready i
    exact Counts.make r.valid r.dep r.leaves (Prepared.many (v i))
  valid i := by
    obtain ⟨N,D,⟨r⟩⟩ := h.ready i
    exact ⟨N,D,r.valid⟩
  sheet {_} {_} {r} w s t :=
    (h.lift w).sheet (v:=fun i => v (r i)) (bank.lift w) (CurveE.over curve w)
      (pub.lift w) (fun i => fit (r i)) (prime.lift w) (value.lift w) t

variable {X Y : ∀ i, (W i).Point} {A : ∀ i, (I i → ℤ) →+ RankTwo.Index}

theorem samples (oracle : OracleE G) (bank : BankE e F) (curve : CurveE e (F:=F) W)
    (pub : PublicE e (F:=F) a (fun i => Curve.publicData (X i) (Y i) (A i)))
    (fit : ∀ i, Fits (P i) (F i)) :
    SamplesE e (cut:=fun i => (P i).cut) (b:=fun i => (P i).bits)
      (fun i v z =>
        let L := presentation (P i) (F i) (fit i)
        ((P i).table L (X i) (Y i) (A i) v z).finish (P i).pick (P i).power
          ((P i).feed (asOracle G) L (X i) (Y i) (A i) (u i) v z)) := by
  refine ⟨h.cut,h.bits,h.time,?_⟩
  intro κ f r w v prime z value
  exact ((h.lift w).laboratory (v:=v) (bank.lift w) (CurveE.over curve w) (pub.lift w)
    (fun i => fit (r i)) (fun i => Clear.symmetric (X (r i)) (Y (r i)) (A (r i)))
    prime value).finish oracle

theorem evaluate (oracle : OracleE G) (bank : BankE e F) (curve : CurveE e (F:=F) W)
    (pub : PublicE e (F:=F) a (fun i => Curve.publicData (X i) (Y i) (A i)))
    (fit : ∀ i, Fits (P i) (F i)) :
    FieldE e (F:=F) (fun i =>
      let L := presentation (P i) (F i) (fit i)
      (P i).evaluate L (F i).p (X i) (Y i) (A i)
        ((P i).feed (asOracle G) L (X i) (Y i) (A i) (u i))) :=
  (h.samples oracle bank curve pub fit).evaluate bank bank.root h.width

end Planned
end ECDLP.Tate.Uniform
