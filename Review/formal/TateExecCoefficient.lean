import Review.formal.TateExecLaurent

/-!
# A finite coefficient sum, directly from arithmetic inputs

The raw program is independent of all quotient-ring representatives and
all finite enumerations other than the input axis numbering. Only the
semantic side of the theorem mentions the deformed rings.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open FourierBox Laurent LaurentReader
variable {I : Type} [DecidableEq I] {H q d n D m : ℕ} [Fact q.Prime]

def coefficient (axes : Axes I) (H : ℕ) (W : WeierstrassCurve.Affine (ZMod q))
    (root : ZMod q) (rank : I → ℕ) (z : Curve.Data I (ZMod q)) (sign : I → Bool)
    (u : Job I d) (g : TableOracle) (j : ℕ) : Code (ZMod q) :=
  let inputs := (sheet q H W root rank z sign).readings rank
  inputs.program axes u g j

variable [Fintype I] (axes : Axes I) (fit : Fit I (ZMod q) H)
    (root : (ZMod q)ˣ) (pos : 1 ≤ H) (bound : 8*2^m < orderOf root)
    (rank : I → ℕ) (lt : ∀ i, rank i<m) (inj : Function.Injective rank)
    (W : WeierstrassCurve.Affine (ZMod q)) (i : ZMod q) (unit : 12*i=1)
    (z : Curve.Data I (ZMod q)) (sign : I → Bool)
    (ha : Path.Independent (Path.nodes root bound rank lt))
    (sym : ∀ i j, z.cp i j=z.cp j i)
    (u : Job I d) (g : TableOracle) (j : ℕ)

include fit in
theorem coefficient_sum (ok : Accurate (asOracle g)) (valid : u.Valid H n D)
    (count : Counts u H q) (lim : allowance (Fintype.card I) H < q-1)
    (hj : j≤H) (t s : ℕ) (ht : 1≤t) :
    let p := Path.make root H pos (Path.room6 root bound) W i unit
    let a := Path.nodes root bound rank lt
    let model := p.model a z sign ha sym rank inj
    let c := coefficient axes H W root rank z sign u g j
    eval c = Jet.coeff (∑ y ∈ Poisson.box u.lo u.B,
      Clear.total (model.gate u.g (indices u.x y)) u.tree) j ∧
      c.elapsed t ≤ (8*(q+2))^7828*t ∧ c.peak s ≤ 31313+s := by
  let b := branch fit.room root pos bound rank lt W i unit
  let v := ofStage b z sign ha sym rank inj
  have e := hist_eq v fit axes u g
  have base : page b z sign = sheet q H W root rank z sign :=
    (raw_sheet z sign fit.room root pos bound rank lt W i unit).trans (by rw [ZMod.card])
  have h : projectInputs v = (page b z sign).readings rank := raw_readings b z sign ha sym rank inj
  rw [h] at e
  dsimp only
  unfold coefficient
  rw [←base]
  exact output_coefficient fit axes u count (asOracle g) j b z sign ha sym rank inj
    ok valid lim hj _ e t s ht

end ECDLP.Tate.Schedule.Exec
