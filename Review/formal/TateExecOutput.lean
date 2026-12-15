import Review.formal.TateExecSample
import Review.formal.TateLaurentOutput

/-!
# One finite Laurent coefficient using explicit lists and ranges

A call to the histogram is made at the current label. No vector of
choices, field labels or expansion monomials is supplied to the program.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open LaurentReader
variable {I K : Type} [Field K] {H q d : ℕ}

abbrev Samples (K : Type) := ∀ a : Laurent.Gates, Laurent.Choice a → K → K

namespace Readings
variable (v : Readings I K) (axes : Axes I) (f : Samples K) (j : ℕ)

def one (a : Laurent.Gates) (b : Laurent.Choice a) : Code K :=
  Stream.extract v.q (fun s => v.atPoint axes s a b (f a b s)) j

def mono (a : Laurent.Gates) : Code K :=
  (Axes.choices a).loop false (v.one axes f j a)

def output (c : List Laurent.Gates) : Code K :=
  .loop false c.length fun i => v.mono axes f j (c.get i)

end Readings

variable [Fintype I] [Fact q.Prime] {V : Laurent.Inputs I (ZMod q) H}
    (v : Access V) (fit : Fit I (ZMod q) H) (axes : Axes I)
    (u : Laurent.Job I d) (h : Counts u H q) (o : FourierBox.Oracle) (j : ℕ)

noncomputable def labels (V : Laurent.Inputs I (ZMod q) H) (u : Laurent.Job I d)
    (o : FourierBox.Oracle) : Samples (ZMod q) :=
  fun a b => V.read o (FourierBox.layout d a) (Laurent.lower H a b u.lo)
    (Laurent.length H a b u.B) (u.expr a b)

theorem input_one (a : Laurent.Gates) (ha : a ∈ Marker.code u.tree) (b : Laurent.Choice a) :
    (v.one fit axes.register u h o j a ha b).code =
      (projectInputs v).one axes (labels V u o) j a b := by
  let f := labels V u o a b
  change Stream.extract (Fintype.card (ZMod q))
    (fun s => (v.atPoint fit axes.register s a b (h.rows a ha) f).code) j = _
  unfold Readings.one
  exact congrArg (fun g => Stream.extract (Fintype.card (ZMod q)) g j)
    (funext fun s => input_point v s fit axes a b (h.rows a ha) f)

theorem input_mono (a : Laurent.Gates) (ha : a ∈ Marker.code u.tree) :
    (v.mono fit axes.register u h o j a ha).code =
      (projectInputs v).mono axes (labels V u o) j a := by
  unfold Access.mono Readings.mono
  rw [←Axes.register_choices,Axes.code_sum]
  exact congrArg ((Axes.choices a).loop false) (funext (input_one v fit axes u h o j a ha))

theorem input_output :
    (v.output fit axes.register u h o j).code =
      (projectInputs v).output axes (labels V u o) j (Marker.code u.tree) := by
  let c := Marker.code u.tree
  exact congrArg (Code.loop false c.length)
    (funext fun i => input_mono v fit axes u h o j (c.get i) (c.get_mem i))

include fit h in
theorem output_verified (x : Readings I (ZMod q)) (f : Samples (ZMod q))
    (a : projectInputs v = x) (r : f = labels V u o) (t s : ℕ) (ht : 1 ≤ t) :
    let p := x.output axes f j (Marker.code u.tree)
    eval p = u.output o V j ∧ p.elapsed t ≤ (8*(q+2))^7828*t ∧ p.peak s ≤ 31313+s := by
  subst x f
  dsimp only
  rw [←input_output v fit _ u h, eval_eq]
  have k := v.output_budget fit axes.register u h o j t s ht
  unfold radix at k
  rw [ZMod.card] at k
  exact ⟨v.output_eq fit axes.register u h o j,k⟩

section
variable [DecidableEq I] {room : Room (ZMod q) H} {p : Path.Stage (ZMod q) H}
    {a : I → Path.Node (ZMod q)} (b : Branch room p a)
    (z : Curve.Data I (ZMod q)) (sign : I → Bool)
    (ha : Path.Independent a) (sym : ∀ i j, z.cp i j=z.cp j i)
    (rank : I → ℕ) (inj : Function.Injective rank)

include fit h in
theorem output_coefficient {n D : ℕ} (ok : FourierBox.Accurate o)
    (valid : u.Valid H n D) (bound : Laurent.allowance (Fintype.card I) H < q-1)
    (hj : j≤H) (f : Samples (ZMod q))
    (r : f = labels (Laurent.Job.branch p a z sign ha sym rank) u o) (t s : ℕ) (ht : 1 ≤ t) :
    let c := ((page b z sign).readings rank).output axes f j (Marker.code u.tree)
    eval c = Jet.coeff (∑ y ∈ Poisson.box u.lo u.B, Clear.total
      ((p.model a z sign ha sym rank inj).gate u.g (Laurent.indices u.x y)) u.tree) j ∧
      c.elapsed t ≤ (8*(q+2))^7828*t ∧ c.peak s ≤ 31313+s := by
  have e := output_verified (ofStage b z sign ha sym rank inj) fit axes u h o j _ f
    (raw_readings b z sign ha sym rank inj) r t s ht
  exact ⟨e.1.trans (u.output_spec o p a z sign ha sym rank inj ok valid bound hj),e.2⟩

end
end ECDLP.Tate.Schedule.Exec
