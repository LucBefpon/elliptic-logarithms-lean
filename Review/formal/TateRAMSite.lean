import Review.formal.TateRAMIdentify

/-!
# Uniform transfer from a raw scalar branch to the semantic finite chart
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec ECDLP.Tate.Schedule.LaurentReader
open ECDLP.FourierBox ECDLP.Laurent

structure Lab (I : Type) [Fintype I] [DecidableEq I] (p : Prime) where
  H : ℕ
  W : WeierstrassCurve.Affine p.K
  g : p.Kˣ
  i : p.K
  unit : 12*i=1
  d : Curve.Data I p.K
  sym : ∀ j k, d.cp j k = d.cp k j
  idx : I → ℕ
  lt : ∀ j, idx j < Fintype.card I
  inj : Function.Injective idx
  pos : 1≤H
  bound : 8*2^Fintype.card I < orderOf g
  independent : Path.Independent (Path.nodes g bound idx lt)

namespace Lab
variable {I : Type} [Fintype I] [DecidableEq I] {p : Prime} (c : Lab I p)
    {m : ℕ}

noncomputable def stage :=
  Path.make c.g c.H c.pos (Path.room6 _ c.bound) c.W c.i c.unit
noncomputable def nodes := Path.nodes c.g c.bound c.idx c.lt
noncomputable def chart := Clear.Chart.fromStage c.stage c.nodes c.d c.independent c.sym c.idx c.inj
noncomputable def feed (G : TableOracle) (u : Job I m) (s : I → Bool) :=
  u.output (asOracle G) (Job.branch c.stage c.nodes c.d s c.independent c.sym c.idx)

theorem identify (a : Axes I) (order : c.idx = rank a)
    (room : Schedule.Room p.K c.H) (s : I → Bool)
    (pick : Lattice.Picker I) (power : ℕ) (box : ℕ → p.K) (t : p.K) :
    let v := sheet p.q c.H c.W c.g (rank a) c.d s
    Clear.scalar pick power c.H (fun j => Jet.coeff (c.chart.branchWeight s j))
      (fun k => Jet.coeff ((c.chart.model s).env k)) box t =
      (∏ j, (v.w t j).run) * Clear.Stream.run (fun k => (v.env t k).run) pick ^ power *
        Inversion.atLabel c.H box t := by
  rw [←order]
  exact Uniform.identify room c.g c.pos c.bound c.idx c.lt c.inj c.W c.i c.unit c.d
    c.sym c.independent s pick power box t

theorem coefficient (a : Axes I) (order : c.idx = rank a) (fit : Fit I p.K c.H)
    (u : Job I m) (s : I → Bool) (counts : Counts u c.H p.q) (G : TableOracle) (j : ℕ) :
    Exec.eval (Exec.coefficient a c.H c.W c.g (rank a) c.d s u G j) = c.feed G u s j := by
  rw [←order]
  exact identify_box c.g c.pos c.bound c.idx c.lt c.inj c.W c.i c.unit c.d c.sym
    c.independent s fit a u counts G j

end Lab
end ECDLP.Tate.Uniform
