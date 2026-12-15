import Review.formal.TateRAMLabels
import Review.formal.TateLaurentPlan

/-!
# Pointwise link to the finite chart and arbitrary coefficient feeds

These are identities of programs on every signed branch, including
off-promise inputs. No accuracy estimate or membership test is used.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec ECDLP.Tate.Schedule.LaurentReader
open ECDLP.FourierBox ECDLP.Clear ECDLP.Laurent
variable {I : Type} [Fintype I] [DecidableEq I] {q H m d : ℕ} [Fact q.Prime]
    (room : Schedule.Room (ZMod q) H) (root : (ZMod q)ˣ) (pos : 1≤H)
    (bound : 8*2^m < orderOf root)
    (r : I → ℕ) (lt : ∀ i, r i<m) (inj : Function.Injective r)
    (W : WeierstrassCurve.Affine (ZMod q)) (i : ZMod q) (unit : 12*i=1)
    (z : Curve.Data I (ZMod q)) (sym : ∀ i j, z.cp i j=z.cp j i)
    (ha : Path.Independent (Path.nodes root bound r lt)) (s : I → Bool)

include room in
theorem identify (pick : Lattice.Picker I) (power : ℕ) (box : ℕ → ZMod q) (t : ZMod q) :
    let p := Path.make root H pos (Path.room6 _ bound) W i unit
    let a := Path.nodes root bound r lt
    let chart := Chart.fromStage p a z ha sym r inj
    let v := sheet q H W root r z s
    Clear.scalar pick power H (fun j => Jet.coeff (chart.branchWeight s j))
      (fun k => Jet.coeff ((chart.model s).env k)) box t =
      (∏ j, (v.w t j).run) * Clear.Stream.run (fun k => (v.env t k).run) pick ^ power *
        Inversion.atLabel H box t := by
  let b := Schedule.branch room root pos bound r lt W i unit
  have base : page b z s = sheet q H W root r z s :=
    (raw_sheet z s room root pos bound r lt W i unit).trans (by rw [ZMod.card])
  intro p a chart v
  have w (j : I) : (v.w t j).run =
      Inversion.atLabel H (Jet.coeff (chart.branchWeight s j)) t := by
    unfold v
    rw [←base, ←raw_w b z s ha sym r inj,Inversion.label_eq]
    exact (b.sample z s ha sym r inj (.weight j) t).correct
  have env (k : Clear.Key I) : (v.env t k).run =
      Inversion.atLabel H (Jet.coeff ((chart.model s).env k)) t := by
    unfold v
    rw [←base, ←raw_env b z s ha sym r inj,Inversion.label_eq]
    exact (b.sample z s ha sym r inj (.env k) t).correct
  simp only [Clear.scalar,w,env]

include inj in
theorem identify_box (fit : Fit I (ZMod q) H)
    (a : Axes I) (u : Job I d) (counts : Counts u H q) (G : TableOracle) (j : ℕ) :
    let p := Path.make root H pos (Path.room6 _ bound) W i unit
    let x := Path.nodes root bound r lt
    Exec.eval (Exec.coefficient a H W root r z s u G j) =
      u.output (asOracle G) (Job.branch p x z s ha sym r) j := by
  let b := Schedule.branch fit.room root pos bound r lt W i unit
  let v := ofStage b z s ha sym r inj
  have e := hist_eq v fit a u G
  have base : page b z s = sheet q H W root r z s :=
    (raw_sheet z s fit.room root pos bound r lt W i unit).trans (by rw [ZMod.card])
  have k := raw_readings b z s ha sym r inj
  rw [k] at e
  dsimp only
  unfold Exec.coefficient Readings.program
  rw [←base]
  exact (output_verified v fit a u counts (asOracle G) j _ _ k e 1 1 le_rfl).1
end ECDLP.Tate.Uniform
