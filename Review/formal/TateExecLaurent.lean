import Review.formal.TateExecFrequency
import Review.formal.TateLaurentAdmissible

/-!
# Finite Laurent output and its scalar operation account

The raw output has neither an implicit jet argument nor a hidden finite
enumeration argument. The price here is in the existing scalar-instruction
model. Arithmetic realization of the operations in a bit-machine model
is a separate question.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open LaurentReader FourierBox Laurent
variable {I : Type} {H n D q d : ℕ} [Fact q.Prime]

def Readings.program (v : Readings I (ZMod q)) (axes : Axes I) (u : Job I d)
    (g : TableOracle) (j : ℕ) : Code (ZMod q) :=
  v.output axes (v.hist axes u g) j (Marker.code u.tree)

variable [Fintype I] {V : Inputs I (ZMod q) H} {w : Budget}
    {u : Job I w.dim} {g : TableOracle}
    (c : Batch w g V u n D) (axes : Axes I) (j : ℕ)

theorem charge_one (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a) :
    (c.one j a ha b).code =
    (c.v.one c.fit c.enum u c.count (asOracle g) j a ha b).code := by
  have e : (fun s => (c.scalar s a ha b).val) = labels V u (asOracle g) a b :=
    funext fun s => (c.scalar s a ha b).ok
  unfold Batch.one
  rw [e]
  rfl

theorem charge_mono (a : Gates) (ha : a ∈ Marker.code u.tree) :
    (c.mono j a ha).code =
    (c.v.mono c.fit c.enum u c.count (asOracle g) j a ha).code :=
  congrArg (Code.loop false (Fintype.card (Choice a)))
    (funext fun i => charge_one c j a ha (choices a i))

theorem charge_outer :
    (c.outer j).code = (c.v.output c.fit c.enum u c.count (asOracle g) j).code :=
  let l := Marker.code u.tree
  congrArg (Code.loop false l.length)
    (funext fun i => charge_mono c j (l.get i) (l.get_mem i))

theorem program_eq (e : c.enum = axes.register) :
    (projectInputs c.v).program axes u g j = (c.outer j).code := by
  unfold Readings.program
  rw [charge_outer,e,input_output,hist_eq c.v c.fit]

theorem program_cost (x : Readings I (ZMod q)) (hx : projectInputs c.v = x)
    (e : c.enum = axes.register) :
    let p := x.program axes u g j
    eval p = u.output (asOracle g) V j ∧
      p.elapsed (w.cost 7847) ≤ w.cost 15675 ∧
      p.peak (w.space+(31465+w.reserve)) ≤ w.space+(62778+w.reserve) ∧
      q ≤ w.height := by
  subst x
  dsimp only
  rw [program_eq c axes j e,eval_eq]
  exact ⟨c.outer_eq j,(c.result j).time_le,(c.result j).space_le,(c.result j).mag_le⟩

variable (s : ZMod q) (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a)
    {l k : ℕ} (hl : l ≤ Laurent.labels I H q) (hk : k < period I H q)

include ha hl hk in
theorem program_table :
    let f := (projectInputs c.v).freq axes u s a b ∘ pull (layout w.dim a)
    vectorize f (period I H q) l k =
      Probe.table (c.probes s a ha b) (c.index_bound hl) (c.freq_bound hk) (period_le c.fit) := by
  dsimp only
  rw [freq_eq c.v c.fit]
  exact table_eq _ _ _ _

include ha hl hk in
theorem program_admissible :
    let f := (projectInputs c.v).freq axes u s a b ∘ pull (layout w.dim a)
    Admissible w.dim w.scans (lower H a b u.lo ∘ (layout w.dim a).symm)
      (length H a b u.B ∘ (layout w.dim a).symm) (period I H q)
      (summarize f (period I H q) l k) := by
  dsimp only
  rw [freq_eq c.v c.fit,summarize_eq]
  have t := c.admissible s a ha b hl hk
  rw [Probe.phase_eq] at t
  exact t

end ECDLP.Tate.Schedule.Exec
