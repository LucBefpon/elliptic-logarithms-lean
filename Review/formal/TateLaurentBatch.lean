import Review.formal.TateLaurentBudget

/-!
# Supplies for one Laurent batch
Neither point membership nor any nonvanishing condition is used. The
validity assumption concerns the input box, gate list and scalar sizes.
The generator and positive sample reads in the frequency program come
from actual lower-level runs.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Integer Laurent FourierBox
noncomputable section
variable {w : Budget} {I : Type} [Fintype I] {q H n D : Nat} [Fact q.Prime]
  {g : TableOracle} {u : Job I w.dim} {V : Inputs I (ZMod q) H}

structure Batch (w : Budget) (g : TableOracle) (V : Inputs I (ZMod q) H)
    (u : Job I w.dim) (n D : Nat) where
  oracle : Accurate (asOracle g)
  v : Access V
  enum : Transfer.Enumeration I
  fit : Fit I (ZMod q) H
  lim : q≤w.scans
  size : 3*w.dim≤H
  valid : u.Valid H n D
  narrow : ∀ j i, (u.x j i).Bounded (D+3)
  count : Counts u H q
  dep : u.tree.depthOK w.dim
  leaves : u.tree.leaves≤2*w.dim

namespace Run

def generator (w : Budget) (h : q≤w.scans) : Run w 12 72 (Aux.base q) :=
  let r := integer w 0 0 (base (P:=0) h) small (Nat.zero_le _) (by decide)
  { r with
    val := (r.val:ZMod q)
    ok := by rw [r.ok]; simp }

end Run

namespace Batch
variable (c : Batch w g V u n D) (s : ZMod q)

include c in
theorem range : H+4≤q := by
  have e := c.fit.room.loops
  rw [ZMod.card] at e
  exact e

include c in
theorem shape (a : Gates) (ha : a ∈ Marker.code u.tree) :
    w.dim+a.length*4≤w.width ∧ w.dim+a.length*4≤work q := by
  have := Marker.length_bound u.tree c.dep a ha
  have := c.leaves
  have := c.size
  have := c.range
  have := five (q:=q)
  unfold Budget.width
  omega

def sample (i : Key I) : Run w 7815 31285 ((V.pos i).eval s) :=
  Run.scalar w 12 72 (c.v.pos c.fit.room s i) c.lim

def freq {J : Type} {e : Vec J → Laurent.Word I} {y : Vec J}
    (r : Probe.Vector (work q) 11 567 (e y)) :
    Probe.Cost (work q) 15 1186 (V.freq e s y) := by
  have k := c.fit.keys
  have m := c.fit.cap
  rw [ZMod.card] at k m
  let a := (Run.generator w c.lim).val
  let z := fun i => (c.sample s i).val
  let l := Register.nat (p:=0) (cap H) (m.trans small)
  let t := ((log (P:=0) small a s).mul (r (.inl false)))
  have eq : index H e (Aux.log a s) (fun i => Aux.log a (z i)) y=V.freq e s y := by
    simp only [a,z,Run.ok,Inputs.freq]
  refine Register.cast eq ?_
  exact t.add (Register.table (keys c.enum) (k.trans small)
    (f:=fun i => (Aux.log a (z i):Int)*((cap H:Int)+e y i))
    (fun i => (log small a (z i)).mul (l.add (r i))))

variable (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a)

def probes : Probe.Probes (work q) (Probe.form V s u a b) := by
  intro y hy
  have l := c.range
  have z := c.size
  exact c.freq s (e:=u.expr a b) (y:=pull (layout w.dim a) y)
    (Probe.expr u c.valid ((show H≤q by omega).trans small)
      ((show w.dim≤q by omega).trans small) c.narrow ha b _ (fun _ => hy _))

end Batch
end
end ECDLP.Tate.Schedule.LaurentReader
