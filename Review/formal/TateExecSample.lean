import Review.formal.TateExecIndex
import Review.formal.TateLaurentSample

/-!
# Explicit finite labels and algebraic restoration

The reciprocal is taken in the truncated ring *before* evaluating its
representative at a sample. In particular this does not invert a sample
which may vanish despite the input series being a unit.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open LaurentReader
variable {I K : Type} [Field K] {H q : ℕ}

structure Readings (I K : Type) [Field K] where
  q : ℕ
  H : ℕ
  units : Laurent.Key I → Stream K
  c : Stream K
  r : Stream K

def Sheet.readings [DecidableEq I] (v : Sheet I K) (rank : I → ℕ) : Readings I K :=
  ⟨v.q,v.H,v.unit rank,v.u.c v.H v.nome,v.reciprocal⟩

namespace Readings
variable (v : Readings I K) (axes : Axes I) (s : K)

def pos (i : Laurent.Key I) : Code K := Stream.value v.H (v.units i) s
def neg (i : Laurent.Key I) : Code K := Stream.value v.H (Stream.inv v.q v.H (v.units i)) s
def cAt := Stream.value v.H v.c s
def rAt := Stream.value v.H v.r s
def scale : Code K :=
  .binary .mul (.unary (.pow 2) (v.rAt s)) (.unary (.pow 4) (v.cAt s))

def scalar (z : Marker.Gate) (k : Fin 4) : Code K :=
  match z with
  | .step _ _ => if k=3 then .unary .neg (v.cAt s) else v.cAt s
  | .right _ _ => if k=0 then .unary .neg (v.scale s) else .read 0
  | _ => if k=0 then v.scale s else .read 0

def restore : Code K :=
  axes.keys.loop true fun k => .unary (.pow (Laurent.cap v.H)) (v.neg s k)

def factor (a : Laurent.Gates) (b : Laurent.Choice a) :=
  (Axes.fin a.length).loop true fun i => v.scalar s (a.get i) (b i)

def atPoint (a : Laurent.Gates) (b : Laurent.Choice a) (t : K) : Code K :=
  .binary .mul (v.factor s a b) (.binary .mul (v.restore axes s) (.read t))

end Readings

variable [Fintype K] [DecidableEq K] {V : Laurent.Inputs I K H}

noncomputable def projectInputs (v : Access V) : Readings I K :=
  ⟨Fintype.card K,H,fun i => get (v.units i),get v.c,get v.r⟩

theorem raw_readings [Fintype I] [DecidableEq I] {room : Room K H}
    {p : Path.Stage K H} {a : I → Path.Node K} (b : Branch room p a)
    (d : Curve.Data I K) (sign : I → Bool) (ha : Path.Independent a)
    (sym : ∀ i j, d.cp i j=d.cp j i) (rank : I → ℕ) (inj : Function.Injective rank) :
    projectInputs (ofStage b d sign ha sym rank inj) = (page b d sign).readings rank := by
  unfold projectInputs Sheet.readings
  congr 1
  · exact funext (raw_unitAt b d sign ha sym rank inj)
  · exact raw_access b d sign ha sym rank inj .c
  exact raw_access b d sign ha sym rank inj .r

variable (v : Access V) (room : Room K H) (s : K)

theorem input_pos (i : Laurent.Key I) : (v.pos room s i).code = (projectInputs v).pos s i := rfl

theorem input_neg (i : Laurent.Key I) : (v.neg room s i).code = (projectInputs v).neg s i := by
  unfold Access.neg Readings.neg
  rw [get_value,get_inverse]
  rfl

variable [Fintype I] (fit : Fit I K H) (axes : Axes I)

theorem input_scalar (z : Marker.Gate) (k : Fin 4) :
    (v.scalar fit s z k).code = (projectInputs v).scalar s z k := by
  cases z <;> fin_cases k <;> rfl

theorem input_restore :
    (v.restore fit axes.register s).code = (projectInputs v).restore axes s := by
  unfold Access.restore Readings.restore
  rw [←Axes.register_keys,Axes.code_prod]
  apply congrArg (axes.keys.loop true)
  funext i
  exact congrArg (Code.unary (.pow (Laurent.cap H))) (input_neg v fit.room s i)

theorem input_factor (a : Laurent.Gates) (b : Laurent.Choice a) (h : a.length≤H) :
    (v.factor fit s a b h).code = (projectInputs v).factor s a b := by
  unfold Access.factor Readings.factor rows
  rw [←Axes.register_fin,Axes.code_prod]
  apply congrArg ((Axes.fin a.length).loop true)
  funext i
  exact input_scalar v s fit _ _

theorem input_point (a : Laurent.Gates) (b : Laurent.Choice a) (h : a.length≤H) (f : K → K) :
    (v.atPoint fit axes.register s a b h f).code =
      (projectInputs v).atPoint axes s a b (f s) := by
  unfold Readings.atPoint
  rw [←input_restore v s fit axes,←input_factor v s fit a b h]
  rfl

end ECDLP.Tate.Schedule.Exec
