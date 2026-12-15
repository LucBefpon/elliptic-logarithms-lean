import Review.formal.TateRAMTransfer
import Review.formal.TateSuffixOrder
import Review.formal.GroupRAMVisit
import Review.formal.RAMJob

/-! # The two public precision plans and their ordered axes -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open ECDLP.Laurent ECDLP.FourierBox ECDLP.Tate.Schedule.LaurentReader ECDLP.Clear
open ECDLP.Parameters ECDLP.Clear.Radix ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
variable {ι : Type} {e : Env ι} {r : ι → Problem} {n D : ι → ℕ}
    {lo len : ∀ i, (r i).Digits} {G : TableOracle}

variable (w : Over Problem.env e r)
include w

theorem widthSize : Poly e.s (fun i => Parameters.width (r i).bits) :=
  w.poly (LaurentReader.Growth.width_poly Problem.scale)

theorem orderAxes : AxisE e (fun i => PublicGrid.orderAxis (dim (r i).bits)) :=
  ⟨(NatE.lit e 2).mul w.size.digitCount,w.digits.scale 2⟩

theorem logAxes : AxisE e (fun i => PublicGrid.logAxis (dim (r i).bits)) :=
  let a := orderAxes w
  ⟨a.len.add a.len,a.dim.add a.dim⟩

theorem singleLimits : LimitsE e (fun i => single (r i).bits allowance) := by
  let z := NatE.lit e
  let a := Bound.lit e.s.poly
  let l := ((z 2).mul w.size.digitWidth).add (z 9)
  let d := w.size.digitCount
  refine LimitsE.generate (orderAxes w)
    (((z 5).mul w.size.digitWidth).add (z 23))
    (((a 5).mul (widthSize w)).add (a 23))
    l (((a 2).mul (widthSize w)).add (a 9)) d w.digits.poly
    (l.mul d) w.size ?_ ?_
  · intro i
    rw [Fintype.card_fin]
    rfl
  exact (w.subexp (LaurentReader.Growth.limit Problem.scale)).down
    (fun i => le_max_left _ _)

theorem pairLimits : LimitsE e (fun i => pair (r i).bits allowance) := by
  let z := NatE.lit e
  let a := Bound.lit e.s.poly
  let l := ((z 2).mul w.size.digitWidth).add (z 9)
  let d := w.size.digitCount
  refine LimitsE.generate (logAxes w)
    (((z 5).mul w.size.digitWidth).add (z 23))
    (((a 5).mul (widthSize w)).add (a 23))
    l (((a 2).mul (widthSize w)).add (a 9)) d w.digits.poly
    (l.mul d) w.size ?_ ?_
  · intro i
    rw [Fintype.card_sum,Fintype.card_fin,show 2*dim (r i).bits+2*dim (r i).bits =
      4*dim (r i).bits from by omega]
    rfl
  exact (w.subexp (LaurentReader.Growth.limit Problem.scale)).down
    (fun i => le_max_right _ _)

variable (hn : NatE e n) (hD : NatE e D) (hlo : ZVecE e lo) (hlen : ZVecE e len)
    (rad : ∀ i, RadixData (r i).bits (r i).F.p (n i) (D i))
    (valid : ∀ i, ValidBox (D i) (lo i) (len i))
include hn hD hlo hlen rad valid

theorem orderPlan :
    Planned e (fun i => PublicGrid.orderAxis (dim (r i).bits))
      (fun i => single (r i).bits allowance)
      (fun i => orderJob (n i) (D i) (lo i) (len i)) :=
  ⟨singleLimits w,orderAxes w,
    MarkerProgram.orderJobE w.size.digitCount w.digits hn hD hlo hlen rad,
    fun _ => Suffix.order _,fun _ => rfl,
    fun i => ⟨n i,D i,⟨prepareOrder (Nat.succ_pos _) (rad i) (valid i)⟩⟩⟩

theorem logPlan :
    Planned e (fun i => PublicGrid.logAxis (dim (r i).bits))
      (fun i => pair (r i).bits allowance)
      (fun i => logJob (n i) (D i) (lo i) (len i)) :=
  ⟨pairLimits w,logAxes w,
    MarkerProgram.logJobE w.size.digitCount w.digits hn hD hlo hlen rad,
    fun _ => Suffix.logarithm _,fun _ => funext fun j => by cases j <;> rfl,
    fun i => ⟨n i,D i,⟨prepareLog (Nat.succ_pos _) (rad i) (valid i)⟩⟩⟩

end ECDLP.Tate.Uniform
