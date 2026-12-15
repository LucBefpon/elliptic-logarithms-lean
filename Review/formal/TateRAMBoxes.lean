import Review.formal.TateRAMRadix
import Review.formal.GroupPolynomialComplete

/-!
# Uniform construction of the full mathematical box backend

Both resource statements are unconditional on the input points. The
only external evaluator is a uniform program for admissible numerical
tables. The separate correctness theorem applies once accuracy has
also been proved.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open ECDLP.Laurent ECDLP.FourierBox ECDLP.Tate.Schedule.LaurentReader ECDLP.Clear
open ECDLP.Parameters ECDLP.Clear.Radix ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
variable {ι : Type} {e : Env ι} {r : ι → Problem} {n D : ι → ℕ}
    {lo len : ∀ i, (r i).Digits} {G : TableOracle}

noncomputable def boxes (G : TableOracle) : Boxes :=
  fun i => Radix.built (asOracle G) (PolynomialField.basis i.F.c) i.F.p i.W

theorem halfPoint (w : Over Problem.env e r) {P : ∀ i, (r i).W.Point}
    (a : PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) P)
    (hn : NatE e n) (pos : ∀ i, 0 < n i) :
    PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W)
      (fun i => Signed.half (n i) (P i)) :=
  w.bank.pointMul w.curve ((NatE.lit e 2).modularInverse hn pos) a

theorem boxPlan (oracle : OracleE G) : BoxPlan (boxes G) where
  order := by
    intro ι e r w n D t P lo len point hn hD hlo hlen rad valid
    have half := halfPoint w point hn (fun i => (rad i).positive)
    have pub := w.bank.publicOrder w.curve half half w.digits.poly hD
    exact (orderPlan w hn hD hlo hlen rad valid).evaluate oracle w.bank w.curve pub
      (fun i => ⟨(r i).base,(r i).degree⟩)
  logarithm := by
    intro ι e r w n D t P Q lo len first second hn hD hlo hlen rad valid
    have a := halfPoint w first hn (fun i => (rad i).positive)
    have b := halfPoint w second hn (fun i => (rad i).positive)
    have pub := w.bank.publicLog w.curve a b w.size.digitCount w.digits.poly hD
    exact (logPlan w hn hD hlo hlen rad valid).evaluate oracle w.bank w.curve pub
      (fun i => ⟨(r i).base,(r i).degree⟩)

theorem exactBoxes (accuracy : FourierBox.Accurate (asOracle G)) (i : Problem) :
    ExactBoxes i.F.p (boxes G i) :=
  Radix.exact _ _ (Nat.succ_pos _) accuracy

end ECDLP.Tate.Uniform
