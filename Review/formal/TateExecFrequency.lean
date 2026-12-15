import Review.formal.TateExecTable
import Review.formal.TateLaurentRead

/-!
# Finite computation of the signed frequency

The sums over the data axes and the Laurent keys use explicit arithmetic
numberings. The prime-field generator scans only its auxiliary field.
The signed index is evaluated without clipping off-box probe values.
-/
namespace ECDLP.Tate.Schedule.Exec
set_option autoImplicit false
open LaurentReader FourierBox Laurent
variable {I A : Type} {H q d : ℕ}

def Axes.total [AddCommMonoid A] (a : Axes I) (f : I → A) :=
  sum (fun i => f (a.enum i))

theorem Axes.total_eq [Fintype I] [AddCommMonoid A] (a : Axes I) (f : I → A) :
    a.total f = ∑ i, f i := by
  rw [total,sum_eq]
  exact Fintype.sum_equiv a.enum _ _ (fun i => rfl)

variable [Fact q.Prime]

namespace Readings
variable (v : Readings I (ZMod q)) (axes : Axes I)

def range := Deform.bound axes.keys.size (cap v.H) (q-1)

def positive (s : ZMod q) (i : Key I) := eval (v.pos s i)

def count (s : ZMod q) := axes.keys.total fun i =>
  if ((v.positive s i).val:ℤ)=0 then (1:ℤ) else 0

def freq (u : Job I d) (s : ZMod q) (a : Gates) (b : Choice a) (y : Vec (Ax (Fin d) a)) : ℤ :=
  let g := Aux.base q
  let w := expression u a b y
  (Aux.log g s:ℤ)*order w + axes.keys.total fun i =>
    (Aux.log g (v.positive s i):ℤ) * ((cap v.H:ℤ) + w i)

def term (u : Job I d) (g : TableOracle) (a : Gates) (b : Choice a) (s : ZMod q) (j k : ℕ) :=
  let e := layout d a
  transmit g (lower v.H a b u.lo ∘ e.symm) (length v.H a b u.B ∘ e.symm)
    (2*v.range axes + 1) (v.freq axes u s a b ∘ pull e) j k

def hist (u : Job I d) (g : TableOracle) : Samples (ZMod q) :=
  fun a b s =>
    if v.count axes s = 0 then
      Deform.sampleSum (v.range axes) (Aux.base q) 16 (v.term axes u g a b s)
    else 0

end Readings

variable [Fintype I] {V : Inputs I (ZMod q) H}
    (v : Access V) (fit : Fit I (ZMod q) H) (axes : Axes I)
    (u : Job I d) (g : TableOracle) (a : Gates) (b : Choice a) (s : ZMod q)

theorem range_eq : (projectInputs v).range axes = Laurent.labels I H q := by
  unfold Readings.range Laurent.labels
  rw [Finset.card_univ,axes.keys.card]
  rfl

omit [Fintype I] in
theorem positive_eq (room : Room (ZMod q) H) (i : Key I) :
    (projectInputs v).positive s i = (V.pos i).eval s := by
  rw [Readings.positive,eval_eq,←input_pos v room s i]
  exact (v.pos room s i).correct

include fit in
theorem count_iff : (projectInputs v).count axes s = 0 ↔
    ∀ i ∈ Finset.univ, (V.pos i).eval s ≠ 0 := by
  rw [Readings.count,Axes.total_eq]
  simp only [positive_eq v s fit.room]
  exact tally_zero _

include fit in
theorem freq_eq :
    (projectInputs v).freq axes u s a b = V.freq (u.expr a b) s := by
  funext y
  unfold Readings.freq Inputs.freq Laurent.index
  rw [expression_eq]
  dsimp only
  rw [Axes.total_eq]
  simp only [positive_eq v s fit.room]
  rfl

include fit in
theorem term_eq :
    (projectInputs v).term axes u g a b s =
      V.stream (asOracle g) (layout d a) (lower H a b u.lo) (length H a b u.B)
        (u.expr a b) s := by
  funext j k
  unfold Readings.term
  dsimp only
  rw [transmit_eq,range_eq,freq_eq v fit]
  rfl

include fit in
theorem hist_eq :
    (projectInputs v).hist axes u g = labels V u (asOracle g) := by
  funext a b s
  unfold Readings.hist labels Inputs.read Deform.read
  simp only [count_iff v fit,term_eq v fit,range_eq]
  rfl

end ECDLP.Tate.Schedule.Exec
