import Review.formal.TateTransferRanges

/-!
# A single scalar transfer sample
Apply the path coefficient schedules under a field label. The unscaled
marked sum enters only via reads of one requested coefficient. The
clearing expression is evaluated directly in the base field.
-/
namespace ECDLP.Tate.Schedule.Transfer
set_option autoImplicit false
open ECDLP.Clear ECDLP.Tate.Lattice
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K]
    [DecidableEq K] {H power : Nat}

structure Inputs (a : Clear.Chart I K H) where
  env : ∀ s i, View K H 7800 ((a.model s).env i)
  weight : ∀ s i, View K H 7800 (a.branchWeight s i)

def inputs {room : Room K H} {p : Path.Stage K H} {a : I → Path.Node K}
    (b : Branch room p a) (d : Curve.Data I K)
    (ha : Path.Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → Nat) (inj : Function.Injective rank) :
    Inputs (Clear.Chart.fromStage p a d ha sym rank inj) where
  env s i := b.access d s ha sym rank inj (.env i)
  weight s i := b.access d s ha sym rank inj (.weight i)

namespace Inputs
variable {a : Clear.Chart I K H} (v : Inputs a)
    (enum : Enumeration I) (cap : Capacity I K H power)
    (pick : Picker I) (box : (I → Bool) → Nat → K) (s : I → Bool) (u : K)

def x (k : Key I) : Word K 7803 0 := Word.scalar (Scalar.label cap.inner (v.env s k) u)

def w (i : I) : Word K 7803 (Fraction.depth I) :=
  Word.scalar (Scalar.label cap.inner (v.weight s i) u)

def b : Word K 7803 (Fraction.depth I) :=
  Word.scalar ((Scalar.label cap.inner (fun j => Scalar.read (box s j)) u).up (by decide))

def clear : Word K 7805 (Fraction.depth I) :=
  (Fraction.run (v.x cap s u) pick (Enumeration.places enum) cap.places).pow cap.power

def sample : Word K 7807 (Fraction.depth I) :=
  let ws := Word.prod enum cap.axes (v.w cap s u)
  let t := ((ws.up (Nat.le_succ _) le_rfl).mul (v.clear enum cap pick s u)).wide
  (t.mul ((b cap box s u).up (by decide) le_rfl)).wide

theorem sample_eq : (v.sample enum cap pick box s u).run =
    Clear.scalar pick power H
      (fun i => Jet.coeff (a.branchWeight s i))
      (fun i => Jet.coeff ((a.model s).env i)) (box s) u := by
  have f : Fraction.values (v.x cap s u)=(fun k =>
      Inversion.atLabel H (Jet.coeff ((a.model s).env k)) u) := by
    funext k
    exact Word.run_scalar _
  simp only [sample,clear,Word.run_wide,Word.run_mul,Word.run_up,Word.run_prod,Word.run_pow,
    Fraction.run_eq,f,w,b,Word.run_scalar,Clear.scalar]

def recover (j : Nat) : Word K 7811 (Fraction.depth I) :=
  Word.extract j (v.sample enum cap pick box s)

theorem recover_eq (j : Nat) :
    (v.recover enum cap pick box s j).run=a.recoverOne pick power box s j := by
  simp only [recover,Word.run_extract,sample_eq,Clear.Chart.recoverOne]

def finish : Word K 7813 (Fraction.depth I) :=
  Word.loop false cap.inner fun j =>
    Word.sum (Enumeration.signs enum) cap.signs fun t => v.recover enum cap pick box t j

theorem finish_eq : (v.finish enum cap pick box).run=a.finish pick power box := by
  change (∑ j : Fin (H+1), (Word.sum (Enumeration.signs enum) cap.signs
    (fun t => v.recover enum cap pick box t j)).run)=_
  simp only [Word.run_sum,recover_eq,Clear.Chart.finish]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ t, a.recoverOne pick power box t j) (H+1)

end Inputs
end
end ECDLP.Tate.Schedule.Transfer
