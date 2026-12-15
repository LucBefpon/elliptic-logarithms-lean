import Review.formal.RAMRadix
import Review.formal.GroupRAMGrid

/-!
# Uniform affine convolution on the two public grids

Indices in the second presentation are distinguished by the ordinal
in a disjoint sum. The lifted forms include the fixed origin term.
-/
namespace ECDLP.RAM.MarkerProgram
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
open ECDLP.Tate.Uniform
open MathProofs.EllipticThreshold.ThetaMarker
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {r : β → Data} {l m : ι → List α}
variable {d n D j : ι → ℕ}
open ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
open ECDLP.Tate ECDLP.Tate.Schedule.Exec
variable {b p k : ι → ℕ}

def atPosition (d D n j k : ℕ) :=
  ∑ i : Fin d, if j+i.val=k then signedDigits d D (n:ℤ) i else 0

theorem atE (hd : NatE e d) (pd : Poly e.s d) (u : NatE e D)
    (q : NatE e n) (v : NatE e j) (w : NatE e k) :
    IntE e (fun i => atPosition (d i) (D i) (n i) (j i) (k i)) := by
  apply IntE.sum hd pd.time (fun i t => if j i+t.val=k i then
    signedDigits (d i) (D i) (n i:ℤ) t else 0)
  let l := tab_over hd
  have a : NatE (tab hd) (fun v => D v.1) := u.lift l
  have p : Poly (tab hd).s (col (n:=d)) := (l.poly pd).down fun t => (col_lt t).le
  have z := IntE.natCast ((NatE.div (q.lift l) (a.pow (tab_index hd) p)).mod a)
  have s : IntE (tab hd) (fun t => signedDigits (d t.1) (D t.1) (n t.1:ℤ) t.2) :=
    z.congr fun _ => by simp [signedDigits,RadixBox.digits,col,row]
  exact IntE.ite (fun t => j t.1+t.2.val=k t.1)
    ((NatE.add (v.lift l) (tab_index hd)).eq (w.lift l)) s (IntE.lit _ 0)

theorem orderG_E (x : ∀ i, Axis (dim (b i))) (u : NatE e (fun i => (x i).val)) :
    IntE e (fun i => orderG (b i) (x i)) := by
  apply (IntE.ite (fun i => (x i).val=0) (u.eq (NatE.lit _ 0)) (IntE.lit _ 1) (IntE.lit _ 0)).congr
  intro i
  simp [orderG,Lattice.basis_apply,Fin.ext_iff,start]

theorem logG_E (x : ∀ i, RadixBox.Axes (dim (b i))) (u : NatE e (fun i => PublicGrid.rank (x i))) :
    IntE e (fun i => logG (b i) (x i)) := by
  apply (IntE.ite (fun i => PublicGrid.rank (x i)=0) (u.eq (NatE.lit _ 0)) (IntE.lit _ 1)
    (IntE.lit _ 0)).congr
  intro i
  cases x i with
  | inl a =>
    simp [PublicGrid.left,logG,Lattice.basis_apply,Fin.ext_iff,start]
    rfl
  | inr a =>
    have h : 2*dim (b i)+a.val≠0 := by unfold dim;omega
    rw [PublicGrid.right,ite_eq_right h]
    simp [logG,Lattice.basis_apply]

theorem orderFormE (hd : NatE e d) (pd : Poly e.s d) (u : NatE e D)
    (q : NatE e n) (x : ∀ i, Axis (d i)) (w : NatE e (fun i => (x i).val)) :
    IntE e (fun i => (orderForm (d i) (D i) (n i) 0 (x i)).base) ∧
    ZVecE e (fun i => (orderForm (d i) (D i) (n i) 0 (x i)).coeff) := by
  constructor
  · apply (atE hd pd u q (NatE.lit _ 0) w).congr
    intro i
    simp [orderForm,conv,pulse,shift,atPosition]
  · apply VecE.generate hd pd
    intro κ f ρ v j a
    exact atE (hd.lift v) (v.poly pd) (u.lift v) (q.lift v) a (w.lift v)

theorem logFormE (hd : NatE e d) (pd : Poly e.s d) (u : NatE e D)
    (q : NatE e n) (x : ∀ i, RadixBox.Axes (d i)) (w : NatE e (fun i => PublicGrid.rank (x i))) :
    IntE e (fun i => (logForm (d i) (D i) (n i) 0 (x i)).base) ∧
    ZVecE e (fun i => (logForm (d i) (D i) (n i) 0 (x i)).coeff) := by
  have m := (NatE.lit _ 2).mul hd
  let c := fun i => PublicGrid.rank (x i)<2*d i
  constructor
  · have y := atE hd pd u q (NatE.lit _ 0) (w.sub m)
    apply (IntE.ite c (w.lt m) (IntE.lit _ 0) y.neg).congr
    intro i
    dsimp only [c]
    cases x i with
    | inl a => simp [PublicGrid.left,a.isLt,logForm,conv,pulse]
    | inr a => simp [PublicGrid.right,logForm,targetForm,shift,atPosition]
  · apply VecE.generate hd pd
    intro κ f ρ v j a
    have y := atE (hd.lift v) (v.poly pd) (u.lift v) (q.lift v) a (w.lift v)
    apply (IntE.ite (fun i => c (ρ i)) ((w.lt m).lift v) y (IntE.lit _ 0)).congr
    intro i
    dsimp only [c]
    cases x (ρ i) with
    | inl z =>
      rw [PublicGrid.left,ite_eq_left z.isLt]
      rfl
    | inr z => simp [PublicGrid.right,logForm,targetForm]

end ECDLP.RAM.MarkerProgram

