import Review.formal.RAMForm
import Review.formal.LaurentRadix

/-!
# The concrete input programs of both Laurent jobs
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

variable {lo len : ∀ i, Fin (dim (b i)) → ℤ}

theorem orderJobE (h : NatE e (fun i => dim (b i))) (pd : SmallDim e.s (fun i => dim (b i)))
    (q : NatE e n) (u : NatE e D) (l : ZVecE e lo) (v : ZVecE e len)
    (a : ∀ i, RadixData (b i) (p i) (n i) (D i)) :
    JobE e (fun i => PublicGrid.orderAxis (dim (b i)))
      (fun i => Clear.Radix.orderJob (n i) (D i) (lo i) (len i)) := by
  have t := treeE h pd q u a
  refine ⟨h,pd,l,v,?_,?_,t.rowCount,?_,?_⟩
  · intro κ f ρ w x y
    exact orderG_E (b:=fun i => b (ρ i)) x y.ord
  · intro κ f ρ w k s x y
    exact orderFormE (h.lift w) (w.poly pd.poly) (u.lift w) s x y.ord
  · exact (pd.scale 2).poly.time.down (fun i => (tree_data (a i)).2.2.1)
  · exact t.lookup h pd (fun i l' m => Nat.le_of_succ_le ((tree_data (a i)).2.2.2 l' m).1)

theorem logJobE (h : NatE e (fun i => dim (b i))) (pd : SmallDim e.s (fun i => dim (b i)))
    (q : NatE e n) (u : NatE e D) (l : ZVecE e lo) (v : ZVecE e len)
    (a : ∀ i, RadixData (b i) (p i) (n i) (D i)) :
    JobE e (fun i => PublicGrid.logAxis (dim (b i)))
      (fun i => Clear.Radix.logJob (n i) (D i) (lo i) (len i)) := by
  have t := treeE h pd q u a
  refine ⟨h,pd,l,v,?_,?_,t.rowCount,?_,?_⟩
  · intro κ f ρ w x y
    exact logG_E (b:=fun i => b (ρ i)) x y.ord
  · intro κ f ρ w k s x y
    exact logFormE (h.lift w) (w.poly pd.poly) (u.lift w) s x y.ord
  · exact (pd.scale 2).poly.time.down (fun i => (tree_data (a i)).2.2.1)
  · exact t.lookup h pd (fun i l' m => Nat.le_of_succ_le ((tree_data (a i)).2.2.2 l' m).1)

end ECDLP.RAM.MarkerProgram

