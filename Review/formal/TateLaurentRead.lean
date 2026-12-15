import Review.formal.TateLaurentGather

/-!
# The full histogram schedule at each interpolation sample
The zero test is over all Laurent representatives. The program can also
run in the branch where the answer is known to vanish. Accuracy alone
bounds each supplied signed numerator in this branch.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Finset Integer Laurent
noncomputable section
variable {I : Type} [Fintype I] {H d n D q N P : Nat} [Fact q.Prime]

def tally (enum : Transfer.Enumeration I) (hq : q≤N) (hi : Fintype.card I≤N)
    (f : I → ZMod q) :
    Register N P 2 4 (∑ i, if ((f i).val:Int)=0 then (1:Int) else 0) :=
  Register.table enum hi (fun i => (label hq (f i)).mark Register.one)

theorem tally_zero (f : I → ZMod q) :
    (∑ i, if ((f i).val:Int)=0 then (1:Int) else 0)=0 ↔ ∀ i ∈ univ, f i≠0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => by split <;> simp)]
  simp only [Int.natCast_eq_zero,ZMod.val_eq_zero]
  simp

variable (V : Inputs I (ZMod q) H) (fit : Fit I (ZMod q) H)
    (enum : Transfer.Enumeration I) (u : Job I d) (h : u.Valid H n D)
    (o : FourierBox.Oracle) (ok : FourierBox.Accurate o)
    (a : Gates) (ha : a ∈ Marker.code u.tree) (b : Choice a) (s : ZMod q)

def read :
    Register (work q) (span (d+a.length*4) H) 8 26
      (V.read o (FourierBox.layout d a) (lower H a b u.lo) (length H a b u.B)
        (u.expr a b) s).val := by
  let e := FourierBox.layout d a
  let W := V.stream o e (lower H a b u.lo) (length H a b u.B) (u.expr a b) s
  have bd (j : Nat) (_ : j≤labels I H q) (k : Nat) (_ : k<period I H q) :
      (W j k).natAbs ≤ span (d+a.length*4) H := by
    exact numerator ok _ _ (fun i => ((h.small a ha).shape h.size b (e.symm i)).2)
      (T:=period I H q) (Nat.succ_pos _) _ _ _
  have lim := fit.keys
  rw [ZMod.card] at lim
  let z := fun i => (V.pos i).eval s
  let r := gather small (period_le fit) (Aux.base q) W bd
  let t := tally (P:=span (d+a.length*4) H) (keys enum) small (lim.trans small) z
  refine Register.cast ?_ (t.mark r)
  unfold Inputs.read Deform.read
  simp only [tally_zero]
  by_cases hz : ∀ i ∈ univ, z i ≠ 0
  · rw [ite_eq_left hz,ite_eq_left hz]; rfl
  rw [ite_eq_right hz,ite_eq_right hz]; simp

end
end ECDLP.Tate.Schedule.LaurentReader
