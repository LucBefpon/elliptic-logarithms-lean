import Review.formal.TateCRTCode

/-!
# All intermediate states of the integer folds
A sum may be read in either order. The modular-product invariant covers
the intermediate multiplication before reduction, including the first
step when the accumulator is one.
-/
namespace ECDLP.Tate.Schedule.Integer.Program
set_option autoImplicit false
open Finset ECDLP.SignedCRT

def cap (f : Nat → Program) (l : Nat) :=
  max 1 ((range l).sup (fun i => (f i).magnitude))

theorem cap_pos (f : Nat → Program) (l : Nat) : 1≤cap f l := le_max_left _ _

theorem cap_le (f : Nat → Program) {i l : Nat} (h : i<l) : (f i).magnitude≤cap f l :=
  le_max_of_le_right (Finset.le_sup (f:=fun j => (f j).magnitude) (mem_range.mpr h))

theorem children (a b : Program) (op : Op) :
    a.magnitude≤(binary op a b).magnitude ∧ b.magnitude≤(binary op a b).magnitude := by
  rw [magnitude,mul_assoc]
  have := Nat.le_mul_of_pos_left b.magnitude a.positive
  have := Nat.le_mul_of_pos_right a.magnitude b.positive
  omega

theorem sum_loop (f : Nat → Program) (l : Nat) :
    (sum l f).run=addLoop (fun i => (f i).run) l 0 := by rw [run,addLoop_eq,zero_add]

theorem sum_state (f : Nat → Program) {i l : Nat} (h : i≤l) :
    (sum i f).run.natAbs≤(sum l f).magnitude := by
  rw [run,magnitude]
  exact (sum_abs _ _ (M:=cap f l) (fun j hj =>
    (f j).run_bound.trans (cap_le _ (hj.trans_le h)))).trans
    (Nat.mul_le_mul_right _ (h.trans (Nat.le_succ _)))

theorem sum_step (f : Nat → Program) {i l : Nat} (h : i<l) (u : Int)
    (hu : u.natAbs≤(l-(i+1))*cap f l) :
    (u+(f i).run).natAbs≤(l-i)*cap f l ∧
    (u+(f i).run).natAbs≤(sum l f).magnitude := by
  have p := (Int.natAbs_add_le u (f i).run).trans
    (Nat.add_le_add hu ((f i).run_bound.trans (cap_le f h)))
  rw [←Nat.succ_mul,show (l-(i+1)).succ=l-i by omega] at p
  exact ⟨p,p.trans (Nat.mul_le_mul_right _ (show l-i≤l+1 by omega))⟩

theorem product_step (m : Program) (f : Nat → Program) {i l : Nat} (h : i<l)
    (pos : m.run≠0) (u : Int) (hu : u.natAbs≤m.magnitude) :
    (u*(f i).run).natAbs≤(product l m f).magnitude ∧
    ((u*(f i).run)%m.run).natAbs≤m.magnitude := by
  refine ⟨?_,(mod_bound _ pos).trans m.run_bound⟩
  rw [magnitude,Int.natAbs_mul]
  exact Nat.mul_le_mul (hu.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    ((f i).run_bound.trans (cap_le f h))

theorem sum_children (f : Nat → Program) {i l : Nat} (h : i<l) :
    (f i).magnitude≤(sum l f).magnitude ∧ l≤(sum l f).magnitude := by
  rw [magnitude]
  exact ⟨(cap_le _ h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (cap_pos _ _))⟩

theorem product_children (m : Program) (f : Nat → Program) {i l : Nat} (h : i<l) :
    (f i).magnitude≤(product l m f).magnitude ∧
    m.magnitude≤(product l m f).magnitude ∧ l≤(product l m f).magnitude := by
  rw [magnitude]
  have e : 0<(l+1)*m.magnitude := Nat.mul_pos (Nat.succ_pos _) m.positive
  refine ⟨(cap_le _ h).trans (Nat.le_mul_of_pos_left _ e),?_,?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (cap_pos _ _))
  exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m.positive)).trans
    (Nat.le_mul_of_pos_right _ (cap_pos _ _))

end ECDLP.Tate.Schedule.Integer.Program
