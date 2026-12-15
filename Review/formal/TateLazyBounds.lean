import Review.formal.TateLazyRun
import Review.formal.TateLaurentController

/-!
# Paying for tree-free clearing within the existing scalar charge
The auxiliary-field order bound absorbs all recursive calls. The stack
reservation below includes the tabulated label, support, both erasures,
seven child results, control words, and the local arithmetic evaluator.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open LaurentReader Integer ECDLP.Tate.Lattice
variable {m q : Nat} {w : Budget}

theorem small_calls (h : 2^(20*m+54)≤q) (t : Nat) :
    bound m t m ≤ q^5*t := by
  have big : 0<q := (Nat.two_pow_pos _).trans_le h
  have a : 8^m ≤ q := by
    rw [show 8=(2:Nat)^3 by decide,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h
  have c : 512*(m+1)^2 ≤ q := by
    have l : m+1≤2^m := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2)).trans
    rw [show 512=(2:Nat)^9 by decide,←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h
  have d : 4*4^79≤q^3 := by
    apply le_trans _ (Nat.pow_le_pow_left h 3)
    rw [←pow_succ',show 4=(2:Nat)^2 by decide,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e : 512*(m+1)^2+4*4^79≤q^4 := by
    have b := c.trans (Nat.le_self_pow (by decide : 3≠0) q)
    have f : 2≤q := (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 1≤20*m+54)).trans h
    rw [show q^4=q^3*q by ring]
    exact (Nat.add_le_add b d).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ f))
  unfold bound unit overhead
  rw [←add_mul,←mul_assoc,show q^5=q*q^4 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a e)

set_option exponentiation.threshold 24000 in
theorem duration_le (hq : q≤w.scans) (h : 2^(20*m+54)≤q) :
    bound m (w.cost 7815) m ≤ w.cost 15675 := by
  have hq' := hq.trans small
  have r := w.stack hq' (n:=5) (m:=7815)
  have a := small_calls h (w.cost 7815)
  have b : q^5≤fan q^5 := Nat.pow_le_pow_left (by unfold fan;omega) _
  apply (a.trans ((Nat.mul_le_mul_right _ b).trans r)).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Register.fan_pos (by decide))

theorem live_le (h : m≤4*w.dim) :
    live m (w.space+31285) m ≤ w.space+(62778+w.reserve) := by
  unfold live slots Budget.reserve Budget.width Probe.store Probe.cells
  have a : (8*m+96)*(m+1)≤(8*(4*w.dim)+96)*(4*w.dim+1) := by gcongr
  nlinarith [sq_nonneg ((w.dim:ℤ)-5)]

end ECDLP.Tate.Schedule.Lazy
