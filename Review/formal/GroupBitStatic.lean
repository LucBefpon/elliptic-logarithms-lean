import Review.formal.GroupBitPrice

/-! Width chosen solely from the announced input size. -/
namespace ECDLP.GroupReduction.BitMachine
set_option autoImplicit false
open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion

variable {k x y d : ℕ} {p : Body}

def bank (k : ℕ) := 2*k+6
def scratch (k : ℕ) := 15*k+210

theorem static {s : File (bank k)} {input : Tape Digit (k+1)} {post : File (bank k) → Prop}
    (short : Short p) (a : post (drive p s input)) :
    Runs p s input (2*Binary.scanCap k) (scratch k) post := by
  refine ⟨(run_of_drive short (by unfold bank; omega) a).output,fun i => ?_⟩
  exact (Machine.live_bound short s.store input i).trans (by unfold Machine.space bank scratch; omega)

theorem bank_room {a : ℕ} (h : Fits a (2*k+2)) : a < 2^bank k :=
  (Binary.high h).trans_le (Nat.pow_le_pow_right (by decide) (by unfold bank; omega))

theorem times_room (h : Fits x k) (g : Fits y k) :
    (Binary.times (k+1) x y).peak < 2^bank k := by
  have m := (Binary.times_spec _ x y (Binary.high g)).2.2
  exact bank_room (Fits.down (show Fits (max (max x y) (x*y)) (2*k+2) from
    max_le (max_le (h.up (by omega)) (g.up (by omega))) ((h.mul g).up (by omega))) m)

theorem divide_room (h : Fits x k) (g : Fits d k) (p : 0<d) :
    (Binary.divide (k+1) x d).peak < 2^bank k :=
  bank_room (((show Fits (max x d) k from max_le h g).up (by omega)).down
    (Binary.divide_spec _ _ _ (Binary.high h) p).2.2)

theorem root_room (h : Fits x k) : (Binary.root (k+1) x).peak < 2^bank k := by
  have cap : x < 4^(k+1) := (Binary.high h).trans_le (Nat.pow_le_pow_left (by decide) _)
  exact bank_room (((Fits.two.mul h).succ.up (by omega)).down (Binary.root_spec _ _ cap).2.2)

theorem times_bound (h : Fits x k) (g : Fits y k) :
    Runs times (load (bank k) 0 x 0) (binary (k+1) y) (2*Binary.scanCap k) (scratch k)
      (product (x*y)) := by
  apply static times_short
  exact (times_scan _ _ _ _ (times_room h g)).1.trans (Binary.times_spec _ _ _ (Binary.high g)).1

theorem divide_bound (h : Fits x k) (g : Fits d k) (p : 0<d) :
    Runs divide (load (bank k) 0 0 d) (binary (k+1) x) (2*Binary.scanCap k) (scratch k)
      (quotient (x/d) (x%d)) := by
  apply static divide_short
  exact (divide_scan _ _ _ _ (divide_room h g p)).1.trans
    (Binary.divide_spec _ _ _ (Binary.high h) p).1

theorem root_bound (h : Fits x k) :
    Runs root (load (bank k) 0 0 0) (quaternary (k+1) x) (2*Binary.scanCap k) (scratch k)
      (radical (Nat.sqrt x) (Nat.sqrt x*Nat.sqrt x)) := by
  apply static root_short
  have cap : x < 4^(k+1) := (Binary.high h).trans_le (Nat.pow_le_pow_left (by decide) _)
  exact (root_scan _ _ _ cap (root_room h)).2.trans (Binary.root_spec _ _ cap).1

end ECDLP.GroupReduction.BitMachine

