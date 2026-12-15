import Review.formal.RationalWeights
import Review.formal.PacketTail

/-!
# A dyadic computation for one weighted Fourier packet
The guard e majorizes the absolute multiplier by 2^e. It is also charged
against the tail. Only one integer accumulator is used for a sharp cube.
-/
namespace ECDLP.Numerics
set_option autoImplicit false
open ECDLP.Gauss DLog.RationalInput DLog.Exponentials DLog.Precision
open Complex Finset Packet

variable {d : ℕ}

def sideCount (d s : ℕ) := 2*radius d s+1
def cubeBits (d s : ℕ) := d * Parameters.bits (sideCount d s)

def edges (p : QPacket (Fin d)) (s : ℕ) (i : Fin d) :=
  let r := radius d s
  Icc (⌊p.a i⌋ - (r:ℤ)) (⌊p.a i⌋ + r)

theorem edges_eq (p : QPacket (Fin d)) (s : ℕ) :
    Fintype.piFinset (edges p s) = p.val.cube s := by
  simp [Packet.cube,intervalAt,QPacket.val]
  rfl

theorem count_edges (p : QPacket (Fin d)) (s : ℕ) (i : Fin d) :
    (edges p s i).card = sideCount d s := by
  simp only [edges,sideCount,Int.card_Icc]
  omega

def realTerm (p : QPacket (Fin d)) (u v : Pair) (m : ℕ) (y : Fin d → ℤ) :=
  (mul u (mul v (p.approximate y m))).1

theorem realTerm_error (p : QPacket (Fin d)) (hv : p.val.Valid) {e t : ℕ}
    {A W : ℂ} (ha : ‖A‖ ≤ 1) (hw : ‖W‖ ≤ (2:ℝ)^e) {u v : Pair}
    (eu : ‖W - value u‖ ≤ eps (e+t+2)) (ev : ‖A - value v‖ ≤ eps (e+t+4))
    (y : Fin d → ℤ) :
    |(W*(A*p.val.term y)).re - (realTerm p u v (e+t+4) y:ℝ)| ≤ eps t := by
  have b := p.term_le y hv
  have g := small_product ha b ev (p.term_error y hv (e+t+4))
  have h := product (a:=e) (b:=0) hw (show ‖A*p.val.term y‖ ≤ (2:ℝ)^0 by
    rw [pow_zero];exact unit_mul ha b) eu g (n:=t) (by omega) (by omega)
  rw [←value_mul,←value_mul] at h
  have r := (abs_re_le_norm _).trans h
  rw [Complex.sub_re] at r
  exact r

def scale (d e t : ℕ) := cubeBits d (e+(t+1))+(t+1)+1
def localBits (d e t : ℕ) := e+scale d e t+4

def block (p : QPacket (Fin d)) (w : Radical) (a : ℕ → ℚ) (e t : ℕ) : ℚ :=
  let k := scale d e t
  let n := e+k+4
  let u := approxRoot w (e+k+2)
  let v : Pair := (a n,0)
  Stream.out (edges p (e+(t+1))) k (realTerm p u v n)

set_option maxHeartbeats 800000 in
theorem block_error (p : QPacket (Fin d)) (hv : p.val.Valid) (dec : p.val.AxisDecay)
    (w : Radical) (a : ℕ → ℚ) (e t : ℕ) {A W : ℂ}
    (ha : ‖A‖ ≤ 1) (hw : ‖W‖ ≤ (2:ℝ)^e)
    (eu : ∀ m, ‖value (approxRoot w m) - W‖ ≤ eps m)
    (ev : ∀ m, ‖A - (a m:ℂ)‖ ≤ eps m) :
    |(A*(W*p.val.theta)).re - (block p w a e t:ℝ)| ≤ eps t := by
  let s := e+(t+1)
  let k := cubeBits d s+(t+1)+1
  let u := approxRoot w (e+k+2)
  let v : Pair := (a (e+k+4),0)
  have h : |(A*(W*p.val.theta)).re - (A*(W*p.val.cut s)).re| ≤ eps (t+1) := by
    rw [←sub_re,←mul_sub,←mul_sub,mul_left_comm]
    apply (abs_re_le_norm _).trans
    refine loss hw ?_ (t:=s) le_rfl
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
    rw [eps_eq]
    exact Packet.cut_error p.val dec s
  refine (abs_sub_le _ (A*(W*p.val.cut s)).re _).trans
    ((add_le_add h ?_).trans_eq (half_eps t))
  rw [Packet.cut,←edges_eq,Finset.mul_sum,Finset.mul_sum,Complex.re_sum]
  simp_rw [mul_left_comm A W]
  have c := Stream.pi_size (edges p s) (m:=sideCount d s) (fun i => (count_edges ..).le)
  change |(∑ i ∈ Fintype.piFinset (edges p s), (W*(A*p.val.term i)).re) -
    (Stream.out (edges p s) k (realTerm p u v (e+k+4)):ℝ)| ≤ eps (t+1)
  refine Stream.out_error c _ _ ?_
  intro i _
  exact realTerm_error p hv ha hw (by rw [norm_sub_rev];exact eu _)
    (by rw [QPacket.rational_real];exact ev _) i

end ECDLP.Numerics
