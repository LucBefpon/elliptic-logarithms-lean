import Review.formal.TateLaurentController

/-!
# Word lengths below the numerical and group interfaces
The output of the numerical call can have linearly many more bits in
the dimension than one phase entry. Every intermediate signed integer
has a polynomial bit bound once the scan exponent is polynomial.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Integer

def wordBits (d k b : Nat) := (6+(4*(k+4)+b)*(13*d+1))*7200+1

variable {N k b p : Nat}

theorem scan_power (h : N≤2^k) : work N≤2^(4*(k+4)) := by
  have t : N+8≤2^(k+4) := by rw [pow_add]; have := Nat.two_pow_pos k; omega
  rw [Nat.mul_comm 4,pow_mul]
  exact work_le.trans (Nat.pow_le_pow_left t _)

theorem fan_power (h : N≤2^k) : fan (work N)≤2^(4*(k+4)+5) := by
  have := scan_power h
  have := Nat.two_pow_pos (4*(k+4))
  rw [pow_add _ _ 5]
  unfold fan
  omega

theorem base_power (d : Nat) (h : N≤2^k) (hp : p≤2^b) :
    size (work N) (p+span (13*d) N) ≤ 2^(6+(4*(k+4)+b)*(13*d+1)) := by
  let w := 4*(k+4)+b
  let M := 2^(w*(13*d+1))
  have first : 2^(4*(k+4))≤2^w := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have second : 2^b≤2^w := Nat.pow_le_pow_right (by decide) (by unfold w; omega)
  have big : 2^w≤M := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have c : 64≤M := (Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold w; omega : 6≤w)).trans big
  have a := ((scan_power h).trans first).trans big
  have z := (hp.trans second).trans big
  have lim : 2*N+3≤2^w := by
    have l : 2^(k+3)≤2^w := Nat.pow_le_pow_right (by decide) (by unfold w;omega)
    rw [pow_add _ _ 3] at l
    have := Nat.two_pow_pos k
    omega
  have box : (2*N+3)^(13*d)≤M := by
    unfold M
    rw [pow_mul 2 w]
    exact (Nat.pow_le_pow_left lim _).trans (Nat.pow_le_pow_right (by positivity)
      (Nat.le_succ _))
  rw [pow_add _ 6]
  change size (work N) (p+span (13*d) N)≤64*M
  unfold size span
  omega

set_option exponentiation.threshold 8192 in
theorem word_power (d : Nat) (h : N≤2^k) (hp : p≤2^b) :
    size (work N) (p+span (13*d) N)^7200<2^wordBits d k b := by
  have e := Nat.pow_le_pow_left (base_power d h hp) 7200
  rw [←pow_mul] at e
  unfold wordBits
  rw [pow_succ 2]
  have := Nat.two_pow_pos ((6+(4*(k+4)+b)*(13*d+1))*7200)
  omega

set_option exponentiation.threshold 8192 in
theorem Run.bits {w : Budget} {A : Type} {grade spare : Nat} {x : A}
    (r : Run w grade spare x) (h : w.scans≤2^k) (hp : w.char≤2^b) :
    r.mag<2^wordBits w.dim k b := r.mag_le.trans_lt (word_power w.dim h hp)

set_option exponentiation.threshold 24000 in
theorem duration_power (z : Price) (h : limit b≤2^k) :
    duration b z≤2^((4*(k+4)+5)*23519)*z.time := by
  rw [pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fan_power h) _)

end ECDLP.Tate.Schedule.LaurentReader
