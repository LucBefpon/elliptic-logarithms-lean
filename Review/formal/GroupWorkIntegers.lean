import Review.formal.GroupWorkEuclid
import Review.formal.GroupCollision

/-!
The integer primitives used in CRT and collision search. Every input to
extended Euclid may be reduced first for gcd and modular inversion. The
signed CRT coefficient uses the precise unreduced argument from Mathlib.
-/
namespace ECDLP.GroupReduction.Work.Euclid

variable {b m n x y : ℕ}

def gcd (b x n : ℕ) : Run ℕ :=
  ((extended b (x%n) n).map Prod.fst).tail 3 4

lemma gcd_bound (x : ℕ) (pos : 0<n) (small : n ≤ 2^b) :
    Fits (gcd b x n) (Nat.gcd x n) (48*b+58) 16 := by
  refine Fits.weaken (Fits.tail (((extended_bound (y:=n) ((Nat.mod_lt x pos).le.trans small)).map
    Prod.fst).result ?_) 3 4) (by omega) (by decide)
  exact (Nat.gcd_rec n x).symm.trans (Nat.gcd_comm _ _)

def modularInverse (b x n : ℕ) : Run ℕ :=
  ((extended b (x%n) n).map fun z => (z.2.1 % (n:ℤ)).toNat).tail 5 4

lemma val_inverse [NeZero n] (a : ZMod n) :
    ((Nat.gcdA a.val n) % (n:ℤ)).toNat = a⁻¹.val := by
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

lemma modularInverse_bound (x : ℕ) (pos : 0<n) (small : n ≤ 2^b) :
    Fits (modularInverse b x n) (inverse x n) (48*b+60) 16 := by
  let : NeZero n := ⟨pos.ne'⟩
  have h := extended_bound (y:=n) ((Nat.mod_lt x pos).le.trans small)
  refine Fits.weaken (Fits.tail ((h.map fun z => (z.2.1 % (n:ℤ)).toNat).result ?_) 5 4)
    (by omega) (by decide)
  simpa only [ZMod.val_natCast,inverse] using val_inverse (x:ZMod n)

def signedA (b : ℕ) (x y : ℤ) : Run ℤ :=
  ((extended b x.natAbs y.natAbs).map fun z => if x<0 then -z.2.1 else z.2.1).tail 5 4

lemma signedA_bound {x : ℤ} (y : ℤ) (small : x.natAbs ≤ 2^b) :
    Fits (signedA b x y) (Int.gcdA x y) (48*b+60) 16 := by
  have h := extended_bound (y:=y.natAbs) small
  refine Fits.weaken (Fits.tail ((h.map fun z => if x<0 then -z.2.1 else z.2.1).result ?_) 5 4)
    (by omega) (by decide)
  cases x <;> simp [Int.gcdA]

lemma signedA_size {x y : ℤ} (hx : x.natAbs ≤ 2^b) (hy : y.natAbs ≤ 2^b) :
    (Int.gcdA x y).natAbs ≤ 2^(2*(b+1)^2) := by
  have h := (coefficients hx hy).1
  cases x <;> simpa [Int.gcdA] using h

def combine (b m n x y : ℕ) : Run ℕ :=
  ((extended b m n).map fun z =>
    (((m:ℤ)*z.2.1*y + (n:ℤ)*z.2.2*x) % ((m:ℤ)*n)).toNat).tail 12 8

lemma combine_bound (x y : ℕ) (co : m.Coprime n) (mp : 0<m) (np : 0<n)
    (small : m ≤ 2^b) :
    Fits (combine b m n x y) (Nat.chineseRemainder co x y).val (48*b+67) 16 := by
  have h := extended_bound (y:=n) small
  unfold combine
  refine Fits.weaken (Fits.tail ((h.map _).result ?_) 12 8) (by omega) (by decide)
  dsimp only [Nat.chineseRemainder,Nat.chineseRemainder']
  rw [dite_eq_right mp.ne',dite_eq_right np.ne',Subtype.coe_mk,Nat.xgcd_val,
    co.gcd_eq_one,co.lcm_eq_mul,Nat.cast_one,Nat.cast_mul,Int.ediv_one]

lemma combine_size (hm : m ≤ 2^b) (hn : n ≤ 2^b) (hx : x ≤ 2^b) (hy : y ≤ 2^b) :
    ((m:ℤ)*Nat.gcdA m n*y+(n:ℤ)*Nat.gcdB m n*x).natAbs ≤ 2^(b+2*(b+1)^2+b+1) := by
  obtain ⟨u,v⟩ := coefficients hm hn
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hm u) hy)
    (Nat.mul_le_mul (Nat.mul_le_mul hn v) hx)).trans (by rw [pow_one, Nat.mul_two])

end ECDLP.GroupReduction.Work.Euclid

