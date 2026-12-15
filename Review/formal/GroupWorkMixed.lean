import Review.formal.GroupWorkRadix

/-!
A mixed collision can be tested with the same two integer weights that
would be needed to recover its logarithm. Reduce before multiplying each
point, so even a nonmember costs only two b-bit scalar multiplications.
-/
namespace ECDLP.GroupReduction.Work
open Signed

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {m n b D : ℕ} {P Q : G}

def collision (m n order D : ℕ) (P Q : G) (z w : Pattern) : Run (Option ℕ) :=
  ((evalWeight m n D z).next fun a =>
    (evalWeight m n D w).next fun c =>
    (scale (a%n) P).next fun U =>
    (scale (c%n) Q).map fun V =>
      if U+V=0 then some (collisionScalar n order a c true) else none).frame 20 20

omit [DecidableEq G] in
lemma scale_combination (D : ℕ) (z : Pattern) (pos : 0<n) (size : n ≤ 2^b) (hp : n • P = 0) :
    Fits (scale (weight n D z%n) P) (combination D z P) (8*b+9) (4*b+5) := by
  refine (scale_bound P ((Nat.mod_lt _ pos).le.trans size)).result ?_
  rw [← weight_smul pos hp]
  exact signedResidue_smul pos hp (weight n D z) false

def mixedTime (b m : ℕ) := 2^(4*m)*(12*overhead m+16*b+38)
def mixedLive (b m : ℕ) := 12*overhead m+8*b+40

def mixed (m n order D : ℕ) (P Q : G) : Run (Option ℕ) :=
  patterns m fun z => patterns m (collision m n order D P Q z)

lemma mixed_bound (m order D : ℕ) (pos : 0<n) (size : n ≤ 2^b)
    (hp : n • P = 0) (hq : n • Q = 0) :
    Fits (mixed m n order D P Q) (mixedSearch m n order D P Q) (mixedTime b m) (mixedLive b m) := by
  unfold mixed mixedSearch mixedTime mixedLive
  refine Fits.weaken (patterns_twice (t:=6*overhead m+16*b+38)
    (s:=6*overhead m+8*b+40) ?_) ?_ (by omega)
  · intro z w vz vw
    unfold collision
    refine Fits.weaken (Fits.frame (Fits.next (weight_bound n D vz)
      (Fits.next (weight_bound n D vw) (Fits.next (scale_combination D z pos size hp)
        ((scale_combination D w pos size hq).map _)))) 20 20) (by omega) (by omega)
  · exact Nat.mul_le_mul_left _ (by omega)

/-- The numerator of the final modular division uses at most two
annihilator-sized words, independently of the radix. -/
lemma scalar_size (a c : ℕ) (pos : 0<n) (size : n ≤ 2^b) :
    signedResidue n a true * inverse c n ≤ 2^(b+b) := by
  have : NeZero n := ⟨pos.ne'⟩
  have inv : inverse c n < n := ZMod.val_lt _
  have small : signedResidue n a true ≤ n := Nat.sub_le _ _
  rw [pow_add]
  exact Nat.mul_le_mul (small.trans size) (inv.le.trans size)

end ECDLP.GroupReduction.Work
