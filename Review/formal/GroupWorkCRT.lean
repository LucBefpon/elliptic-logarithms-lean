import Review.formal.GroupWorkBill

/-!
Costed version of SignedCRT.residue. Modulus and residue callbacks are
re-evaluated inside the two scans. The extended Euclidean coefficient
is charged as one integer operation.
-/
namespace ECDLP.GroupReduction.Work.CRT
open ECDLP.SignedCRT

variable {modulus residues : ℕ → Bill ℤ} {m r : ℕ → ℤ} {t s n i : ℕ}

def loopTime (n t : ℕ) := n*(t+8)+1

def product (p : ℤ) (f : ℕ → Bill ℤ) : ℕ → ℤ → Bill ℤ
  | 0, a => .atom (a%p) 1
  | i+1, a => ((f i).next fun v => product p f i (a*v%p)).pay 8

def sum (f : ℕ → Bill ℤ) : ℕ → ℤ → Bill ℤ
  | 0, a => .atom a 1
  | i+1, a => ((f i).next fun v => sum f i (a+v)).pay 8

lemma product_bound (p a : ℤ) (budget : ∀ i<n, Within (modulus i) (m i) t) :
    Within (product p modulus n a) (prodLoop p m n a) (loopTime n t) := by
  induction n generalizing a with
  | zero =>
    rw [product,prodLoop,loopTime,zero_mul,zero_add]
    exact Within.atom ..
  | succ n ih =>
    rw [product,prodLoop]
    refine Within.weaken ((Within.next (f:=fun v => product p modulus n (a*v%p)) (budget n (Nat.lt_succ_self _))
      (ih _ (fun i hi => budget i (by omega)))).pay 8) ?_
    unfold loopTime
    rw [Nat.succ_mul n]
    omega

lemma sum_bound (a : ℤ) (budget : ∀ i<n, Within (modulus i) (m i) t) :
    Within (sum modulus n a) (addLoop m n a) (loopTime n t) := by
  induction n generalizing a with
  | zero =>
    rw [sum,addLoop,loopTime,zero_mul,zero_add]
    exact Within.atom ..
  | succ n ih =>
    rw [sum,addLoop]
    refine Within.weaken ((Within.next (f:=fun v => sum modulus n (a+v)) (budget n (Nat.lt_succ_self _))
      (ih _ (fun i hi => budget i (by omega)))).pay 8) ?_
    unfold loopTime
    rw [Nat.succ_mul n]
    omega

def cof (p : ℤ) (m : ℕ → Bill ℤ) (n i : ℕ) :=
  product p (fun j => if j=i then .atom 1 1 else (m j).pay 1) n 1

lemma cof_bound (p : ℤ) (i : ℕ) (budget : ∀ j<n, Within (modulus j) (m j) t) :
    Within (cof p modulus n i) (cofMod p m n i) (loopTime n (t+1)) := by
  apply product_bound
  intro j hj
  split
  · exact (Within.atom ..).weaken (by omega)
  · exact ((budget j hj).pay 1).weaken (by omega)

def read (m r : ℕ → Bill ℤ) (n i : ℕ) : Bill ℤ :=
  ((m i).next fun x =>
    (r i).next fun z =>
    (cof x m n i).map fun y => z*Int.gcdA y x % x).pay 8

def readTime (n t s : ℕ) := 8+(t+(s+loopTime n (t+1)))

lemma read_bound (mb : ∀ i<n, Within (modulus i) (m i) t)
    (rb : ∀ i<n, Within (residues i) (r i) s) (hi : i<n) :
    Within (read modulus residues n i) (digit m r n i) (readTime n t s) :=
  (Within.next (mb i hi) (Within.next (rb i hi) ((cof_bound _ i mb).map _))).pay 8

def term (p : ℤ) (m r : ℕ → Bill ℤ) (n i : ℕ) : Bill ℤ :=
  ((read m r n i).next fun d => (cof p m n i).map fun v => d*v%p).pay 4

def fixed (m r : ℕ → Bill ℤ) (n i : ℕ) : Bill ℤ :=
  ((read m r n i).next fun d => (m i).map fun v => SignedCRT.scale n*d/v).pay 8

def combine (p : ℤ) (m r : ℕ → Bill ℤ) (n : ℕ) : Bill ℤ :=
  ((sum (term p m r n) n 0).next fun x =>
    (sum (fixed m r n) n 0).next fun y =>
    (product p m n 1).map fun z =>
      (x-(2*y+SignedCRT.scale n)/(2*SignedCRT.scale n)*z)%p).pay 16

def combineTime (n t s : ℕ) :=
  16+(loopTime n (4+(readTime n t s+loopTime n (t+1)))+
    (loopTime n (8+(readTime n t s+t))+loopTime n t))

lemma combine_bound (p : ℤ) (mb : ∀ i<n, Within (modulus i) (m i) t)
    (rb : ∀ i<n, Within (residues i) (r i) s) :
    Within (combine p modulus residues n) (residue p m r n) (combineTime n t s) := by
  have first (i : ℕ) (hi : i<n) : Within (term p modulus residues n i)
      (digit m r n i * cofMod p m n i % p) (4+(readTime n t s+loopTime n (t+1))) :=
    (Within.next (read_bound mb rb hi) ((cof_bound _ i mb).map _)).pay 4
  have second (i : ℕ) (hi : i<n) : Within (fixed modulus residues n i)
      (fixedPoint m r n i) (8+(readTime n t s+t)) :=
    (Within.next (read_bound mb rb hi) ((mb i hi).map _)).pay 8
  exact (Within.next (sum_bound 0 first) (Within.next (sum_bound 0 second)
    ((product_bound p 1 mb).map _))).pay 16

end ECDLP.GroupReduction.Work.CRT
