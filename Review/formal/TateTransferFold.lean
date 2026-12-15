import Review.formal.TateTransferWord

/-!
# Wide instructions for the transfer evaluator
An explicit finite enumeration feeds each non-field fold. No array of
all label values or sign placements is allocated by the schedule.
-/
namespace ECDLP.Tate.Schedule.Word
set_option autoImplicit false
open Finset
variable {K A : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype A]
    {n d l : Nat}

def unary (op : Unary) (a : Word K n d) (h : op.cost (Fintype.card K)≤Fintype.card K+1) :
    Word K (n+1) d where
  code := .unary op a.code
  time := by
    rw [Code.time,pow_succ,←mul_assoc]
    have p := nonzero (K:=K) (n:=n) (d:=d)
    have v : 2*op.cost (Fintype.card K)≤radix K := by unfold radix; omega
    have w : 2≤radix K := by unfold radix; omega
    have e := Nat.mul_le_mul_left (4^d*radix K^n) w
    have u := Nat.le_mul_of_pos_left (radix K) p
    have := a.time
    omega
  space := by rw [Code.maxSpace]; have := a.space; omega

def pow (a : Word K n d) (h : l≤Fintype.card K) : Word K (n+1) d :=
  unary (.pow l) a (Nat.succ_le_succ h)

def neg (a : Word K n d) : Word K (n+1) d := unary .neg a (by simp [Unary.cost])

@[simp] theorem run_pow (a : Word K n d) (h : l≤Fintype.card K) :
    (a.pow h).run=a.run^l := rfl

@[simp] theorem run_neg (a : Word K n d) : a.neg.run= -a.run := rfl

theorem fold_time (f : A → Word K n d) (h : Fintype.card A≤Fintype.card K) :
    1+∑ i, ((f i).code.time+2)≤4^d*radix K^(n+1) := by
  have p := nonzero (K:=K) (n:=n) (d:=d)
  have e := sum_le_card_nsmul univ (fun i => (f i).code.time+2) (4^d*radix K^n*3)
    (fun i _ => by have := (f i).time; omega)
  rw [card_univ,smul_eq_mul] at e
  have u : 1+3*Fintype.card A≤radix K := by unfold radix; omega
  rw [pow_succ (radix K),←mul_assoc]
  calc
    _ ≤ 4^d*radix K^n + Fintype.card A*(4^d*radix K^n*3) := Nat.add_le_add p e
    _ = 4^d*radix K^n*(1+3*Fintype.card A) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ u

theorem fold_space (f : A → Word K n d) :
    univ.sup (fun i => (f i).code.maxSpace)+4≤4*(n+1+d)+1 :=
  (Nat.add_le_add_right (Finset.sup_le (fun i _ => (f i).space)) _).trans (by omega)

def loop (prod : Bool) (h : l≤Fintype.card K) (f : Fin l → Word K n d) :
    Word K (n+1) d where
  code := .loop prod l fun i => (f i).code
  time := fold_time f (by simpa using h)
  space := fold_space f

def scan (f : Kˣ → Word K n d) : Word K (n+1) d where
  code := .scan fun x => (f x).code
  time := fold_time f (by rw [Fintype.card_units]; omega)
  space := fold_space f

@[simp] theorem run_scan (f : Kˣ → Word K n d) : (scan f).run=∑ x, (f x).run := rfl

def sum (enumerate : Fin (Fintype.card A) ≃ A) (h : Fintype.card A≤Fintype.card K)
    (f : A → Word K n d) := loop false h (fun j => f (enumerate j))

def prod (enumerate : Fin (Fintype.card A) ≃ A) (h : Fintype.card A≤Fintype.card K)
    (f : A → Word K n d) := loop true h (fun j => f (enumerate j))

@[simp] theorem run_sum (enumerate : Fin (Fintype.card A) ≃ A)
    (h : Fintype.card A≤Fintype.card K) (f : A → Word K n d) :
    (sum enumerate h f).run=∑ i, (f i).run :=
  Fintype.sum_equiv enumerate _ (fun i => (f i).run) (fun _ => rfl)

@[simp] theorem run_prod (enumerate : Fin (Fintype.card A) ≃ A)
    (h : Fintype.card A≤Fintype.card K) (f : A → Word K n d) :
    (prod enumerate h f).run=∏ i, (f i).run :=
  Fintype.prod_equiv enumerate _ (fun i => (f i).run) (fun _ => rfl)

def extract (j : Nat) (f : K → Word K n d) : Word K (n+4) d :=
  (scan fun u => (((read (n:=n) (u:K)).pow
    (l:=Fintype.card K-1-j) (by omega)).mul ((f u).up (Nat.le_succ _) le_rfl)).wide).neg

@[simp] theorem run_extract (j : Nat) (f : K → Word K n d) :
    (extract j f).run=Interpolation.recover j (fun x => (f x).run) := by
  simp only [extract,run_neg,run_scan,run_wide,run_mul,run_pow,run_read,run_up,
    Interpolation.recover]

end ECDLP.Tate.Schedule.Word
