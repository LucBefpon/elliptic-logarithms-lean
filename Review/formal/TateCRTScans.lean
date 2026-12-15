import Review.formal.TateCRTFold

/-!
# The concrete digit, correction and modular-product loops
The target characteristic enters only as an operand. The length of a
fold is bounded by the auxiliary-prime scan length, independently of p.
-/
namespace ECDLP.Tate.Schedule.Integer
set_option autoImplicit false
open Finset ECDLP.SignedCRT
variable {N p cut i : Nat} {r : Nat → Int}

def modulus (cut : Nat) (hi : i<N) : Register N p 5 12 (aux cut i) := by
  apply Register.cast (modulus_eq cut i)
  unfold modulusAt
  split
  · let q : Register N p 0 1 (i:Int) := Register.nat _ hi.le
    let v : Register N p 3 6 (count i) :=
      Register.sum (l:=i-2) (by omega) (fun j hj =>
        (q.mod (Register.nat (j+2) (by omega))).mark Register.one)
    exact Register.one.add (v.mark (q.sub Register.one))
  exact Register.one.up (by decide) (by decide)

def cofactor {x : Int} (a : Register N p 5 12 x) (h : x≠0) (cut i : Nat) :
    Register N p 6 25 (cofMod x (aux cut) N i) := by
  unfold cofMod
  apply Register.product (r:=12) le_rfl a h
  intro j hj
  split
  · exact Register.one.up (by decide) (by decide)
  exact modulus cut hj

def total (cut : Nat) (hp : 0<p) : Register N p 6 25 (product (p:Int) (aux cut) N) :=
  Register.product le_rfl (Register.target.up (by decide) (by decide))
    (by omega) (fun _ h => modulus _ h)

def wrapped (cut : Nat) (r : Nat → Int) (i : Nat) :=
  if aux cut i=1 then 0 else r i

variable (hr : ∀ i, i<N → (r i).natAbs≤N)

def residueInput (cut : Nat) (hi : i<N) : Register N p 8 18 (wrapped cut r i) := by
  let v : Register N p 0 1 (r i) := Register.read _ (by have := hr i hi; unfold size; omega)
  have e : r i-(if aux cut i-1=0 then r i else 0)=wrapped cut r i := by
    simp only [wrapped,sub_eq_zero]
    split <;> ring
  exact Register.cast e (v.sub (((modulus cut hi).sub Register.one).mark v))

def value (cut : Nat) (hi : i<N) :
    Register N p 13 90 (digit (aux cut) (wrapped cut r) N i) := by
  let m : Register N p 5 12 (aux cut i) := modulus cut hi
  let v := residueInput (p:=p) hr cut hi
  let c := cofactor m ((aux_good cut N).1 _ (mem_range.mpr hi)).ne' cut i
  apply Register.cast (scanDigit_eq (aux_good _ _) (mem_range.mpr hi) (aux_bound hi))
  unfold scanDigit
  apply Register.sum le_rfl
  intro j hj
  let z : Register N p 0 1 (j:Int) := Register.nat _ hj.le
  let t := ((z.mul c).mod m).sub (v.mod m)
  exact (z.less m).mul (t.mark z)

def scaleCode : Register N p 2 5 (scale N) :=
  (Register.lit 32 (by unfold size; omega)).mul
    ((Register.nat N le_rfl).add Register.one)

def two : Register N p 0 1 2 := Register.lit _ (by unfold size; omega)

def fixed (cut : Nat) (hi : i<N) :
    Register N p 15 109 (fixedPoint (aux cut) (wrapped cut r) N i) :=
  (scaleCode.mul (value hr cut hi)).div (modulus cut hi)

def roundCode (cut : Nat) :
    Register N p 19 126 (correction (aux cut) (wrapped cut r) N) := by
  let a : Register N p 16 110
      (∑ i ∈ range N, fixedPoint (aux cut) (wrapped cut r) N i) :=
    Register.sum le_rfl (fun _ hi => fixed hr cut hi)
  rw [correction,addLoop_eq,zero_add]
  exact ((two.mul a).add scaleCode).div (two.mul scaleCode)

def summand (cut : Nat) (hp : 0<p) (hi : i<N) :
    Register N p 15 118
      (digit (aux cut) (wrapped cut r) N i * cofMod p (aux cut) N i % p) :=
  let m : Register N p 5 12 p := Register.target.up (by decide) (by decide)
  ((value hr cut hi).mul (cofactor m (by omega) cut i)).mod Register.target

def reconstruct (cut : Nat) (hp : 0<p) :
    Register N p 22 274 (residue p (aux cut) (wrapped cut r) N) := by
  let a : Register N p 16 119 (∑ i ∈ range N,
      digit (aux cut) (wrapped cut r) N i * cofMod p (aux cut) N i % p) :=
    Register.sum le_rfl (fun _ hi => summand hr cut hp hi)
  rw [residue,addLoop_eq,zero_add]
  exact (a.sub ((roundCode hr cut).mul (total cut hp))).mod Register.target

end ECDLP.Tate.Schedule.Integer
