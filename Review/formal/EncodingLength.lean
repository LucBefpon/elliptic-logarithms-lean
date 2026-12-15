import Review.formal.ProblemStatement

/-!
# Independent size check for the fixed-width grammar

There are ten padded vectors regardless of the point tags. This argument
works directly with the external specification. It imports no solver code.
-/
namespace EllipticLogarithm
set_option autoImplicit false
open Polynomial WeierstrassCurve

private theorem bit_bounds (n : ℕ) :
    n < 2^n.bits.length ∧ (n ≠ 0 → 2^n.bits.length ≤ 2*n) := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit u n hu ih =>
    rw [Nat.bits_append_bit _ _ hu,List.length_cons,pow_succ]
    by_cases h : n = 0
    · subst n
      rw [hu rfl]
      decide
    · have := ih.2 h
      cases u
      · change 2*n < _ ∧ (2*n ≠ 0 → _ ≤ 2*(2*n))
        omega
      · change 2*n+1 < _ ∧ (2*n+1 ≠ 0 → _ ≤ 2*(2*n+1))
        omega

private theorem nlen {x : ℕ} (hx : x ≠ 0) :
    (nat x).length = 2*(x.log2+1)+2 := by
  have l : x.bits.length = x.log2+1 := by
    have hi := (Nat.log2_lt hx).mpr (bit_bounds x).1
    have lo := (bit_bounds x).2 hx
    have neg (h : x.log2+1 < x.bits.length) : False := by
      have v := Nat.pow_le_pow_right (n:=2) (by decide) h
      rw [Nat.succ_eq_add_one,pow_succ] at v
      have b := Nat.lt_log2_self (n:=x)
      omega
    exact le_antisymm (le_of_not_gt neg) hi
  have g (s : List Bool) :
      (s.flatMap (fun b => [true,b])).length = 2*s.length := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons (a:=b) (as:=s)]
      change 2 + _ = _
      omega
  rw [nat,List.length_cons,List.length_append,g,l]
  simp

private theorem join (s t : List Bool) : (pair s t).length = s.length+t.length+1 := by
  rw [pair,List.length_cons,List.length_append]

variable {p : ℕ} [hp : Fact p.Prime] {f : (ZMod p)[X]}

def width (p e : ℕ) := e*(2*(p.log2+1)+5)+2

theorem block_length (e : ℕ) (c : ℕ → ZMod p) :
    (block e c).length = width p e := by
  have each (i : ℕ) :
      (nat ((c i).val + 2^(p.log2+1))).length = 2*(p.log2+1)+4 := by
    have h := (ZMod.val_lt (c i)).trans (Nat.lt_log2_self (n:=p))
    have a := Nat.two_pow_pos (p.log2+1)
    have pos : (c i).val + 2^(p.log2+1) ≠ 0 := by omega
    rw [nlen pos,(Nat.log2_eq_iff pos).mpr (show 2^(p.log2+1) ≤ _ ∧
        (c i).val + 2^(p.log2+1) < 2^(p.log2+1+1) by rw [pow_succ _ (p.log2+1)];omega)]
    omega
  rw [block,width]
  conv_rhs => lhs; lhs; rw [← show (List.range e).length = e from List.length_range]
  generalize List.range e = l
  induction l with
  | nil => rw [List.length_nil,zero_mul];rfl
  | cons a l ih =>
    rw [List.foldr_cons,join,each,ih,List.length_cons,Nat.add_mul,one_mul]
    omega

def affineTag {W : Affine (AdjoinRoot f)} : W.Point → ℕ
  | .zero => 0
  | .some _ _ _ => 1

variable (h : f.Monic) {W : Affine (AdjoinRoot f)}

theorem point_length (P : W.Point) :
    (point h P).length = 2*width p f.natDegree+4+2*affineTag P := by
  have z : (nat 0).length = 2 := rfl
  have o : (nat 1).length = 4 := rfl
  cases P <;> simp only [point,join,z,o,fieldElement,block_length,affineTag] <;> omega

variable [hf : Fact (Irreducible f)]

theorem input_length (P Q : W.Point) :
    (input h W P Q).length =
    10*width p f.natDegree + 2*(p.log2+1) + 2*(f.natDegree.log2+1) +
      21 + 2*(affineTag P+affineTag Q) := by
  simp only [input,join,point_length,fieldElement,block_length,
    nlen hp.out.ne_zero,nlen hf.out.natDegree_pos.ne']
  omega

theorem size_bounds (P Q : W.Point) :
    let b := (p^f.natDegree).log2+1
    20*b ≤ (input h W P Q).length ∧ (input h W P Q).length+45 ≤ 94*b := by
  let e := f.natDegree
  have ep : 0 < e := hf.out.natDegree_pos
  have pp := hp.out.two_le
  have nz := hp.out.ne_zero
  have ne := pow_ne_zero e nz
  have a := (Nat.le_log2 ne).mpr (Nat.pow_le_pow_left pp e)
  have b := (Nat.le_log2 ne).mpr (Nat.log2_self_le nz |>.trans (Nat.le_self_pow ep.ne' p))
  have x := Nat.pow_le_pow_left (Nat.log2_self_le nz) e
  rw [← pow_mul,mul_comm] at x
  have c := (Nat.le_log2 ne).mpr x
  have y := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=p)) ep.ne'
  rw [← pow_mul,mul_comm] at y
  have d := (Nat.log2_lt ne).mpr y
  have g := (Nat.log2_lt ep.ne').mpr (Nat.lt_two_pow_self (n:=e))
  have t (Z : W.Point) : affineTag Z ≤ 1 := by cases Z <;> simp [affineTag]
  have tP := t P
  have tQ := t Q
  rw [input_length]
  change 20*((p^e).log2+1) ≤ 10*width p e + 2*(p.log2+1) + 2*(e.log2+1) +
    21 + 2*(affineTag P+affineTag Q) ∧ _
  simp only [width,← show e=f.natDegree from rfl,Nat.mul_add,Nat.mul_one,
    show e*(2*p.log2)=2*(e*p.log2) by rw [← mul_assoc,mul_comm e, mul_assoc]] at d ⊢
  omega

end EllipticLogarithm
