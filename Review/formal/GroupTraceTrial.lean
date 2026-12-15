import Review.formal.GroupTraceOps

/-!
Binary scalar multiplication and a complete residue test. Both the
arithmetic and the maximum number of quotient queries are explicit.
-/
namespace ECDLP.GroupReduction.Trace.Raw
open WeierstrassCurve WeierstrassCurve.Affine

variable {A K L : Type*} [CommRing A]

def bits (n : ℕ) := n.log2+1

def squareMultiply (x : A) : ℕ → ℕ → A
  | 0, _ => 1
  | b+1, n =>
    let t := squareMultiply x b (n/2)
    if n%2 = 0 then t*t else t*t*x

lemma squareMultiply_eq (x : A) {b n : ℕ} (small : n < 2^b) :
    squareMultiply x b n = x^n := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at small
    rw [show n=0 by omega, squareMultiply, pow_zero]
  | succ b ih =>
    rw [pow_succ] at small
    have e := ih (n:=n/2) (by omega)
    simp only [squareMultiply, e, ← pow_add, ← pow_succ]
    split
    · congr 1; omega
    · congr 1; omega

def power (q : ℕ) : Raw A → Raw A
  | .zero => .zero
  | .xy x y => .xy (squareMultiply x (bits q) q) (squareMultiply y (bits q) q)

def times (W : Affine A) (p : Raw A) : ℕ → ℕ → Program A (Raw A)
  | 0, _ => .done .zero
  | b+1, n =>
    (times W p b (n/2)).bind fun t =>
      (plus W t t).bind fun u =>
        if n%2 = 0 then .done u else plus W u p

def scale (W : Affine A) (n : ℕ) (p : Raw A) := times W p (bits n) n

def test (W : Affine A) (q j : ℕ) (p : Raw A) : Program A Bool :=
  let r := power q p
  let s := power q r
  (scale W q p).bind fun a =>
    (plus W s a).bind fun b =>
      (scale W j r).bind fun c =>
        (plus W b c).bind fun d =>
          (scale W (q+1) r).bind fun e =>
            equal d e

lemma times_depth (W : Affine A) (p : Raw A) (b n : ℕ) :
    (times W p b n).depth (4*b) := by
  induction b generalizing n with
  | zero => exact True.intro
  | succ b ih =>
    rw [times, show 4*(b+1) = 4*b+(2+2) by omega]
    apply (ih _).bind
    intro t
    apply (plus_depth _ _ _).bind
    intro u
    split
    · exact True.intro
    · exact plus_depth _ _ _

lemma scale_depth (W : Affine A) (n : ℕ) (p : Raw A) :
    (scale W n p).depth (4*bits n) := times_depth _ _ _ _

def maxQueries (q j : ℕ) := 4*bits q + (2+(4*bits j + (2+(4*bits (q+1)+2))))

lemma test_depth (W : Affine A) (q j : ℕ) (p : Raw A) :
    (test W q j p).depth (maxQueries q j) := by
  unfold test maxQueries
  apply (scale_depth ..).bind
  intro a
  apply (plus_depth ..).bind
  intro b
  apply (scale_depth ..).bind
  intro c
  apply (plus_depth ..).bind
  intro d
  apply (scale_depth ..).bind
  intro e
  exact equal_depth ..

variable [Field K] [Field L] [Algebra K A] [Algebra K L] [DecidableEq L]
  {φ : A →ₐ[K] L} {W : Affine A} {V : Affine L}
  {P : V.Point} {p : Raw A}

lemma times_correct (curve : W.map φ.toRingHom = V) (ok : Eval φ P p)
    {b n : ℕ} (small : n < 2^b) : (times W p b n).WP φ (Eval φ (n • P)) := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at small
    rw [show n=0 by omega, zero_smul]
    exact True.intro
  | succ b ih =>
    rw [pow_succ] at small
    rw [times]
    apply (ih (n:=n/2) (by omega)).bind
    intro t ht
    apply (plus_correct curve ht ht).bind
    intro u hu
    split
    · rw [← add_smul, show n/2+n/2=n by omega] at hu
      exact hu
    · apply (plus_correct curve hu ok).mono
      intro z hz
      rw [← add_smul, ← succ_nsmul, show n/2+n/2+1=n by omega] at hz
      exact hz

lemma scale_correct (curve : W.map φ.toRingHom = V) (ok : Eval φ P p) (n : ℕ) :
    (scale W n p).WP φ (Eval φ (n • P)) := times_correct curve ok Nat.lt_log2_self

variable [Fintype K]

lemma power_correct {V : Affine K} {P : (V⁄L).Point} (ok : Eval φ P p) :
    Eval φ (frob V L P) (power (Fintype.card K) p) := by
  cases p with
  | zero => rw [eval_zero ok, map_zero]; exact True.intro
  | xy x y =>
    obtain ⟨h,rfl⟩ := eval_xy ok
    rw [power, bits, squareMultiply_eq x Nat.lt_log2_self, squareMultiply_eq y Nat.lt_log2_self]
    exact ⟨map_pow φ _ _, map_pow φ _ _⟩

theorem test_correct {V : Affine K} {P : (V⁄L).Point}
    (curve : W.map φ.toRingHom = V⁄L) (ok : Eval φ P p) (j : ℕ) :
    (test W (Fintype.card K) j p).WP φ (fun answer =>
      answer = true ↔ frob V L (frob V L P) + Fintype.card K • P + j • frob V L P =
        (Fintype.card K+1) • frob V L P) := by
  unfold test
  have r := power_correct ok
  have s := power_correct r
  apply (scale_correct curve ok _).bind
  intro a ha
  apply (plus_correct curve s ha).bind
  intro b hb
  apply (scale_correct curve r _).bind
  intro c hc
  apply (plus_correct curve hb hc).bind
  intro d hd
  apply (scale_correct curve r _).bind
  intro e he
  exact equal_correct hd he

end ECDLP.GroupReduction.Trace.Raw
