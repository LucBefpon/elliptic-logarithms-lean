import Review.formal.ProblemProof
import Review.formal.ProblemSanity

/-! Keep the uniform guarantee, exact group answers and uniqueness of all literal runs. -/

namespace EllipticLogarithm.FixedLiteral
set_option autoImplicit false
open Polynomial WeierstrassCurve Turing

variable {m n : ℕ} (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D : ℕ)

def bounds (b L t S : ℕ) : Prop :=
  (t:ℝ) ≤ (2:ℝ)^((C:ℝ)*Real.sqrt ((b:ℝ)*Real.log b)) ∧ S+1 ≤ (b+1)^D ∧
  (t:ℝ) ≤ (2:ℝ)^((C:ℝ)*Real.sqrt ((L:ℝ)*Real.log L)) ∧ S+1 ≤ (L+1)^D

/-- The universally quantified body of the public statement, with its machine fixed. -/
def solves : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (h : f.Monic) [Fact (Irreducible f)]
    (W : Affine (AdjoinRoot f)) [W.IsElliptic] (P Q : W.Point),
  let b := (p^f.natDegree).log2+1
  let x := input h W P Q
  let L := x.length
  b ≤ L ∧ L ≤ 128*b ∧
  ∃ u v t S : ℕ, answer P Q u v ∧ run M x (pair (nat u) (nat v)) t S ∧ bounds C D b L t S

theorem statement_iff :
    statement ↔ ∃ (m n : ℕ) (M : TM0.Machine (Fin (m+4)) (Fin (n+1))) (C D : ℕ),
      solves M C D := Iff.rfl

variable {G : Type} [AddCommGroup G]

def expected (P Q : G) (u v : ℕ) : Prop :=
  addOrderOf P = u ∧ match v with
  | 0 => Q ∉ AddSubgroup.zmultiples P
  | k+1 => k < u ∧ k • P = Q

theorem expected_unique {P Q : G} {u v a b : ℕ} (ha : answer P Q a b)
    (he : expected P Q u v) : a = u ∧ b = v := by
  obtain ⟨ord,no,yes⟩ := group_meaning ha
  obtain ⟨order,log⟩ := he
  refine ⟨ord.trans order,?_⟩
  cases v with
  | zero => exact no.mpr log
  | succ k =>
    rw [order] at yes
    exact (yes k).mpr log

/-- The output word, time of halting and two natural numbers are all forced. -/
def checked {p : ℕ} {f : (ZMod p)[X]} (h : f.Monic)
    {W : Affine (AdjoinRoot f)} [Fact p.Prime] [Fact (Irreducible f)]
    (P Q : W.Point) (u v : ℕ) (x y : List Bool) : Prop :=
  input h W P Q = x ∧ pair (nat u) (nat v) = y ∧ answer P Q u v ∧
  (∀ a b, answer P Q a b → a = u ∧ b = v) ∧
  ∃ t S, run M x y t S ∧ bounds C D ((p^f.natDegree).log2+1) x.length t S ∧
    ∀ z t' S', run M x z t' S' → t' = t ∧ z = y

variable {M C D}

theorem check {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} {h : f.Monic}
    [Fact (Irreducible f)] {W : Affine (AdjoinRoot f)} [W.IsElliptic] {P Q : W.Point}
    {u v : ℕ} {x y : List Bool} (ok : solves M C D)
    (hx : input h W P Q = x) (hy : pair (nat u) (nat v) = y) (he : expected P Q u v) :
    checked M C D h P Q u v x y := by
  obtain ⟨_,_,a,b,t,S,ha,path,budget⟩ := ok p f h W P Q
  obtain ⟨rfl,rfl⟩ := expected_unique ha he
  rw [hx,hy] at path
  rw [hx] at budget
  exact ⟨hx,hy,ha,fun _ _ g => answer_unique g ha,t,S,path,budget,
    fun _ _ _ g => run_unique g path⟩

theorem checked_eval {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} {h : f.Monic}
    [Fact (Irreducible f)] {W : Affine (AdjoinRoot f)} {P Q : W.Point}
    {u v : ℕ} {x y : List Bool} (result : checked M C D h P Q u v x y) :
    TM0.eval M (tape m x) = Part.some (ListBlank.mk (tape m y)) := by
  obtain ⟨_,_,_,_,_,_,path,_⟩ := result
  exact Part.eq_some_iff.mpr path.2.2.1

end EllipticLogarithm.FixedLiteral
