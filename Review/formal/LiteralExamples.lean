import Review.formal.GroupWire
namespace ECDLP.Literal
set_option autoImplicit false
open ECDLP ECDLP.Wire ECDLP.Post.Ordinal Turing
open WeierstrassCurve WeierstrassCurve.Affine

def small3 : Record := ⟨3,1,[0],[0],[0],[0],[2],[0],some ([0],[0]),some ([1],[0])⟩

theorem eOne (r : Record) (n : ℕ) : r.element [n] = (n:r.K) := by
  simp [Record.element,ECDLP.Wire.polynomial]

instance : Fact (small3.p.Prime) := ⟨by change Nat.Prime 3; decide⟩

instance : Fact (Irreducible small3.modulus) := by
  constructor
  have h : small3.modulus = Polynomial.X := by
    change Polynomial.X ^ 1 - ECDLP.Wire.polynomial small3.p [0] = Polynomial.X
    simp [ECDLP.Wire.polynomial]
  rw [h]
  exact Polynomial.irreducible_X

instance : CharP small3.K 3 :=
  CharP.of_ringHom_of_ne_zero (AdjoinRoot.of small3.modulus) 3 (by decide)

theorem two3 : (2:small3.K) = -1 := by
  have e : (3:small3.K) = 0 := by simpa using (CharP.cast_eq_zero small3.K 3)
  rw [eq_neg_iff_add_eq_zero]
  convert e using 1
  ring

theorem zero3 : small3.element [0] = 0 := by simpa using eOne small3 0

theorem smooth3 : small3.curve.Δ ≠ 0 := by
  rw [Δ_of_char_three,b₂_of_char_three,b₄_of_char_three]
  have a : small3.curve.a₁ = 0 := zero3
  have b : small3.curve.a₂ = 0 := zero3
  have d : small3.curve.a₄ = 2 := eOne small3 2
  rw [a,b,d,two3]
  have u : (8:small3.K) ≠ 0 := by
    have q := (CharP.cast_eq_zero_iff small3.K 3 8).not.mpr (by decide)
    simpa using q
  simp [u]

theorem valid3 : small3.Valid where
  prime := Fact.out
  positive := by decide
  relation := by unfold Canonical; decide
  irreducible := Fact.out
  a₁ := by unfold Canonical; decide
  a₂ := by unfold Canonical; decide
  a₃ := by unfold Canonical; decide
  a₄ := by unfold Canonical; decide
  a₆ := by unfold Canonical; decide
  smooth := smooth3
  base := by
    change small3.OnCurve (some ([0],[0]))
    rw [Record.OnCurve]
    refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
    have a : small3.element small3.a₆ = 0 := zero3
    simp [a,eOne]
  target := by
    change small3.OnCurve (some ([1],[0]))
    rw [Record.OnCurve]
    refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
    have a : small3.element small3.a₆ = 0 := zero3
    have b : small3.element small3.a₂ = 0 := zero3
    have d : small3.element small3.a₄ = 2 := eOne small3 2
    simp [a,b,d,eOne,two3]

noncomputable def P3 := valid3.actual small3.P valid3.base
noncomputable def Q3 := valid3.actual small3.Q valid3.target

theorem pn3 : P3 ≠ 0 := Point.some_ne_zero _
theorem qn3 : Q3 ≠ 0 := Point.some_ne_zero _
theorem pk3 : 2 • P3 = 0 := by
  rw [two_smul ℕ P3]
  apply Point.add_self_of_Y_eq
  have a : small3.curve.a₁ = 0 := zero3
  have b : small3.curve.a₃ = 0 := zero3
  simp [Affine.negY,a,b,zero3]

theorem diff3 : P3 ≠ Q3 := by
  intro same
  have e : small3.element [0] = small3.element [1] := Point.X_eq_iff.mpr (Or.inl same)
  simp [eOne] at e

theorem order3 : addOrderOf P3 = 2 := by
  have h := addOrderOf_dvd_of_nsmul_eq_zero pk3
  rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
  · have z := addOrderOf_nsmul_eq_zero P3
    rw [h,one_smul ℕ P3] at z
    exact (pn3 z).elim
  exact h

theorem nonmember3 : Q3 ∉ AddSubgroup.zmultiples P3 := by
  intro mem
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  have e := (mod_addOrderOf_zsmul P3 j).trans hj
  rw [order3] at e
  have r : j % (2:ℤ) = 0 ∨ j % (2:ℤ) = 1 := by omega
  rcases r with r|r
  · rw [show ((2:ℕ):ℤ) = 2 by rfl,r,zero_zsmul P3] at e
    exact qn3 e.symm
  · rw [show ((2:ℕ):ℤ) = 2 by rfl,r,one_smul ℤ P3] at e
    exact diff3 e

def small2 : Record := ⟨2,1,[0],[0],[0],[1],[0],[0],some ([0],[0]),some ([0],[1])⟩

instance : Fact (small2.p.Prime) := ⟨by change Nat.Prime 2; decide⟩

instance : Fact (Irreducible small2.modulus) := by
  constructor
  have h : small2.modulus = Polynomial.X := by
    change Polynomial.X ^ 1 - ECDLP.Wire.polynomial small2.p [0] = Polynomial.X
    simp [ECDLP.Wire.polynomial]
  rw [h]
  exact Polynomial.irreducible_X

instance : CharP small2.K 2 :=
  CharP.of_ringHom_of_ne_zero (AdjoinRoot.of small2.modulus) 2 (by decide)

theorem zero2 : small2.element [0] = 0 := by simpa using eOne small2 0
theorem one2 : small2.element [1] = 1 := by simpa using eOne small2 1

theorem add2 : (1:small2.K) + 1 = 0 := by
  rw [one_add_one_eq_two]
  simpa using (CharP.cast_eq_zero small2.K 2)

theorem smooth2 : small2.curve.Δ ≠ 0 := by
  rw [Δ_of_char_two]
  have a : small2.curve.a₁ = 0 := zero2
  have b : small2.curve.a₃ = 1 := one2
  simp [a,b]

theorem valid2 : small2.Valid where
  prime := Fact.out
  positive := by decide
  relation := by unfold Canonical; decide
  irreducible := Fact.out
  a₁ := by unfold Canonical; decide
  a₂ := by unfold Canonical; decide
  a₃ := by unfold Canonical; decide
  a₄ := by unfold Canonical; decide
  a₆ := by unfold Canonical; decide
  smooth := smooth2
  base := by
    change small2.OnCurve (some ([0],[0]))
    rw [Record.OnCurve]
    refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
    have a : small2.element small2.a₆ = 0 := zero2
    simp [a,eOne]
  target := by
    change small2.OnCurve (some ([0],[1]))
    rw [Record.OnCurve]
    refine ⟨by unfold Canonical; decide,by unfold Canonical; decide,?_⟩
    have a : small2.element small2.a₆ = 0 := zero2
    have b : small2.element small2.a₃ = 1 := one2
    simp [a,b,eOne,add2]

noncomputable def P2 := valid2.actual small2.P valid2.base
noncomputable def Q2 := valid2.actual small2.Q valid2.target

theorem pn2 : P2 ≠ 0 := Point.some_ne_zero _

theorem pk2 : 2 • P2 = Q2 := by
  obtain ⟨h,hp⟩ := valid2.affine [0] [0] valid2.base
  obtain ⟨g,hq⟩ := valid2.affine [0] [1] valid2.target
  have a : small2.curve.a₁ = 0 := zero2
  have b : small2.curve.a₂ = 0 := zero2
  have c : small2.curve.a₃ = 1 := one2
  have d : small2.curve.a₄ = 0 := zero2
  have y : small2.element [0] ≠ small2.curve.negY (small2.element [0]) (small2.element [0]) := by
    simp [Affine.negY,a,c,zero2]
  rw [two_smul ℕ P2]
  rw [show P2 = _ from hp,show Q2 = _ from hq,Point.add_self_of_Y_ne y]
  have neg : -(1:small2.K) = 1 := (eq_neg_iff_add_eq_zero.mpr add2).symm
  simp [Affine.addX,Affine.addY,Affine.slope,Affine.negAddY,Affine.negY,a,b,c,d,zero2,one2,neg]

theorem kill2 : 3 • P2 = 0 := by
  rw [show (3:ℕ)=2+1 by rfl,succ_nsmul,pk2]
  apply Point.add_of_Y_eq rfl
  have a : small2.curve.a₁ = 0 := zero2
  have c : small2.curve.a₃ = 1 := one2
  have neg : -(1:small2.K) = 1 := (eq_neg_iff_add_eq_zero.mpr add2).symm
  simp [Affine.negY,a,c,zero2,one2,neg]

theorem order2 : addOrderOf P2 = 3 := by
  have h := addOrderOf_dvd_of_nsmul_eq_zero kill2
  rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
  · have z := addOrderOf_nsmul_eq_zero P2
    rw [h,one_smul ℕ P2] at z
    exact (pn2 z).elim
  exact h

theorem both :
    ∃ (m n : ℕ) (A : Table m n),
      (∃ t S, Trajectory (machine A) (word m (input small3)) (word m (output 2 none)) t S) ∧
      (∃ t S, Trajectory (machine A) (word m (input small2)) (word m (output 3 (some 2))) t S) := by
  obtain ⟨m,n,A,_,_,h⟩ := Conclusion.ecdlp_lists
  obtain ⟨u,v,t,S,_,o,_,no,_,_,_,_,_,path,_⟩ := h small3 valid3
  have y := no.mpr nonmember3
  rw [o.trans order3,y] at path
  obtain ⟨u',v',t',S',_,o',_,_,yes,_,_,_,_,path',_⟩ := h small2 valid2
  have y' := (yes 2).mpr ⟨by rw [o'.trans order2]; decide,pk2⟩
  rw [o'.trans order2,y'] at path'
  exact ⟨m,n,A,⟨t,S,path⟩,⟨t',S',path'⟩⟩

#print axioms both
end ECDLP.Literal

namespace ECDLP.Literal
open ECDLP ECDLP.Wire ECDLP.Post.Ordinal
def readBits (s : String) := s.toList.map (fun c => c == '1')
def tape2 := readBits "1101011010110100001110000110000110110001100001000011011011000010000101101100001011000"
def tape3 := readBits "110111101011010000111000011000011000011010110001000011011011000010000101101101100010000"
def answer2 := readBits "1011110011110"
def answer3 := readBits "101011000"

set_option maxRecDepth 2000
theorem literal :
    ∃ (m n : ℕ) (A : Table m n),
      (∃ t S, Trajectory (machine A) (word m tape3) (word m answer3) t S) ∧
      (∃ t S, Trajectory (machine A) (word m tape2) (word m answer2) t S) := by
  have x : input small2 = tape2 := by decide +kernel
  have y : input small3 = tape3 := by decide +kernel
  have u : output 3 (some 2) = answer2 := by decide +kernel
  have v : output 2 none = answer3 := by decide +kernel
  rw [←x,←y,←u,←v]
  exact both

#print axioms literal
end ECDLP.Literal
