import Review.formal.TateDigits

/-!
# Deterministic auxiliary nodes
A unit g of order greater than 8·2^m supplies both anchors and all the
initial nodes g^(2^j). Existence over any sufficiently large finite
field follows from cyclicity. Full order is not required by the check.
-/
namespace ECDLP.Tate.Path
set_option autoImplicit false
noncomputable section
open Finset ECDLP.Tate.Lattice
variable {I K : Type} [Field K] {m H : Nat}

theorem generator [Fintype K] (room : 8*2^m<Fintype.card K-1) :
    ∃ g : Kˣ, 8*2^m<orderOf g := by
  obtain ⟨g,e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card] at e
  exact ⟨g,e.symm ▸ room⟩

theorem short (g : Kˣ) {j : Int} (nz : j≠0) (lt : j.natAbs<orderOf g) :
    Char.powers g j ≠ 1 := by
  intro e
  have d : orderOf g ∣ j.natAbs := by
    have v := Int.natAbs_dvd_natAbs.mpr (orderOf_dvd_iff_zpow_eq_one.mpr
      (show g^j=1 from Units.ext e))
    simpa using v
  exact lt.not_ge (Nat.le_of_dvd (by omega) d)

theorem val_sum (c : Char K) (f : I → Int) (s : Finset I) :
    c (∑ i ∈ s, f i) = ∏ i ∈ s, c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c.zero]
  | @insert i t ni ih => rw [sum_insert ni,prod_insert ni,c.add,ih]

variable (g : Kˣ) (room : 8*2^m<orderOf g)

def node (j : Nat) (lt : j<m) : Node K where
  h := (g:K)^(2^j)
  nz := pow_ne_zero _ g.ne_zero
  fourth := by
    rw [←pow_mul]
    have b : 2^j<(2:Nat)^m := pow_lt_pow_right₀ (by decide) lt
    have n : 0<2^j*4 := by positivity
    have e := pow_ne_one_of_lt_orderOf n.ne' (show 2^j*4<orderOf g by omega)
    exact fun h => e (Units.ext (by simpa using h))

theorem node_char (j : Nat) (lt : j<m) :
    (node g room j lt).char=(Char.powers g).scale (2^j) := by
  apply Char.eq_one_value
  rw [Node.char_one]
  change (g:K)^(2^j)=Char.powers g (↑((2:Nat)^j)*1)
  rw [←Char.natPow,Char.powers_one]

variable [Fintype I]

def nodes (rank : I → Nat) (lt : ∀ i, rank i<m) (i : I) := node g room (rank i) (lt i)

theorem independent (rank : I → Nat) (lt : ∀ i, rank i<m) (inj : Function.Injective rank) :
    Independent (nodes g room rank lt) := by
  intro v h
  let l := ∑ i, (2:Int)^rank i*v i
  have ⟨b,z⟩ : l.natAbs<2^m ∧ l≠0 := bits_small rank v inj lt h
  have e : monomial (fun i => (nodes g room rank lt i).char) v 2=Char.powers g (l*2) := by
    unfold l
    rw [sum_mul,val_sum]
    simp only [monomial,nodes,node_char,Char.scale,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [e]
  exact short g (by omega) (by omega)

end
end ECDLP.Tate.Path
