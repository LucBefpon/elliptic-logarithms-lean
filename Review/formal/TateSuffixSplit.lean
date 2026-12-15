import Review.formal.TateSuffixOrder

/-!
# The two-index split as an exact recurrence on four scalar coordinates
-/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Schedule.Lazy ECDLP.Clear
variable {I K : Type} [DecidableEq I] [Fintype I] [CommRing K]
    (E : Key I → K) (pick : Picker I) {v : I → ℤ}
open ECDLP.Tate.Uniform ECDLP.Tate.Schedule.Exec

def single (i : I) (z : ℤ) := (scalar E).eval (signOne i z)
def pair (i j : I) (ne : i ≠ j) (z t : ℤ) := (scalar E).eval (signTwo i j ne z t)

theorem value_one (h : (support v).Nonempty)
    (none : ¬ ((support v).erase (pick _ h).val).Nonempty) :
    value E pick v = single E (pick _ h).val (v (pick _ h).val) := by
  rw [value,Algebra.run,dite_eq_left h,dite_eq_right none,unpad]
  rfl

theorem value_split (hv : Lattice.Signed v) (h : (support v).Nonempty)
    (t : ((support v).erase (pick _ h).val).Nonempty) :
    let i := (pick _ h).val
    let j := (pick _ t).val
    let q := signBasis i (v i)
    let r := signBasis j (v j)
    let p := v-q-r
    value E pick v =
      if p=0 then pair E i j (Finset.mem_erase.mp (pick _ t).property).1.symm (v i) (v j)
      else combine (value E pick p) (value E pick q) (value E pick r)
        (value E pick (p+q)) (value E pick (p+r)) (value E pick (q+r)) (value E pick (q-r)) := by
  intro i j q r p
  have hi := mem_support.mp (pick _ h).property
  have hj := Finset.mem_erase.mp (pick _ t).property
  have pos : 0 < Fintype.card I := (Finset.card_pos.mpr h).trans_le (Finset.card_le_univ _)
  let k := Fintype.card I - 1
  have top : Fintype.card I = k+1 := by unfold k; omega
  conv_lhs => rw [value,top,Algebra.run,dite_eq_left h,dite_eq_left t]
  by_cases z : p=0
  · rw [ite_eq_left z,ite_eq_left z,unpad]; rfl
  rw [ite_eq_right z,ite_eq_right z]
  obtain ⟨part,u,w⟩ := split_off hv hi (mem_support.mp hj.2) hj.1.symm
  obtain ⟨ap,aq,ar,as',at',au,av⟩ := part.decrease hv z u w
  have e (x : I → ℤ) (r : Before v x) : (scalar E).run pick k x =
      value E pick x := by
    have : (support x).card < Fintype.card I := r.2.trans_le (Finset.card_le_univ _)
    exact fuel E pick k r.1 (by omega) (by omega)
  dsimp only
  rw [e _ ap,e _ aq,e _ ar,e _ as',e _ at',e _ au,e _ av]
  rfl

variable {pick} {a : Axes I}

theorem Ordered.split (ord : Ordered a pick) (hv : Lattice.Signed v) {i j : I}
    (hi : i ∈ support v) (hj : j ∈ (support v).erase i)
    (low : ∀ k ∈ support v, rank a i ≤ rank a k)
    (mid : ∀ k ∈ (support v).erase i, rank a j ≤ rank a k) :
    let q := signBasis i (v i)
    let r := signBasis j (v j)
    let p := v-q-r
    value E pick v =
      if p=0 then pair E i j (Finset.mem_erase.mp hj).1.symm (v i) (v j)
      else combine (value E pick p) (value E pick q) (value E pick r)
        (value E pick (p+q)) (value E pick (p+r)) (value E pick (q+r)) (value E pick (q-r)) := by
  have h : (support v).Nonempty := ⟨i,hi⟩
  have u : ((support v).erase i).Nonempty := ⟨j,hj⟩
  have one : (pick _ h).val=i := ord.atMin hi low
  subst i
  have two : (pick _ u).val=j := ord.atMin hj mid
  subst j
  exact value_split E pick hv h u

end ECDLP.Tate.Suffix
