import Review.formal.TateLaurentFind

/-!
# Scalar logarithms and generator tests without a supplied factorization
The admissible polynomial in the small characteristic permits a scan of
all exponents and all residues. No group logarithm in the target field
enters this computation.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Finset Integer
variable {q N P j : Nat} [Fact q.Prime]

def hit {g x : ZMod q} (hq : q≤N) (a : Register N P 0 1 g.val)
    (b : Register N P 0 1 x.val) (hj : j≤N) :
    Register N P 3 7 (bit (decide (g^j=x))) := by
  refine Register.cast ?_ (((power hq a hj).sub b).mark Register.one)
  simp only [bit,sub_eq_zero,Int.natCast_inj,(ZMod.val_injective q).eq_iff,decide_eq_true_eq]

def log (hq : q≤N) (g x : ZMod q) :
    Register N P 7 23 (Aux.log g x) :=
  seek _ (by omega) fun _ hj => hit hq (label hq g) (label hq x) (by omega)

def matchesFor (g x : ZMod q) : Int :=
  ∑ j ∈ range (q-1), bit (decide (g^j=x))

theorem missing (g x : ZMod q) :
    matchesFor g x=0 ↔ ∀ j<q-1, g^j≠x := by
  rw [matchesFor, sum_eq_zero_iff_of_nonneg]
  · simp [bit]
  intro j _
  unfold bit
  split <;> simp

def total (g : ZMod q) : Int :=
  ∑ i ∈ range q, if matchesFor g i=0 then (i:Int) else 0

theorem full (g : ZMod q) : Aux.full g ↔ g≠0 ∧ total g=0 := by
  rw [Aux.full_iff,total,sum_eq_zero_iff_of_nonneg
    (fun i _ => by split <;> simp)]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro u i hi
    split
    · rename_i zero
      rw [Int.natCast_eq_zero]
      by_contra ne
      have nz : (i:ZMod q)≠0 := by
        rw [ne_eq,←ZMod.val_eq_zero,ZMod.val_natCast_of_lt (mem_range.mp hi)]
        exact ne
      have v := u _ nz
      exact (missing _ _).mp zero _ v.2 v.1
    rfl
  intro h x hx
  have e : ∃ j<q-1, decide (g^j=x) := by
    by_contra! no
    have z := h x.val (mem_range.mpr x.val_lt)
    rw [ZMod.natCast_zmod_val,ite_eq_left ((missing _ _).mpr (by simpa using no)),
      Int.natCast_eq_zero,ZMod.val_eq_zero] at z
    contradiction
  have r := Aux.find_correct _ e
  exact ⟨of_decide_eq_true r.2,r.1⟩

def check (hq : q≤N) {g : ZMod q} (v : Register N P 0 1 g.val) :
    Register N P 8 17 (bit (Aux.full g)) := by
  let m : ∀ i, i<q → Register N P 4 8 (matchesFor g i) := by
    intro i hi
    let z : Register N P 0 1 (i:ZMod q).val := by
      rw [ZMod.val_natCast_of_lt hi]
      exact Register.nat i (hi.le.trans hq)
    exact Register.sum (by omega) (f:=fun j => bit (decide (g^j=(i:ZMod q))))
      fun j hj => hit hq v z (by omega)
  let t : Register N P 6 11 (total g) := Register.sum hq
    (f:=fun i => if matchesFor g i=0 then (i:Int) else 0)
    fun i hi => (m i hi).mark (Register.nat i (hi.le.trans hq))
  refine Register.cast ?_ ((v.mark Register.one).mark (t.mark Register.one))
  simp only [bit,full,Int.natCast_eq_zero,ZMod.val_eq_zero]
  split_ifs <;> simp_all

def base (hq : q≤N) : Register N P 12 43 (Aux.base q).val := by
  let b := fun i : Nat => Aux.full (i:ZMod q)
  have l : Aux.find b q<q := by
    have z := Aux.base_full (q:=q)
    exact (Aux.find_correct b ⟨(Aux.base q).val,(Aux.base q).val_lt,
      by simpa only [b,ZMod.natCast_zmod_val] using z⟩).1
  rw [Aux.base,ZMod.val_natCast_of_lt l]
  refine seek b hq (d:=8) (k:=17) (fun i hi => check hq ?_)
  rw [ZMod.val_natCast_of_lt hi]
  exact Register.nat _ (hi.le.trans hq)

end ECDLP.Tate.Schedule.LaurentReader
