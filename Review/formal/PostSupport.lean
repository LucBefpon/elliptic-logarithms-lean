import Review.formal.PostObserve

/-!
# Visited positions and the support of the tape
The interval starts at the initial head location. This invariant bounds
all nonblank cells, even cells temporarily used and subsequently erased.
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable {M : TM0.Machine Γ Λ} {i j k m n l S : ℕ}
variable {x y z : TM0.Cfg Γ Λ}

def Inside (S : ℕ) (p : View Γ Λ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ S ∧ ∀ z : ℤ, p.1+z < 0 ∨ (S:ℤ) < p.1+z → p.2.Tape.nth z = default

theorem inside_init {a : List Γ} (u : a.length ≤ S+1) :
    Inside S ((0,TM0.init a) : View Γ Λ) := by
  refine ⟨le_refl _,Int.natCast_nonneg _,?_⟩
  intro z h
  change (Tape.mk₁ a).nth z=default
  change (0:ℤ)+z < 0 ∨ (S:ℤ) < 0+z at h
  rw [Tape.mk₁,Tape.mk₂]
  cases z with
  | negSucc i =>
    change (ListBlank.mk ([] : List Γ)).nth i = _
    rw [ListBlank.nth_mk,←List.getD_default_eq_getI,List.getD_eq_getElem?_getD]
    rfl
  | ofNat i =>
    rw [show Int.ofNat i=(i:ℤ) from rfl] at h
    rw [show Int.ofNat i=(i:ℤ) from rfl,Tape.mk'_nth_nat,ListBlank.nth_mk,
      ←List.getD_default_eq_getI,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

theorem Edge.inside (u : Edge M i x j y) (h : Inside S ((i:ℤ),x)) (v : j ≤ S) :
    Inside S ((j:ℤ),y) := by
  refine ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr v,?_⟩
  intro z h'
  cases u with
  | left _ =>
    simp only [Tape.move_left_nth]
    apply h.2.2
    simp only at h' ⊢
    omega
  | right _ =>
    simp only [Tape.move_right_nth]
    apply h.2.2
    simp only at h' ⊢
    omega
  | write _ =>
    have p : z ≠ 0 := by
      simp only at h'
      omega
    simp only [Tape.write_nth,ite_eq_right p]
    exact h.2.2 z h'

theorem Path.timeline (p : Path M S i x j y n) (a : Inside S ((i:ℤ),x)) :
    ∃ r ≤ n, observe M (i,x) r=some ((j:ℤ),y) ∧
      ∀ t ≤ r, ∃ v, observe M (i,x) t=some v ∧ Inside S v := by
  induction p with
  | done _ =>
    refine ⟨0,Nat.zero_le _,rfl,fun t e => ?_⟩
    rw [show t=0 by omega]
    exact ⟨_,rfl,a⟩
  | step _ u p ih =>
    obtain ⟨r,z,b,c⟩ := ih (u.inside a p.start)
    refine ⟨r+1,Nat.succ_le_succ z,(u.next _).trans b,?_⟩
    intro t e
    cases t with
    | zero => exact ⟨_,rfl,a⟩
    | succ t =>
      rw [u.next]
      exact c t (by omega)


end ECDLP.Post

