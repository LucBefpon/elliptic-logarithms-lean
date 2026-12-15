import Review.formal.ProblemStatement

/-!
# Elementary cross-checks for the two public specifications

The output and exact time of every successful run are unique, even though
space is an upper bound. A natural-number absence report precisely tests
membership in the subgroup of all integer multiples. No solver imports.
-/
namespace EllipticLogarithm
set_option autoImplicit false
open Turing

theorem tape_injective (m : ℕ) : Function.Injective (fun x => ListBlank.mk (tape m x)) := by
  let digit (b : Bool) : Fin (m+4) := if b then ⟨3,by omega⟩ else ⟨2,by omega⟩
  have nonblank (b : Bool) : digit b ≠ default := by
    intro h
    have h' := congrArg Fin.val h
    cases b
    · change 2 = 0 at h'
      contradiction
    · change 3 = 0 at h'
      contradiction
  have inj : Function.Injective digit := by
    intro a b h
    have h' := congrArg Fin.val h
    cases a <;> cases b
    · rfl
    · change 2 = 3 at h'
      contradiction
    · change 3 = 2 at h'
      contradiction
    · rfl
  have aux (x y : List Bool) (h : ListBlank.mk (x.map digit) = ListBlank.mk (y.map digit)) :
      x = y := by
    induction x generalizing y with
    | nil =>
      cases y with
      | nil => rfl
      | cons b y => exact False.elim (nonblank b (congrArg ListBlank.head h.symm))
    | cons a x ih =>
      cases y with
      | nil => exact False.elim (nonblank a (congrArg ListBlank.head h))
      | cons b y =>
        have e : a=b := inj (congrArg ListBlank.head h)
        exact congrArg₂ List.cons e (ih _ (congrArg ListBlank.tail h))
  exact fun x y h => aux x y (congrArg ListBlank.tail h)

variable {m n : ℕ} {M : TM0.Machine (Fin (m+4)) (Fin (n+1))}
    {x y y' : List Bool} {t t' S S' : ℕ}

private theorem at_most (h : run M x y t S) (g : run M x y' t' S') : t ≤ t' := by
  obtain ⟨_,_,_,c,_,ic,_,sc,_,_,_,_⟩ := h
  obtain ⟨_,_,_,d,_,id',_,sd,_,_,_,hd⟩ := g
  by_contra! lt
  have same (i : ℕ) (le : i ≤ t') : c i = d i := by
    induction i with
    | zero => exact ic.trans id'.symm
    | succ i ih =>
      have e := (sc i (by omega)).1
      rw [ih (by omega),(sd i (by omega)).1] at e
      exact (Option.some.inj e).symm
  have bad := (sc t' lt).1
  rw [same t' le_rfl,hd] at bad
  contradiction

theorem run_unique (h : run M x y t S) (g : run M x y' t' S') :
    t = t' ∧ y = y' :=
  ⟨le_antisymm (at_most h g) (at_most g h),
    tape_injective m (Part.mem_unique h.2.2.1 g.2.2.1)⟩

variable {G : Type} [AddCommGroup G] {P Q : G} {u v u' v' : ℕ}

theorem group_meaning (h : answer P Q u v) :
    u = addOrderOf P ∧ (v = 0 ↔ Q ∉ AddSubgroup.zmultiples P) ∧
      ∀ k : ℕ, v = k+1 ↔ k < addOrderOf P ∧ k • P = Q := by
  obtain ⟨⟨pos,zero,minimal⟩,no,yes,_⟩ := h
  have ord : addOrderOf P = u := (addOrderOf_eq_iff pos).mpr
    ⟨zero,fun i hi hpos hz => hi.not_ge (minimal i hpos hz)⟩
  refine ⟨ord.symm,no.trans ⟨?_,?_⟩,ord.symm ▸ yes⟩
  · intro h g
    obtain ⟨k,e⟩ := AddSubgroup.mem_zmultiples_iff.mp g
    let r := k % (u:ℤ)
    have nn : 0 ≤ r := Int.emod_nonneg k (by omega)
    apply h r.toNat
    rw [← natCast_zsmul,Int.toNat_of_nonneg nn]
    unfold r
    rw [Int.emod_def,sub_zsmul,mul_comm (u:ℤ),mul_zsmul,natCast_zsmul,zero,smul_zero,neg_zero,add_zero,e]
  · exact fun out k e => out (AddSubgroup.mem_zmultiples_iff.mpr
      ⟨(k:ℤ),(natCast_zsmul P k).trans e⟩)

theorem answer_unique (h : answer P Q u v) (g : answer P Q u' v') :
    u = u' ∧ v = v' := by
  obtain ⟨a,no,yes⟩ := group_meaning h
  obtain ⟨b,miss,hit⟩ := group_meaning g
  refine ⟨a.trans b.symm,?_⟩
  cases v with
  | zero => exact (miss.mpr (no.mp rfl)).symm
  | succ k => exact ((hit k).mpr ((yes k).mp rfl)).symm

end EllipticLogarithm
