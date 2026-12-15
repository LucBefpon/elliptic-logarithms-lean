import Review.formal.TateRAMIndex

/-! # Uniform case selection and digit access, with empty summands allowed -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}

theorem _root_.ECDLP.RAM.NatE.over (t : NatE e n) (w : Over e f r) :
    NatE f (fun j => n (r j)) := t.lift w
theorem _root_.ECDLP.RAM.IntE.over {v : ι → ℤ} (t : IntE e v) (w : Over e f r) :
    IntE f (fun j => v (r j)) := t.lift w
theorem _root_.ECDLP.RAM.BoolE.over {v : ι → Bool} (t : BoolE e v) (w : Over e f r) :
    BoolE f (fun j => v (r j)) := t.lift w

namespace IndexE
theorem select {u : ∀ i, I i ⊕ J i}
    (h : IndexE e (fun i => (a i).combine (b i)) u)
    (len : NatE e (fun i => (a i).size)) (F : ∀ i, I i ⊕ J i → Data)
    (l : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
        Build f (fun v => F (r v) (.inl (j v))))
    (m : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, J (r v), IndexE f (fun v => b (r v)) j →
        Build f (fun v => F (r v) (.inr (j v)))) :
    Build e (fun i => F i (u i)) := by
  let c := fun i => (u i).isLeft = true
  have t : BoolE e (fun i => decide (c i)) := by
    apply BoolE.congr (h.ord.lt len)
    intro i
    unfold c
    cases u i with
    | inl j =>
      change decide (((a i).enum.symm j).val < (a i).size) = true
      exact decide_eq_true (Fin.isLt _)
    | inr j =>
      change decide ((a i).size + ((b i).enum.symm j).val < (a i).size) = false
      exact decide_eq_false (by omega)
  apply Build.branch c t
  · let w := Over.restrict e c
    have all : ∀ v : {i // c i}, ∃ j, u v.val = .inl j := by
      intro v
      have q : (u v.val).isLeft = true := v.property
      cases eq : u v.val with
      | inl i => exact ⟨i,rfl⟩
      | inr i => rw [eq] at q; contradiction
    choose j hj using all
    have idx : IndexE (e.pull (Subtype.val : {i // c i} → ι)) (fun v => a v.val) j := by
      refine ⟨(h.ord.over w).congr ?_⟩
      intro v
      rw [hj v]
      rfl
    exact (l w j idx).congr (fun v => by rw [hj v])
  let w := Over.restrict e (fun i => ¬c i)
  have all : ∀ v : {i // ¬c i}, ∃ j, u v.val = .inr j := by
    intro v
    have q : ¬ (u v.val).isLeft = true := v.property
    cases eq : u v.val with
    | inr i => exact ⟨i,rfl⟩
    | inl i => rw [eq] at q; contradiction
  choose j hj using all
  have idx : IndexE (e.pull (Subtype.val : {i // ¬c i} → ι)) (fun v => b v.val) j := by
    refine ⟨((h.ord.over w).sub (len.over w)).congr ?_⟩
    intro v
    rw [hj v]
    exact Nat.add_sub_cancel_left _ _
  exact (m w j idx).congr (fun v => by rw [hj v])

theorem bool {s : ι → Bool} (h : IndexE e (fun _ => Axes.mk 2 finTwoEquiv) s) :
    BoolE e s :=
  NatE.congr h.ord (fun i => by cases s i <;> rfl)

theorem power {k : ℕ} {s : ∀ i, I i → Fin k} (h : IndexE e (fun i => (a i).powers k) s)
    (m : AxisE e a) (j : IndexE e a x) :
    NatE e (fun i => (s i (x i)).val) := by
  have t := (NatE.lit e k).pow j.ord (m.dim.poly.down (fun i => (Fin.isLt _).le))
  apply ((h.ord.div t).mod (NatE.lit e k)).congr
  intro i
  exact congrArg (fun y => (y (x i)).val) (((a i).powers k).enum.apply_symm_apply (s i))

theorem sign {s : ∀ i, I i → Bool} (h : IndexE e (fun i => (a i).signs) s)
    (m : AxisE e a) (j : IndexE e a x) :
    BoolE e (fun i => s i (x i)) := by
  have t := (NatE.lit e 2).pow j.ord (m.dim.poly.down (fun i => (Fin.isLt _).le))
  apply BoolE.congr (((h.ord.div t).mod (NatE.lit e 2)).eq (NatE.lit e 1))
  intro i
  have v := congrFun ((a i).signs.enum.apply_symm_apply (s i)) (x i)
  refine Eq.trans ?_ v
  have aux (l r : ℕ) : decide (l=r) = (l == r) := by
    apply Bool.eq_iff_iff.mpr
    simp
  exact aux _ _
end IndexE
end ECDLP.Tate.Uniform
