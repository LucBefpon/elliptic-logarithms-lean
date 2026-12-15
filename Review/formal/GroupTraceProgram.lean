import Review.formal.GroupQuotient

/-!
A first-order arithmetic program only asks the current algebra for a
zero decision or a multiplicative inverse. Proofs quantify over all
permitted answers. Runtime follows one path and never splits the algebra.
-/
namespace ECDLP.GroupReduction.Trace

inductive Program (A B : Type*) where
  | done : B → Program A B
  | ask : A → (Option A → Program A B) → Program A B

namespace Program
variable {A B C K L ι : Type*}

def bind (p : Program A B) (f : B → Program A C) : Program A C :=
  match p with
  | done x => f x
  | ask h k => ask h fun u => (k u).bind f

def depth (p : Program A B) (n : ℕ) : Prop :=
  match p with
  | done _ => True
  | ask _ k => 0 < n ∧ ∀ u, (k u).depth (n-1)

lemma depth.mono {p : Program A B} {m n : ℕ} (hp : p.depth m) (le : m ≤ n) : p.depth n := by
  induction p generalizing m n with
  | done => exact True.intro
  | ask h k ih =>
    rw [depth] at hp ⊢
    exact ⟨hp.1.trans_le le, fun u => ih u (hp.2 u) (by omega)⟩

lemma depth.bind {p : Program A B} {f : B → Program A C}
    {m n : ℕ} (hp : p.depth m) (hf : ∀ x, (f x).depth n) :
    (p.bind f).depth (m+n) := by
  induction p generalizing m with
  | done x => exact (hf x).mono (by omega)
  | ask h k ih =>
    rw [Program.bind, depth]
    rw [depth] at hp
    have := hp.1
    refine ⟨by omega, fun u => ?_⟩
    rw [show m+n-1 = m-1+n by omega]
    exact ih u (hp.2 u)

def run (solve : A → List A → Option A) (p : Program A B) (J : List A) : B × List A :=
  match p with
  | done x => (x,J)
  | ask h k =>
    match solve h J with
    | none => run solve (k none) (h::J)
    | some u => run solve (k (some u)) J

lemma length_le {p : Program A B} {m : ℕ} (d : p.depth m)
    (solve : A → List A → Option A) (J : List A) :
    (p.run solve J).2.length ≤ J.length + m := by
  induction p generalizing m J with
  | done x => simp [run]
  | ask h k ih =>
    rw [depth] at d
    have := d.1
    rw [run]
    split
    · have a := ih none (d.2 none) (h::J)
      simp only [List.length_cons] at a
      omega
    · rename_i u _
      have a := ih (some u) (d.2 (some u)) J
      omega

variable [Field K] [Field L] [CommRing A] [Algebra K A] [Algebra K L]

def Valid (φ : A →ₐ[K] L) (h : A) : Option A → Prop
  | none => φ h = 0
  | some u => φ h * φ u = 1

def WP (p : Program A B) (φ : A →ₐ[K] L) (post : B → Prop) : Prop :=
  match p with
  | done x => post x
  | ask h k => ∀ u, Valid φ h u → (k u).WP φ post

lemma WP.bind {p : Program A B} {f : B → Program A C}
    {φ : A →ₐ[K] L} {pre : B → Prop} {post : C → Prop} (hp : p.WP φ pre)
    (hf : ∀ x, pre x → (f x).WP φ post) : (p.bind f).WP φ post := by
  induction p with
  | done x => exact hf x hp
  | ask h k ih =>
    rw [Program.bind, WP]
    rw [WP] at hp
    exact fun u hu => ih u (hp u hu)

lemma WP.mono {p : Program A B} {φ : A →ₐ[K] L} {pre post : B → Prop}
    (hp : p.WP φ pre) (h : ∀ x, pre x → post x) : p.WP φ post := by
  induction p with
  | done x => exact h x hp
  | ask a k ih =>
    rw [WP] at hp ⊢
    exact fun u hu => ih u (hp u hu)

variable [Fintype ι] [DecidableEq K] (F : Gauss.Frame ι K A)
  {indices : List ι} (all : ∀ i, i ∈ indices)

include all in
theorem proper (p : Program A B) {J : List A} (h : Proper J) :
    Proper (p.run (Gauss.solve F indices) J).2 := by
  induction p generalizing J with
  | done => exact h
  | ask a k ih =>
    rw [run]
    split
    · rename_i no
      exact ih none (Gauss.failure all no)
    · exact ih _ h

include all in
theorem valid_run (p : Program A B) (J : List A) {φ : A →ₐ[K] L}
    (final : Kills φ (p.run (Gauss.solve F indices) J).2) :
    Kills φ J ∧ ∀ post, p.WP φ post → post (p.run (Gauss.solve F indices) J).1 := by
  induction p generalizing J with
  | done => exact ⟨final, fun _ h => h⟩
  | ask a k ih =>
    rw [run] at final ⊢
    cases e : Gauss.solve F indices a J with
    | none =>
      rw [e] at final
      obtain ⟨vanish, sound⟩ := ih none (a::J) final
      refine ⟨fun x hx => vanish x (List.mem_cons.mpr (.inr hx)), fun post hp => ?_⟩
      rw [WP] at hp
      exact sound _ (hp none (vanish a List.mem_cons_self))
    | some u =>
      rw [e] at final
      obtain ⟨vanish, sound⟩ := ih (some u) J final
      refine ⟨vanish, fun post hp => ?_⟩
      rw [WP] at hp
      exact sound _ (hp (some u) (Gauss.success all e vanish))

include all in
theorem specialization [Nontrivial A] [Module.Finite K A] [IsAlgClosed L]
    (p : Program A B) (post : (A →ₐ[K] L) → B → Prop) (spec : ∀ φ, p.WP φ (post φ)) :
    ∃ φ, post φ (p.run (Gauss.solve F indices) []).1 := by
  have nz := p.proper F all Proper.nil
  obtain ⟨φ,ok⟩ := Proper.specialize (K:=K) (L:=L) nz
  exact ⟨φ,(p.valid_run F all [] ok).2 _ (spec φ)⟩

end Program
end ECDLP.GroupReduction.Trace
