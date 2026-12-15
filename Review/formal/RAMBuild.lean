import Review.formal.RAMMachine
/-!
# Compositional rules for a single program on a family of inputs
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}

namespace Build

theorem size (h : Build e f) : Poly e.s (fun i => (f i).size) := by
  obtain ⟨c,q,_,p⟩ := h
  exact p.down (fun i => by rw [←q]; exact Run.fits _)

theorem congr (h : Build e f) (eq : ∀ i, f i = g i) : Build e g := funext eq ▸ h

theorem pull (h : Build e f) (r : κ → ι) :
    Build (e.pull r) (fun j => f (r j)) := by
  obtain ⟨c,q,t,p⟩ := h
  exact ⟨c,fun _ => q _,subexp_pull t r,poly_pull p r⟩

theorem atom (c : Cmd) (hc : ∀ i, c.eval (e.arg i) = Run.atom (e.arg i) (f i))
    (h : Poly e.s (fun i => (f i).size)) : Build e f :=
  ⟨c,fun i => by rw [hc]; rfl,
    (Bound.lit _ 1).down (fun i => by rw [hc]; exact le_rfl),
    ((e.room.add h).add (Bound.lit _ 1)).down (fun i => by rw [hc]; exact le_rfl)⟩

theorem arg (e : Env ι) : Build e e.arg :=
  atom .arg (fun _ => rfl) e.room

def outputEnv (h : Build e f) : Env ι := ⟨e.s,f,h.size⟩

theorem comp (h : Build e f) (q : Build h.outputEnv g) : Build e g := by
  obtain ⟨b,bq,bt,bp⟩ := q
  change ∀ i, (b.eval (f i)).out = g i at bq
  change Subexp e.s (fun i => (b.eval (f i)).ticks) at bt
  change Poly e.s (fun i => (b.eval (f i)).peak) at bp
  obtain ⟨a,aq,atime,ap⟩ := h
  refine ⟨.seq a b,?_, ((atime.add bt).add (Bound.lit _ 1)).down ?_,
    ((ap.add bp).add (Bound.lit _ 1)).down ?_⟩
  · intro i
    simp only [Cmd.eval,Run.thenDo,aq,bq]
  · intro i
    simp only [Cmd.eval,Run.thenDo,aq,le_refl]
  · intro i
    simp only [Cmd.eval,Run.thenDo,aq,le_refl]

theorem pair (a : Build e f) (b : Build e g) :
    Build e (fun i => .pair (f i) (g i)) := by
  obtain ⟨c,h,t,p⟩ := a
  obtain ⟨d,j,w,q⟩ := b
  exact ⟨.pair c d,fun i => by simp only [Cmd.eval,Run.pair,h,j],
    (t.add w).add (Bound.lit _ 1),((e.room.add p).add q).add (Bound.lit _ 1)⟩

theorem fst (a : Build e (fun i => .pair (f i) (g i))) : Build e f :=
  a.comp (atom .first (fun _ => rfl) (a.size.down (fun _ => by simp only [Data.size_pair];omega)))

theorem snd (a : Build e (fun i => .pair (f i) (g i))) : Build e g :=
  a.comp (atom .second (fun _ => rfl) (a.size.down (fun _ => by simp only [Data.size_pair];omega)))

theorem weaken (h : Build e f) (g : ι → Data) (q : Poly e.s (fun i => (g i).size)) :
    Build (e.push g q) f := by
  have a : Build (e.push g q) e.arg := (arg (e.push g q)).fst
  exact a.comp h

theorem pushRight (e : Env ι) (g : ι → Data) (q : Poly e.s (fun i => (g i).size)) :
    Build (e.push g q) g := (arg (e.push g q)).snd

theorem letE (h : Build e f) (q : Build (e.push f h.size) g) : Build e g :=
  ((arg e).pair h).comp q

theorem tag (h : Build e f) : NatE e (fun i => (f i).tag) :=
  h.comp (atom .tag (fun _ => rfl) ((Bound.lit _ 3).down (fun i => by
    change (Data.n (f i).tag).size ≤ 3
    cases f i
    · exact (by decide : (Data.n 0).size ≤ 3)
    · exact (by decide : (Data.n 1).size ≤ 3))))

end Build

theorem split_bound (p : ι → Prop) {w : Base ι} {h : ι → ℕ}
    (yes : ∃ k : ℕ, ∀ i : {i // p i}, h i.val ≤ (w.size i.val)^k)
    (no : ∃ k : ℕ, ∀ i : {i // ¬ p i}, h i.val ≤ (w.size i.val)^k) :
    Bound w h := by
  obtain ⟨j,H⟩ := yes
  obtain ⟨k,L⟩ := no
  refine ⟨max j k, fun i => ?_⟩
  have u : 0 < w.size i := (by decide : 0 < 2).trans_le (w.two _)
  by_cases d : p i
  · exact (H ⟨i,d⟩).trans (Nat.pow_le_pow_right u (le_max_left _ _))
  · exact (L ⟨i,d⟩).trans (Nat.pow_le_pow_right u (le_max_right _ _))

theorem Build.branch (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (yes : Build (e.pull (Subtype.val : {i // p i} → ι)) (fun i => f i.val))
    (no : Build (e.pull (Subtype.val : {i // ¬p i} → ι)) (fun i => f i.val)) :
    Build e f := by
  obtain ⟨c,cv,ct,cp⟩ := h
  obtain ⟨a,av,atime,ap⟩ := yes
  obtain ⟨b,bv,bt,bp⟩ := no
  let v := fun i => if (c.eval (e.arg i)).out.num = 0 then b.eval (e.arg i) else a.eval (e.arg i)
  have y (i : {i // p i}) : v i.val = a.eval (e.arg i.val) := by
    simp only [v,cv,Data.num_n,decide_eq_true i.property,Bool.toNat_true,one_ne_zero,ite_false]
  have n (i : {i // ¬p i}) : v i.val = b.eval (e.arg i.val) := by
    simp only [v,cv,Data.num_n,decide_eq_false i.property,Bool.toNat_false,ite_true]
  have t : Subexp e.s (fun i => (v i).ticks) := by
    apply split_bound p
    · simp_rw [y]; exact atime
    · simp_rw [n]; exact bt
  have s : Poly e.s (fun i => (v i).peak) := by
    apply split_bound p
    · simp_rw [y]; exact ap
    · simp_rw [n]; exact bp
  refine ⟨.branch c a b,?_,(ct.add t).add (Bound.lit _ 1),(cp.add s).add (Bound.lit _ 1)⟩
  intro i
  change (v i).out = f i
  by_cases d : p i
  · rw [show v i = _ from y ⟨i,d⟩]
    exact av ⟨i,d⟩
  · rw [show v i = _ from n ⟨i,d⟩]
    exact bv ⟨i,d⟩

theorem Build.ite (p : ι → Prop) [DecidablePred p] (h : BoolE e (fun i => decide (p i)))
    (yes : Build e f) (no : Build e g) : Build e (fun i => if p i then f i else g i) :=
  branch p h ((yes.pull _).congr (fun i => (ite_eq_left i.property).symm))
    ((no.pull _).congr (fun i => (ite_eq_right i.property).symm))

end ECDLP.RAM

