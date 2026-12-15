import Review.formal.TateRAMJob
import Review.formal.RAMSum

/-!
# Uniform integer-vector access and the primitive Laurent words
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Laurent
variable {u v t : ∀ i, I i → ℤ} {z s k : ι → ℤ} {j : ∀ i, Key (I i)}
    {l : ι → Slots} {w w' : ∀ i, Laurent.Word (I i)}

theorem intTri (x : IntE e z) : IntE e (fun i => (tri (z i):ℤ)) := by
  refine ((x.mul (x.sub (IntE.lit _ 1))).div (IntE.lit _ 2)).congr ?_
  intro i
  rw [← tri_double]
  omega

theorem intSum (h : NatE e n) (t : Subexp e.s n) (g : ∀ i, Fin (n i) → ℤ)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        IntE f (fun v => g (r v) (j v))) :
    IntE e (fun i => Exec.sum (g i)) :=
  (IntE.sum h t g (body (tab_over h) _ (tab_index h))).congr (fun _ => (sum_eq _).symm)

theorem Extent.total (h : Extent e a) (g : ∀ i, I i → ℤ)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
        IntE f (fun v => g (r v) (j v))) :
    IntE e (fun i => (a i).total (g i)) :=
  intSum h.len h.time (fun i j => g i ((a i).enum j))
    (fun w j hj => body w _ (IndexE.enum _ j hj))

structure Signal (e : Env ι) {I : ι → Type} (a : ∀ i, Axes (I i)) (u : ∀ i, I i → ℤ) :
    Prop where
  read : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      IntE f (fun v => u (r v) (j v))

theorem Signal.lift (h : Signal e a u) (w : Over e f r) :
    Signal f (fun i => a (r i)) (fun i => u (r i)) := ⟨fun z => h.read (w.trans z)⟩
theorem Signal.get (h : Signal e a u) (l : IndexE e a x) :
    IntE e (fun i => u i (x i)) := h.read (Over.refl e) _ l
theorem Signal.add (h : Signal e a u) (k : Signal e a v) :
    Signal e a (fun i => u i + v i) :=
  ⟨fun w x l => (h.read w x l).add (k.read w x l)⟩
theorem Signal.sub (h : Signal e a u) (k : Signal e a v) :
    Signal e a (fun i => u i - v i) :=
  ⟨fun w x l => (h.read w x l).sub (k.read w x l)⟩

abbrev WordE (e : Env ι) {I : ι → Type} (a : ∀ i, Axes (I i)) (w : ∀ i, Laurent.Word (I i)) :=
  Signal e (fun i => (a i).keys) w

namespace WordE
theorem form (m : AxisE e a) (z' : IntE e z) (s' : IntE e s)
    (h : Signal e a u) {M : ∀ i, I i → I i → ℤ}
    (b : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      ∀ k : ∀ v, I (r v), IndexE f (fun v => a (r v)) k →
        IntE f (fun v => M (r v) (j v) (k v))) :
    WordE e a (fun i => word (z i) (s i) (u i) (M i)) := by
  constructor
  intro κ f r w j hj
  let F := fun l k => encI (word (z (r l)) (s (r l)) (u (r l)) (M (r l)) k)
  refine IndexE.select (a:=fun _ => Axes.mk 2 finTwoEquiv)
    (b:=fun l => (a (r l)).combine (a (r l)).pair) hj (NatE.lit _ 2) F ?_ ?_
  · intro μ d t l x hx
    have k := w.trans l
    have h' := IntE.ite (fun i => x i=true) (by simpa using hx.bool)
      (s'.over k) (z'.over k)
    exact Build.congr h' (fun i => by dsimp only; cases x i <;> rfl)
  intro μ d t l x hx
  let k := w.trans l
  let v := m.lift k
  exact IndexE.select (a:=fun i => a (r (t i))) (b:=fun i => (a (r (t i))).pair)
    hx v.len (fun i q => F (t i) (.inr q))
    (fun y => h.read (k.trans y)) (fun y _ hu =>
      let c := v.lift y
      b (k.trans y) _ (hu.fst c.len) _ (hu.snd c.len))

theorem diagonal (m : AxisE e a) (h : Signal e a u) (r : NatE e n) :
    WordE e a (fun i => Laurent.diag (u i) (n i)) :=
  form m (IntE.lit _ 0) (IntE.lit _ 0) (u:=fun _ => 0) ⟨fun _ _ _ => IntE.lit _ 0⟩
    (fun w x hx y hy => (IntE.natCast (r.over w)).mul ((h.read w x hx).mul (h.read w y hy)))

theorem shift (m : AxisE e a) (h : Signal e a u) (r : IntE e z) :
    WordE e a (fun i => Laurent.shift (u i) (z i)) :=
  form m (IntE.lit _ 0) (IntE.lit _ 0)
    (u:=fun i j => u i j*z i) ⟨fun w x hx => (h.read w x hx).mul (r.over w)⟩
    (fun _ _ _ _ _ => IntE.lit _ 0)

theorem half (m : AxisE e a) (h : Signal e a u) (r : IntE e z) :
    WordE e a (fun i => Laurent.half (u i) (z i)) :=
  let t := (IntE.lit e 2).mul (((IntE.lit e 2).mul r).sub (IntE.lit e 1))
  form m (intTri r) r
    (u:=fun i j => u i j*(2*(2*z i-1))) ⟨fun w x hx => (h.read w x hx).mul (t.over w)⟩
    (fun _ _ _ _ _ => IntE.lit _ 0)
end WordE
end ECDLP.Tate.Uniform
