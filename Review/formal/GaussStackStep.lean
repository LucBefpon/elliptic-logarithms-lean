import Review.formal.GaussStackCode
import Review.formal.RAMFold

/-!
# Realizing a stack step from uniform code for the two local handlers
-/

namespace ECDLP.Gauss.Stack
open ECDLP.RAM ECDLP.Gauss.Growth
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {A K R : ι → Type}
variable {p : ∀ i, Program (A i) (K i) (R i)}
variable {g : ∀ i, Guard (A i) (K i) (R i)}
variable {w : ∀ i, Encoders (A i) (K i) (R i)}


theorem firstD {x : ι → Data} (u : Build e x) : Build e (fun i => (x i).first) :=
  u.comp (Build.atom .first (fun _ => rfl) (u.size.down (fun i => by
    cases x i with
    | n a => change 2 ≤ ECDLP.Parameters.bits a+1; unfold ECDLP.Parameters.bits; omega
    | pair x y => simp only [Data.first_pair,Data.size_pair]; omega)))

theorem secondD {x : ι → Data} (u : Build e x) : Build e (fun i => (x i).second) :=
  u.comp (Build.atom .second (fun _ => rfl) (u.size.down (fun i => by
    cases x i with
    | n a => change 2 ≤ ECDLP.Parameters.bits a+1; unfold ECDLP.Parameters.bits; omega
    | pair x y => simp only [Data.second_pair,Data.size_pair]; omega)))

def send (x u : Data) : Data :=
  .pair x.first (if x.second.tag = 0 then u else .pair x.second.first u)

theorem make_send {x y : ι → Data} (u : Build e x) (v : Build e y) :
    Build e (fun i => send (x i) (y i)) :=
  (firstD u).pair (Build.ite _ ((secondD u).tag.eq (NatE.lit _ 0)) v
    ((firstD (secondD u)).pair v))

theorem send_step {A K R : Type} (u : Encoders A K R) (q : Program A K R) (a : A) (ks : List K) :
    send (u.action (q.enter a)) (u.stack ks) = u.state (q.step ⟨.inl a,ks⟩) := by
  rw [Program.step]
  cases q.enter a <;> rfl

def kind {X Y : Type} : X ⊕ Y → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem kind_build {x : ∀ i, A i ⊕ R i} (b : Build e (fun i => (w i).focus (x i))) :
    NatE e (fun i => kind (x i)) := by
  apply (firstD b).congr
  intro i
  change ((w i).focus (x i)).first = .n (kind (x i))
  cases x i <;> rfl

theorem Handlers.inl (d : Handlers e p g w) (v : Over e f ρ) (a : ∀ j, A (ρ j))
    (ks : ∀ j, List (K (ρ j))) (u : ∀ j, (g (ρ j)).active (a j))
    (x : Build f (fun j => (w (ρ j)).active (a j)))
    (q : Build f (fun j => (w (ρ j)).stack (ks j))) :
    Build f (fun j => (w (ρ j)).state ((p (ρ j)).step ⟨.inl (a j),ks j⟩)) :=
  (make_send (d.enter v a u x) q).congr (fun _ => send_step _ _ _ _)

theorem Handlers.inr (d : Handlers e p g w) (v : Over e f ρ) (r : ∀ j, R (ρ j))
    (ks : ∀ j, List (K (ρ j))) (u : ∀ j, (g (ρ j)).result (r j))
    (z : ∀ j, ∀ k ∈ ks j, (g (ρ j)).stored k)
    (x : Build f (fun j => (w (ρ j)).result (r j)))
    (q : Build f (fun j => (w (ρ j)).stack (ks j))) :
    Build f (fun j => (w (ρ j)).state ((p (ρ j)).step ⟨.inr (r j),ks j⟩)) := by
  let b := fun j => ((w (ρ j)).stack (ks j)).tag = 0
  refine Build.branch b (q.tag.eq (NatE.lit _ 0)) ?_ ?_
  · let s := Subtype.val (p:=b)
    have h (j : Subtype b) : ks (s j) = [] := by
      have e : ((w (ρ (s j))).stack (ks (s j))).tag = 0 := j.property
      cases e₀ : ks (s j) with
      | nil => rfl
      | cons k l => exact False.elim (by rw [e₀] at e; exact (by decide : (1:ℕ) ≠ 0) e)
    apply (((NatE.lit _ 1).pair (x.pull s)).pair (NatE.lit _ 0)).congr
    intro j
    rw [show ks j.val = [] from h j]
    rfl
  · let s := Subtype.val (p:=fun j => ¬b j)
    have h (j : {j // ¬b j}) : ∃ k l, ks (s j) = k::l := by
      have a : ((w (ρ (s j))).stack (ks (s j))).tag ≠ 0 := j.property
      cases e₀ : ks (s j) with
      | nil => exact False.elim (a (by rw [e₀]; rfl))
      | cons k l => exact ⟨_,_,rfl⟩
    choose k l h using h
    have u₀ (j : {j // ¬b j}) := z (s j) (k j) (by rw [h]; exact List.mem_cons_self)
    have y : Build (f.pull s) (fun j => .pair ((w (ρ (s j))).stored (k j))
        ((w (ρ (s j))).stack (l j))) :=
      (q.pull s).congr (fun j => by rw [h]; rfl)
    have t := d.resume (v.trans (Over.pull f s)) k (fun j => r (s j))
      u₀ (fun j => u (s j)) y.fst (x.pull s)
    apply (((NatE.lit _ 0).pair t).pair y.snd).congr
    intro j
    rw [show ks j.val = _ from h j]
    rfl

end ECDLP.Gauss.Stack
