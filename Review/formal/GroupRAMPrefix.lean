import Review.formal.GroupRAMAnswer

/-!
The prefix program trees are specifications. A pair of counted loops
follows the same branching rule without building either tree.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction Parameters ECDLP.Prefix
variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {n b : ι → ℕ} {q : ι → ℕ → Bool} {p : ι → Bool}

theorem BoolE.asTest (h : BoolE e p) :
    BoolE e (fun i => decide (p i=true)) := h.congr fun _ => by simp

theorem NatE.cond {x y : ι → ℕ} (h : BoolE e p) (a : NatE e x) (b : NatE e y) :
    NatE e (fun i => if p i then x i else y i) := NatE.ite _ h.asTest a b

theorem OptionE.cond {x y : ι → Option ℕ} (h : BoolE e p) (a : OptionE e x) (b : OptionE e y) :
    OptionE e (fun i => if p i then x i else y i) := OptionE.ite _ h.asTest a b

structure QueryE (e : Env ι) (q : ι → ℕ → Bool) : Prop where
  ask : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ {t : κ → ℕ},
    NatE d t → BoolE d (fun j => q (r j) (t j))

namespace QueryE

theorem lift (h : QueryE e q) (w : Over e d r) : QueryE d (fun j => q (r j)) :=
  ⟨fun g => h.ask (w.trans g)⟩

theorem cap (h : QueryE e q) (a : NatE e n) :
    QueryE e (fun i t => q i (min t (n i))) :=
  ⟨fun w _ ht => h.ask w (ht.min (a.lift w))⟩

def cut (q : ℕ → Bool) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let u := cut q n k
    let t := u+2^(n-(k+1))
    if q t then u else t

theorem cut_bound (q : ℕ → Bool) (n k : ℕ) (le : k ≤ n) :
    cut q n k + 2^(n-k) ≤ 2^n := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    have h := ih (by omega)
    rw [show n-k=(n-(k+1))+1 by omega,pow_succ] at h
    simp only [cut]
    split <;> omega

theorem cut_run (q : ℕ → Bool) (n k : ℕ) (le : k ≤ n) :
    (Prefix.split (n-k) (cut q n k)).run q = (Prefix.split n 0).run q := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    exact (show (Prefix.split (n-(k+1)) (cut q n (k+1))).run q =
        (Prefix.split (n-k) (cut q n k)).run q by
      rw [show n-k=n-(k+1)+1 by omega,Prefix.split,Program.run,cut]).trans
      (ih (by omega))

theorem splitE (h : QueryE e q) (a : NatE e n) (s : Poly e.s n) :
    OptionE e (fun i => (Prefix.split (n i) 0).run (q i)) := by
  have l := (NatE.lit e 2).pow a s
  have code : NatE e (fun i => cut (q i) (n i) (n i)) := by
    refine NatE.boundedFold a s.time (fun i => cut (q i) (n i))
      (NatE.lit _ 0) l.width ?_ ?_
    · intro i k hk
      exact (Nat.le_add_right ..).trans (cut_bound _ _ _ hk.le)
    · intro κ d r w k hk _ old
      have exp := NatE.sub (a.lift w) (hk.add (NatE.lit _ 1))
      have t := old.add ((NatE.lit _ 2).pow exp ((w.poly s).down fun _ => Nat.sub_le ..))
      exact NatE.cond (h.ask w t) old t
  refine (OptionE.present code).change ?_
  intro i
  have t := cut_run (q i) (n i) (n i) le_rfl
  rw [Nat.sub_self,Prefix.split,Program.run] at t
  exact t

def seek (q : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, j => if q (2^j) then some j else none
  | k+1, j => if q (2^j) then some j else seek q k (j+1)

theorem seek_le (q : ℕ → Bool) {k j v : ℕ} (hit : seek q k j=some v) :
    v ≤ j+k := by
  induction k generalizing j with
  | zero =>
    rw [seek] at hit
    split at hit
    · cases hit; exact le_rfl
    · contradiction
  | succ k ih =>
    rw [seek] at hit
    split at hit
    · cases hit; omega
    · have t := ih hit
      omega

theorem seek_eq (q : ℕ → Bool) (k j : ℕ) :
    (seek q k j).bind (fun v => (Prefix.split v 0).run q) = (grow k j).run q := by
  induction k generalizing j with
  | zero =>
    rw [grow,Program.run,seek]
    cases q (2^j) <;> rfl
  | succ k ih =>
    rw [grow,Program.run,seek]
    cases q (2^j)
    · exact ih _
    · rfl

theorem seekE (h : QueryE e q) (a : NatE e n) (s : Poly e.s n) :
    OptionE e (fun i => seek (q i) (n i) 0) := by
  have l := (NatE.lit e 2).pow a s
  have start := OptionE.cond (h.ask (Over.refl e) l) (OptionE.present a) (OptionE.absent e)
  refine (OptionE.fold a s.time (fun i k => seek (q i) k (n i-k))
    start (a.add (NatE.lit _ 1)).width ?_ ?_).change ?_
  · intro i k hk v hv
    have t := seek_le (q i) hv
    omega
  · intro κ d r w k hk lt old
    have exp := NatE.sub (a.lift w) (hk.add (NatE.lit _ 1))
    have p := (w.poly s).down (g:=fun j => n (r j)-(k j+1)) fun _ => Nat.sub_le ..
    have mid := (NatE.lit d 2).pow exp p
    refine (OptionE.cond (h.ask w mid) (OptionE.present exp) old).change ?_
    intro j
    have := lt j
    rw [seek,show n (r j)-k j=n (r j)-(k j+1)+1 by omega]
  · intro i
    rw [Nat.sub_self]

theorem growE (h : QueryE e q) (a : NatE e n) (s : Poly e.s n) :
    OptionE e (fun i => (Prefix.search (n i)).run (q i)) := by
  apply (h.seekE a s).casesE
  · refine (OptionE.absent _).congr ?_
    intro j
    dsimp only [Prefix.search]
    rw [← seek_eq,j.property]
    rfl
  · intro κ d r w k hk hit
    have p : Poly d.s k :=
      (w.poly s).down fun j => by simpa only [Nat.zero_add] using seek_le _ (hit j)
    refine ((h.lift w).splitE hk p).congr ?_
    intro j
    dsimp only [Prefix.search]
    rw [← seek_eq,hit j]
    rfl

theorem capped (h : QueryE e q) (a : NatE e b) (s : Poly e.s b) (c : NatE e n) :
    OptionE e (fun i => cappedSearch (b i) (n i) (q i)) := (h.cap c).growE a s

theorem read (h : QueryE e q) (a : NatE e b) (s : Poly e.s b) (c : NatE e n) :
    NatE e (fun i => readOrder (b i) (n i) (q i)) :=
  (h.capped a s c).get.add (NatE.lit _ 1)

end QueryE
end ECDLP.RAM

