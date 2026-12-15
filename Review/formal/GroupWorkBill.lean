import Review.formal.GroupWork

/-!
Accounting for the polynomial-time preliminary. Counting every allocation
against the time budget, even if never reclaimed, will suffice for its
space bound. This shortcut is used only within the preliminary.
-/
namespace ECDLP.GroupReduction.Work

structure Bill (α : Type*) where
  value : α
  ticks : ℕ

variable {α β γ : Type*} {x : α} {y : β} {z : γ} {t s u v n : ℕ}
  {a : Bill α} {b : Bill β}

def Bill.atom (value : α) (ticks : ℕ) : Bill α := ⟨value,ticks⟩
def Bill.map (a : Bill α) (f : α → β) : Bill β := ⟨f a.value,a.ticks⟩
def Bill.pay (a : Bill α) (t : ℕ) : Bill α := ⟨a.value,t+a.ticks⟩
def Bill.next (a : Bill α) (f : α → Bill β) : Bill β :=
  let b := f a.value
  ⟨b.value,a.ticks+b.ticks⟩

def Bill.run (a : Bill α) : Run α := ⟨a.value,a.ticks,a.ticks⟩
def Run.bill (a : Run α) : Bill α := ⟨a.value,a.time+a.live⟩

structure Within (a : Bill α) (x : α) (t : ℕ) : Prop where
  value : a.value = x
  ticks : a.ticks ≤ t

namespace Within
lemma atom (x : α) (t : ℕ) : Within (Bill.atom x t) x t := ⟨rfl,le_rfl⟩

lemma weaken (h : Within a x t) (more : t ≤ s) : Within a x s :=
  ⟨h.value,h.ticks.trans more⟩

lemma result (h : Within a x t) {y : α} (e : x=y) : Within a y t := e ▸ h

lemma map (h : Within a x t) (f : α → β) : Within (a.map f) (f x) t :=
  ⟨congrArg f h.value,h.ticks⟩

lemma pay (h : Within a x t) (s : ℕ) : Within (a.pay s) x (s+t) :=
  ⟨h.value,Nat.add_le_add_left h.ticks _⟩

lemma next (h : Within a x t) {f : α → Bill β} (k : Within (f x) y s) :
    Within (a.next f) y (t+s) := by
  have m : Within (f a.value) y s := h.value.symm ▸ k
  exact ⟨m.value,Nat.add_le_add h.ticks m.ticks⟩

lemma fits (h : Within a x t) : Fits a.run x t t := ⟨h.value,h.ticks,h.ticks⟩

end Within

lemma Fits.bill {a : Run α} (h : Fits a x t s) : Within a.bill x (t+s) :=
  ⟨h.value,Nat.add_le_add h.time h.live⟩

/-- Every output coordinate is evaluated once and materialized. -/
def Bill.tabulate (n : ℕ) (f : Fin n → Bill α) : Bill (Vector α n) :=
  ⟨Vector.ofFn fun i => (f i).value, ∑ i, ((f i).ticks+4)⟩

lemma tabulate_bound {f : Fin n → Bill α} {plain : Fin n → α}
    (budget : ∀ i, Within (f i) (plain i) t) :
    Within (Bill.tabulate n f) (Vector.ofFn plain) (n*(t+4)) := by
  refine ⟨?_,?_⟩
  · unfold Bill.tabulate
    exact congrArg Vector.ofFn (funext fun i => (budget i).value)
  · unfold Bill.tabulate
    have le := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => Nat.add_le_add_right (budget i).ticks 4)
    simpa [Finset.sum_const,smul_eq_mul] using le

def Bill.mapList (f : α → Bill β) : List α → Bill (List β)
  | [] => .atom [] 1
  | x::xs => ((f x).next fun y => (mapList f xs).map (y::·)).pay 4

lemma mapList_bound {f : α → Bill β} {plain : α → β} (xs : List α)
    (budget : ∀ i, Within (f i) (plain i) t) :
    Within (Bill.mapList f xs) (xs.map plain) (xs.length*(t+4)+1) := by
  induction xs with
  | nil =>
    simp only [Bill.mapList,List.map_nil,List.length_nil,zero_mul,zero_add]
    exact Within.atom ..
  | cons x xs ih =>
    rw [Bill.mapList,List.map_cons,List.length_cons,Nat.succ_mul xs.length]
    exact ((Within.next (budget x) (ih.map _)).pay 4).weaken (by omega)

def Bill.concatMap (f : α → Bill (List β)) : List α → Bill (List β)
  | [] => .atom [] 1
  | x::xs => ((f x).next fun ys =>
    ((concatMap f xs).map (ys ++ ·)).pay (4*ys.length+4)).pay 4

lemma concatMap_bound {f : α → Bill (List β)} {plain : α → List β}
    (xs : List α) (budget : ∀ i, Within (f i) (plain i) t)
    (length : ∀ i, (plain i).length ≤ n) :
    Within (Bill.concatMap f xs) (xs.flatMap plain) (xs.length*(t+4*n+8)+1) := by
  induction xs with
  | nil =>
    simp only [Bill.concatMap,List.flatMap_nil,List.length_nil,zero_mul,zero_add]
    exact Within.atom ..
  | cons x xs ih =>
    rw [Bill.concatMap,List.flatMap_cons,List.length_cons,Nat.succ_mul xs.length]
    exact ((Within.next (budget x) ((ih.map _).pay _)).pay 4).weaken
      (by have := length x; omega)

end ECDLP.GroupReduction.Work
