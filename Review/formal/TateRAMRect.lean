import Review.formal.TateRAMGate

/-! # First-order access to rectangle endpoints and lengths -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Laurent
variable {u : ∀ i, I i → ℤ} {l : ι → Slots} {z : ι → Marker.Gate} {b' : ι → Fin 4}
    {g : ι → Gates} {q : ∀ i, Choice (g i)}

theorem SlotsE.index {t : ι → Fin 4} (s : SlotsE e l) (v : NatE e (fun i => (t i).val)) :
    IntE e (fun i => l i (t i)) := by
  let cond (j : Fin 4) := v.eq (NatE.lit e j)
  refine (IntE.ite _ (cond 0) (s.read 0) (IntE.ite _ (cond 1) (s.read 1)
    (IntE.ite _ (cond 2) (s.read 2) (s.read 3)))).congr ?_
  intro i
  generalize t i = j
  fin_cases j <;> rfl

theorem SlotsE.select {v : ι → Slots} (c : ι → Prop) [DecidablePred c]
    (p : BoolE e (fun i => decide (c i))) (h : SlotsE e l) (k : SlotsE e v) :
    SlotsE e (fun i => if c i then l i else v i) :=
  ⟨fun j => (IntE.ite c p (h.read j) (k.read j)).congr (fun i => by split <;> rfl)⟩

theorem SlotsE.congr {v : ι → Slots} (h : SlotsE e l) (u : ∀ i, l i=v i) :
    SlotsE e v := funext u ▸ h

theorem slotsFour {p q s t : ι → ℤ} (h : IntE e p) (k : IntE e q)
    (l : IntE e s) (m : IntE e t) : SlotsE e (fun i => ![p i,q i,s i,t i]) := by
  constructor
  intro j
  fin_cases j
  · exact h
  · exact k
  · exact l
  exact m

theorem GateE.lo (h : GateE e z) (d : NatE e n)
    (choice : NatE e (fun i => (b' i).val)) :
    SlotsE e (fun i => (rect (n i) (z i) (b' i)).lo) := by
  let c := IntE.lit e 0
  let t := ((IntE.natCast d).add (IntE.lit e 1)).neg
  have center : SlotsE e (fun _ _ => 0) := ⟨fun _ => c⟩
  have side := slotsFour t c c c
  have wild : SlotsE e (fun i _ => -((n i:ℤ)+1)) := ⟨fun _ => t⟩
  refine SlotsE.congr (SlotsE.select _ (h.kind.eq (NatE.lit e 0))
    (SlotsE.select _ (choice.lt (NatE.lit e 2)) center side) wild) ?_
  intro i
  cases z i with
  | step j f => by_cases a : (b' i).val < 2 <;> simp [a,rect,tag,Rect.center,Rect.side]
  | delta | left | right => rfl

theorem GateE.len (h : GateE e z) (d : NatE e n)
    (choice : NatE e (fun i => (b' i).val)) :
    SlotsE e (fun i => (rect (n i) (z i) (b' i)).len) := by
  let t := IntE.natCast d
  let c := IntE.lit e 1
  let x := t.add c
  let w := ((IntE.lit e 2).mul x).add c
  let m := IntE.natCast (((NatE.lit e 2).mul (h.snd.div (NatE.lit e 2))).add (NatE.lit e 1))
  have center := slotsFour x x m c
  have side := slotsFour w t x c
  have wild : SlotsE e (fun i _ => 2*((n i:ℤ)+1)+1) := ⟨fun _ => w⟩
  refine SlotsE.congr (SlotsE.select _ (h.kind.eq (NatE.lit e 0))
    (SlotsE.select _ (choice.lt (NatE.lit e 2)) center side) wild) ?_
  intro i
  cases z i with
  | step j f => by_cases a : (b' i).val < 2 <;> simp [a,rect,tag,last,Rect.center,Rect.side]
  | delta | left | right => rfl

end ECDLP.Tate.Uniform
