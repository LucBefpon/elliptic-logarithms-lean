import Review.formal.TateRAMExponents

/-! # Evaluating the tagged Laurent gates at arbitrary arguments -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Laurent
variable {u : ∀ i, I i → ℤ} {l : ι → Slots} {z : ι → Marker.Gate} {b' : ι → Fin 4}
    {g : ι → Gates} {q : ∀ i, Choice (g i)}

def tag : Marker.Gate → ℕ
  | .step .. => 0
  | .delta .. => 1
  | .left .. => 2
  | .right .. => 3

def first : Marker.Gate → ℕ
  | .step i _ | .delta i _ | .left i _ | .right i _ => i

def last : Marker.Gate → ℕ
  | .step _ f => f.m
  | .delta _ j | .left _ j | .right _ j => j

structure GateE (e : Env ι) (z : ι → Marker.Gate) : Prop where
  kind : NatE e (fun i => tag (z i))
  fst : NatE e (fun i => first (z i))
  snd : NatE e (fun i => last (z i))

theorem GatesE.get (h : GatesE e g) (j : ∀ i, Row (g i))
    (hj : NatE e (fun i => (j i).val)) : GateE e (fun i => (g i).get (j i)) := by
  have t := VecE.get (x:=fun i => (g i).get) h.data j hj
  have u : Build e (fun i => Data.pair (.n (tag ((g i).get (j i))))
      (.pair (.n (first ((g i).get (j i)))) (.n (last ((g i).get (j i)))))) :=
    t.congr (fun i => by cases (g i).get (j i) <;> rfl)
  exact ⟨u.fst,u.snd.fst,u.snd.snd⟩

theorem GateE.lift (h : GateE e z) (w : Over e f r) :
    GateE f (fun i => z (r i)) := ⟨h.kind.over w,h.fst.over w,h.snd.over w⟩

theorem GateE.gate {v : ∀ i, ℕ → I i → ℤ}
    (h : GateE e z) (m : AxisE e a) (d : Signal e a u)
    (x : ∀ {n : ι → ℕ}, NatE e n → Signal e a (fun i => v i (n i)))
    (choice : NatE e (fun i => (b' i).val)) (s : SlotsE e l) :
    WordE e a (fun i => Laurent.gate (u i) (v i) (z i) (b' i) (l i)) := by
  let t := h.snd.div (NatE.lit e 2)
  let j := x h.fst
  let k := x h.snd
  have test : BoolE e (fun i => b' i == 3) := by
    refine BoolE.congr (choice.eq (NatE.lit e 3)) ?_
    intro i
    have aux (k : Fin 4) : decide (k.val = 3) = (k == 3) := by fin_cases k <;> rfl
    exact aux _
  have odd := WordE.select _ (choice.lt (NatE.lit _ 2)) (WordE.center m j t choice s)
    (WordE.side m j t test s)
  have delta := WordE.joined m d ((j.sub k).add (d.add d)) d s
  have left := WordE.joined m d (j.add (d.add d)) (k.sub d) s
  have right := WordE.joined m d (k.sub (d.add d)) (j.add d) s
  refine WordE.congr (WordE.select _ (h.kind.eq (NatE.lit _ 0)) odd
    (WordE.select _ (h.kind.eq (NatE.lit _ 1)) delta
      (WordE.select _ (h.kind.eq (NatE.lit _ 2)) left right))) ?_
  intro i
  cases z i with
  | step j f => by_cases a : (b' i).val < 2 <;> simp [a,Laurent.gate,tag,first,last]
  | delta | left | right => rfl
end ECDLP.Tate.Uniform
