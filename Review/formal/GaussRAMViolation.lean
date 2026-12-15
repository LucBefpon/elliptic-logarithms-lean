import Review.formal.GaussRAMCorrections

/-!
# Uniform optional records and the first adjacent violation
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.RationalLLL (sweep firstViolation potential coefficients corrections readTable read_store
  iterate fuel denominator)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.Kannan (project)
variable {δ : ι → ℚ}


def optionData (c : α → Data) : Option α → Data
  | none => .n 0
  | some x => .pair (c x) (.n 0)

abbrev GaussOptionE (e : Env ι) {A : ι → Type} (c : ∀ i, A i → Data) (x : ∀ i, Option (A i)) :=
  Build e (fun i => optionData (c i) (x i))

theorem GaussOptionE.cases {A : ι → Type} {c : ∀ i, A i → Data} {x : ∀ i, Option (A i)}
    (v : GaussOptionE e c x) {y : ι → Data}
    (none : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      (∀ j, x (ρ j) = .none) → Build f (fun j => y (ρ j)))
    (some : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ a : ∀ j, A (ρ j), (∀ j, x (ρ j) = .some (a j)) →
        Build f (fun j => c (ρ j) (a j)) → Build f (fun j => y (ρ j))) :
    Build e y := by
  let p := fun i => (optionData (c i) (x i)).tag = 0
  refine Build.branch p (v.tag.eq (NatE.lit _ 0)) ?_ ?_
  · apply none (Over.restrict e p)
    intro i
    have u : (optionData (c i.val) (x i.val)).tag = 0 := i.property
    cases k : x i.val with
    | none => rfl
    | some => rw [k] at u; contradiction
  · have hx (i : {i // ¬p i}) : ∃ a, x i.val = .some a := by
      have u : (optionData (c i.val) (x i.val)).tag ≠ 0 := i.property
      cases k : x i.val with
      | none => exact False.elim (u (by rw [k]; rfl))
      | some => exact ⟨_,rfl⟩
    choose a h using hx
    have w := Over.restrict e (fun i => ¬p i)
    exact some w a h ((v.lift w).getFirst.congr (fun i => by rw [h]; rfl))

theorem GaussOptionE.map {A B : ι → Type} {c : ∀ i, A i → Data} {d : ∀ i, B i → Data}
    {x : ∀ i, Option (A i)} (v : GaussOptionE e c x) (g : ∀ i, A i → B i)
    (b : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ a : ∀ j, A (ρ j), Build f (fun j => c (ρ j) (a j)) →
        Build f (fun j => d (ρ j) (g (ρ j) (a j)))) :
    GaussOptionE e d (fun i => (x i).map (g i)) := by
  apply v.cases
  · intro κ f ρ y t
    exact Build.congr (NatE.lit f 0) (fun i => by dsimp only; rw [t]; rfl)
  · intro κ f ρ y a t z
    exact ((b y a z).pair (NatE.lit f 0)).congr (fun i => by dsimp only; rw [t]; rfl)

abbrev ViolationPair (n : ℕ) := DLog.RationalLLL.Pair n
def violationPairData {n : ℕ} (x : ViolationPair n) := Data.pair (.n x.1.val) (.n x.2.val)
abbrev ViolationE (e : Env ι) {n : ι → ℕ} (x : ∀ i, Option (ViolationPair (n i))) :=
  GaussOptionE e (fun _ => violationPairData) x

theorem ViolationE.liftOne {x : ∀ i, Option (ViolationPair (n i))} (v : ViolationE e x) :
    ViolationE e (fun i => (x i).map (fun p => (p.1.succ,p.2.succ))) := by
  apply GaussOptionE.map v
  intro κ f ρ _ a z
  have u : NatE f (fun i => (a i).1.val) := z.fst
  have w : NatE f (fun i => (a i).2.val) := z.snd
  exact u.next.pair w.next

theorem ViolationE.adjacent (e : Env ι) (m : ι → ℕ) :
    ViolationE e (n:=fun i => m i+2) (fun _ => some (0,1)) :=
  ((NatE.lit e 0).pair (NatE.lit e 1)).pair (NatE.lit e 0)

theorem ViolationE.firstSucc {G : ∀ i, QMat (n i+2)}
    {c : ∀ i, Vector ℤ (n i+1)} {x : ∀ i, Option (ViolationPair (n i+1))}
    (v : ViolationE e x) (q : RatE e δ) (w : QMatE e G)
    (u : ZVecE e (fun i => (c i).get)) :
    ViolationE e (fun i => firstViolation (δ i) (G i) (c i) (x i)) := by
  have a : RatE e (fun i => G i 0 0) := w.get (fun _ => 0) (fun _ => 0)
    (NatE.lit e 0) (NatE.lit e 0)
  have d : RatE e (fun i => G i 1 1) := w.get (fun _ => 1) (fun _ => 1)
    (NatE.lit e 1) (NatE.lit e 1)
  have b : RatE e (fun i => G i 0 1) := w.get (fun _ => 0) (fun _ => 1)
    (NatE.lit e 0) (NatE.lit e 1)
  have z := RatE.intCast (u.get (fun _ => 0) (NatE.lit e 0))
  have test := (d.add (z.mul (((RatE.lit e 2).mul b).add (z.mul a)))).lt (q.mul a)
  apply (Build.ite _ test (ViolationE.adjacent e n) v.liftOne).congr
  intro i
  simp only [firstViolation]
  split <;> rfl

abbrev Trial (n : ℕ) := ℚ × QMat (n+1) × Vector ℤ n × Option (ViolationPair n)
def trialData {n : ℕ} (t : Trial n) :=
  Data.pair (encQ t.1) (.pair (matrixData encQ t.2.1)
    (.pair (vectorData encI t.2.2.1.get) (optionData violationPairData t.2.2.2)))

theorem ViolationE.first {G : ∀ i, QMat (n i+1)} {c : ∀ i, Vector ℤ (n i)}
    {x : ∀ i, Option (ViolationPair (n i))}
    (v : ViolationE e x) (q : RatE e δ) (w : QMatE e G)
    (u : ZVecE e (fun i => (c i).get)) (h : NatE e n) (p : Poly e.s n) :
    ViolationE e (fun i => firstViolation (δ i) (G i) (c i) (x i)) := by
  apply Build.rankCases (A:=Trial) (fun i => (δ i,G i,c i,x i)) (fun _ => trialData)
    (fun _ t => optionData violationPairData (firstViolation t.1 t.2.1 t.2.2.1 t.2.2.2))
    (q.pair (w.pair (u.pair v))) h p
  · intro κ f y _
    exact NatE.lit f 0
  · intro κ f m y b _ _
    exact ViolationE.firstSucc (n:=m) (G:=fun i => (y i).2.1) (c:=fun i => (y i).2.2.1)
      (x:=fun i => (y i).2.2.2) (δ:=fun i => (y i).1) b.snd.snd.snd b.fst b.snd.fst b.snd.snd.fst

end ECDLP.RAM
