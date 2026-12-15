import Review.formal.GaussRAMSearchSize

/-!
# Uniform request and continuation handlers for sphere enumeration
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

open DLog.GramShortest (first normSq vector consider bounds search)
open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.RationalGeometry (inverse)
open ECDLP.Gauss.Stack

namespace SearchCode
open ECDLP.Gauss.Quotient.Recursion.SearchStack


variable {z y : ι → List ℤ} {t : ι → List ℚ} {E : ι → ℚ}

theorem visitE (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (m : ∀ i, Window (G i) (N i) (a i) (u i))
    (q : ∀ i, Node (G i) (t i) (E i) (z i)) (r : ∀ i, (y i).length=n i)
    (d : Build e (fun i => visitData (t i,E i,z i,y i))) :
    Build e (fun i => code.action (enter (G i) (.visit (t i) (E i) (z i) (y i)))) := by
  have z₀ : CoeffE e z := d.fst.snd.snd
  have y₀ : CoeffE e y := d.snd
  have t₀ : TypedListE e encQ t := d.fst.fst
  have e₀ : RatE e E := d.fst.snd.fst
  have l := fun i => ((q i).prefix (m i)).length
  apply t₀.cases
  · intro κ f ρ w s
    have k : ∀ i, (z (ρ i)).length = n (ρ i) := by
      intro i
      simpa [s i] using l (ρ i)
    have b := QMatE.consider (v.lift w) (h.lift w) (w.poly p) (z₀.lift w)
      (y₀.lift w) k (fun i => r (ρ i))
    apply (doneE (fun _ => code) _ b).congr
    intro i
    rw [s]
    rfl
  · intro κ f ρ w c ys s g _
    have k : ∀ i, (z (ρ i)).length < n (ρ i) := by
      intro i
      have u := l (ρ i)
      rw [s i,List.length_cons] at u
      omega
    have b := QMatE.options (v.lift w) (h.lift w) (w.poly p) (z₀.lift w) k g (e₀.lift w)
    let M := fun i => Cursor.mk (c i) (ys i) (E (ρ i)) (z (ρ i))
      (options (G (ρ i)) (z (ρ i)) (c i) (E (ρ i))).2
    have aux : Build f (fun i => header (c i::ys i) (E (ρ i)) (z (ρ i))) :=
      (d.fst.lift w).congr (fun i => by dsimp only; rw [s])
    have j := jumpE (fun _ => code) (fun i => .scan (M i) (y (ρ i)))
      ((NatE.lit f 1).pair ((aux.pair b.snd).pair (y₀.lift w)))
    apply j.congr
    intro i
    rw [s]
    rfl

def next {n : ℕ} (G : QMat n) (c : Cursor) (y : List ℤ) : Request :=
  .visit c.tail (residual G c.coeff c.weight c.budget (c.left-1))
    (candidate G c.coeff c.weight c.budget (c.left-1)::c.coeff) y

theorem scan_eq {n : ℕ} (G : QMat n) (c : Cursor) (y : List ℤ) :
    code.action (enter G (.scan c y)) =
      if c.left = 0 then code.action (.done y)
      else code.action (.call (next G c y) {c with left:=c.left-1}) := by
  rcases c with ⟨_,_,_,_,_|l⟩ <;> rfl

theorem scanE {c : ι → Cursor}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (m : ∀ i, Window (G i) (N i) (a i) (u i))
    (q : ∀ i, Stored (G i) (c i)) (d : Build e (fun i => scanData (c i,y i))) :
    Build e (fun i => code.action (enter (G i) (.scan (c i) (y i)))) := by
  have z : CoeffE e (fun i => (c i).coeff) := d.fst.fst.snd.snd
  have b : RatE e (fun i => (c i).budget) := d.fst.fst.snd.fst
  have t : Build e (fun i => .pair (encQ (c i).weight) (listData encQ (c i).tail)) :=
    d.fst.fst.fst
  have k : NatE e (fun i => (c i).left) := d.fst.snd
  have l := k.sub (NatE.lit e 1)
  have r : ∀ i, (c i).coeff.length < n i := by
    intro i
    have u := ((q i).node.prefix (m i)).length
    rw [List.length_cons] at u
    omega
  have a := v.residual h p z r t.fst b l
  have g := v.candidate h p z r t.fst b l
  have j := callE (fun _ => code) (fun i => next (G i) (c i) (y i))
    (fun i => {(c i) with left:=(c i).left-1})
    ((NatE.lit e 0).pair ((t.snd.pair (a.pair (z.cons g))).pair d.snd))
    (d.fst.fst.pair l)
  have o := doneE (fun _ => code) y d.snd
  exact (Build.ite _ (k.eq (NatE.lit e 0)) o j).congr (fun _ => (scan_eq _ _ _).symm)

theorem fields_visit (r : Request) (x : Visit) (h : fields r = .inl x) :
    r = .visit x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  cases r with
  | scan => contradiction
  | visit t E z y => cases Sum.inl.inj h; rfl

theorem fields_scan (r : Request) (x : Scan) (h : fields r = .inr x) :
    r = .scan x.1 x.2 := by
  cases r with
  | visit => contradiction
  | scan c y => cases Sum.inr.inj h; rfl

theorem handlers (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (m : ∀ i, Window (G i) (N i) (a i) (u i)) :
    Handlers e (fun i => program (G i)) (fun i => guard (G i) (N i) (a i) (u i))
      (fun _ => code) := by
  constructor
  · intro κ f ρ y x w b
    apply Build.sumCases (fun i => fields (x i)) (fun _ => visitData) (fun _ => scanData) b
    · intro μ d σ l s g r
      have z := y.trans l
      have t := fun i => fields_visit _ _ (g i)
      have q (j : μ) : Node (G (ρ (σ j))) (s j).1 (s j).2.1 (s j).2.2.1 ∧
          Incumbent (s j).2.2.2 (n (ρ (σ j))) (listBits (N (ρ (σ j))) (a (ρ (σ j))) (u (ρ (σ j)))) := by
        have k := w (σ j)
        rw [t j] at k
        exact k
      have o := visitE (v.lift z) (h.lift z) (z.poly p) (fun i => m _)
        (fun i => (q i).1) (fun i => (q i).2.length) r
      exact o.congr fun i => by rw [t]; rfl
    · intro μ d σ l s g r
      have z := y.trans l
      have t := fun i => fields_scan _ _ (g i)
      have q (j : μ) : Stored (G (ρ (σ j))) (s j).1 := by
        have k := w (σ j)
        rw [t j] at k
        exact And.left k
      have o := scanE (y:=fun i => (s i).2) (v.lift z) (h.lift z) (z.poly p)
        (fun _ => m _) q r
      exact o.congr fun i => by rw [t]; rfl
  · intro κ f ρ y k r _ _ t z
    exact (NatE.lit f 1).pair (t.pair z)

end SearchCode
end ECDLP.RAM
