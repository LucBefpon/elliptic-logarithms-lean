import Review.formal.GaussRAMFoldFin

/-!
# Exact LLL clock from rational input

Both LCM folds keep a divisor of a common clearing number. The latter
is used only as a proof bound. It need not be supplied to the machine.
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


theorem QMatE.denominator (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    NatE e (fun i => DLog.RationalLLL.denominator (G i)) := by
  obtain ⟨a,u,_,b,g⟩ := v.range h p
  choose D d t c using (fun i => (g i).common)
  let F := fun i k r => (List.finRange (n i)).foldl (fun m j => Nat.lcm m (G i r j).den) k
  have f : ∀ i k, k ∣ D i → ∀ r, F i k r ∣ D i := by
    intro i k q r
    exact fold_divides _ _ (fun _ a j => Nat.lcm_dvd a ((c i r j).den_dvd (d i))) k q
  apply NatE.divisors h p b d t F (NatE.lit e 1) (fun _ => one_dvd _) f
  intro κ b₁ ρ w r y s l z
  have row := (v.lift w).rowAt r s
  apply NatE.divisors (h.lift w) (w.poly p) (w.poly b)
    (D:=fun j => D (ρ j)) (fun _ => d _) (fun _ => t _)
    (fun j m k => Nat.lcm m (G (ρ j) (r j) k).den) z l
    (fun j _ a k => Nat.lcm_dvd a ((c _ _ _).den_dvd (d (ρ j))))
  intro μ f σ a j x u _ m
  exact m.lcm (RatE.den ((row.lift a).get j u))

theorem QMatE.smul (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (w : RatE e δ) :
    QMatE e (fun i => δ i • G i) := by
  apply MatE.generate h h p p
  intro κ f ρ u j k y z
  exact RatE.mul (w.lift u) ((v.lift u).get j k y z)

theorem QMatE.fuel (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) : NatE e (fun i => DLog.RationalLLL.fuel (G i)) := by
  have d := v.denominator h p
  have m := v.smul h p (RatE.natCast d)
  have q := m.potential h p (fun i => positive_dilate (r i) _ (by
    exact_mod_cast DLog.RationalLLL.denominator_pos (G i)))
  apply (((NatE.lit e 3).mul q.num.natAbs.log2.next).add (NatE.lit e 3)).congr
  intro i
  simp only [DLog.RationalLLL.fuel,tabulate_eq]

theorem QMatE.poly_fuel (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) : Poly e.s (fun i => DLog.RationalLLL.fuel (G i)) := by
  obtain ⟨a,u,y,z,w⟩ := v.window h p r
  exact (p.pass y z).down fun i => (w i).fuel

end ECDLP.RAM
