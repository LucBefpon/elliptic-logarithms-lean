import Review.formal.GaussRAMMatrix
import Review.formal.RAMSum

/-! # Uniform exact dot and matrix products, with rational and integer entries -/

namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}


theorem QVecE.dot {x y : ∀ i, Fin (n i) → ℚ} (a : QVecE e x) (b : QVecE e y)
    (h : NatE e n) (p : Poly e.s n) : RatE e (fun i => x i ⬝ᵥ y i) := by
  have v := tab_over h
  have j : RatE (tab h) (fun i => x i.1 i.2) := (a.lift v).get (fun i => i.2) (tab_index h)
  have k : RatE (tab h) (fun i => y i.1 i.2) := (b.lift v).get (fun i => i.2) (tab_index h)
  exact RatE.sum h p (fun i t => x i t*y i t) (j.mul k)

theorem QMatE.mul {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ}
    {T : ∀ i, Matrix (Fin (m i)) (Fin (l i)) ℚ}
    (a : QMatE e M) (b : QMatE e T)
    (h : NatE e n) (u : NatE e m) (w : NatE e l)
    (p : Poly e.s n) (q : Poly e.s m) (r : Poly e.s l) :
    QMatE e (fun i => M i * T i) := by
  apply MatE.generate h w p r
  intro κ f ρ v j k s z
  exact QVecE.dot ((a.lift v).rowAt j s) ((b.lift v).colAt (u.lift v) (v.poly q) k z)
    (u.lift v) (v.poly q)

theorem QMatE.mulVec {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ}
    {x : ∀ i, Fin (m i) → ℚ}
    (a : QMatE e M) (b : QVecE e x) (h : NatE e n) (u : NatE e m)
    (p : Poly e.s n) (q : Poly e.s m) : QVecE e (fun i => M i *ᵥ x i) := by
  apply VecE.generate h p
  intro κ f ρ v j s
  exact QVecE.dot ((a.lift v).rowAt j s) (b.lift v) (u.lift v) (v.poly q)

theorem QMatE.one (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℚ)) := by
  apply MatE.generate h h p p
  intro κ f ρ v j k s z
  apply RatE.congr (RatE.ite _ (NatE.eq s z) (RatE.lit f 1) (RatE.lit f 0))
  intro i
  simp [Matrix.one_apply,Fin.ext_iff]

theorem QMatE.sub {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ}
    (a : QMatE e M) (b : QMatE e T)
    (h : NatE e n) (u : NatE e m) (p : Poly e.s n) (q : Poly e.s m) :
    QMatE e (fun i => M i - T i) := by
  apply MatE.generate h u p q
  intro κ f ρ v j k s z
  exact RatE.sub ((a.lift v).get j k s z) ((b.lift v).get j k s z)

theorem ZVecE.dot {x y : ∀ i, Fin (n i) → ℤ} (a : ZVecE e x) (b : ZVecE e y)
    (h : NatE e n) (p : Poly e.s n) : IntE e (fun i => x i ⬝ᵥ y i) := by
  have v := tab_over h
  have j : IntE (tab h) (fun i => x i.1 i.2) := (a.lift v).get (fun i => i.2) (tab_index h)
  have k : IntE (tab h) (fun i => y i.1 i.2) := (b.lift v).get (fun i => i.2) (tab_index h)
  exact IntE.sum h p.time (fun i t => x i t*y i t) (j.mul k)

theorem ZMatE.mul {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    {T : ∀ i, Matrix (Fin (m i)) (Fin (l i)) ℤ}
    (a : ZMatE e M) (b : ZMatE e T)
    (h : NatE e n) (u : NatE e m) (w : NatE e l)
    (p : Poly e.s n) (q : Poly e.s m) (r : Poly e.s l) :
    ZMatE e (fun i => M i * T i) := by
  apply MatE.generate h w p r
  intro κ f ρ v j k s z
  exact ZVecE.dot ((a.lift v).rowAt j s) ((b.lift v).colAt (u.lift v) (v.poly q) k z)
    (u.lift v) (v.poly q)

theorem ZMatE.mulVec {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    {x : ∀ i, Fin (m i) → ℤ}
    (a : ZMatE e M) (b : ZVecE e x) (h : NatE e n) (u : NatE e m)
    (p : Poly e.s n) (q : Poly e.s m) : ZVecE e (fun i => M i *ᵥ x i) := by
  apply VecE.generate h p
  intro κ f ρ v j s
  exact ZVecE.dot ((a.lift v).rowAt j s) (b.lift v) (u.lift v) (v.poly q)

theorem ZMatE.one (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)) := by
  apply MatE.generate h h p p
  intro κ f ρ v j k s z
  apply IntE.congr (IntE.ite _ (NatE.eq s z) (IntE.lit f 1) (IntE.lit f 0))
  intro i
  simp [Matrix.one_apply,Fin.ext_iff]

theorem ZMatE.sub {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    (a : ZMatE e M) (b : ZMatE e T)
    (h : NatE e n) (u : NatE e m) (p : Poly e.s n) (q : Poly e.s m) :
    ZMatE e (fun i => M i - T i) := by
  apply MatE.generate h u p q
  intro κ f ρ v j k s z
  exact IntE.sub ((a.lift v).get j k s z) ((b.lift v).get j k s z)

theorem ZMatE.toQ {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    (a : ZMatE e M) (h : NatE e n) (u : NatE e m) (p : Poly e.s n) (q : Poly e.s m) :
    QMatE e (fun i => (M i).map (Int.cast : ℤ → ℚ)) := by
  apply MatE.generate h u p q
  intro κ f ρ v j k s z
  exact RatE.intCast ((a.lift v).get j k s z)

theorem ZVecE.toQ {x : ∀ i, Fin (n i) → ℤ}
    (a : ZVecE e x) (h : NatE e n) (p : Poly e.s n) :
    QVecE e (fun i j => (x i j : ℚ)) := by
  apply VecE.generate h p
  intro κ f ρ v j s
  exact RatE.intCast ((a.lift v).get j s)

end ECDLP.RAM
