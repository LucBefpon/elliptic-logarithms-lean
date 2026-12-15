import Review.formal.RAMRat
import Mathlib.Data.Matrix.Basic

/-!
# Uniform vectors and matrices over an arbitrary encoding

Dimensions are indexed parameters. For generation the caller gives
code and polynomial bounds for the dimensions and a uniform handler
for one entry, stable under extending the program environment.
-/

namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}


def vectorData {n : ℕ} (c : α → Data) (x : Fin n → α) := table fun i => c (x i)
def matrixData {n m : ℕ} (c : α → Data) (M : Matrix (Fin n) (Fin m) α) :=
  table fun i => vectorData c (M i)

abbrev VecE (e : Env ι) (c : α → Data) {n : ι → ℕ} (x : ∀ i, Fin (n i) → α) :=
  Build e (fun i => vectorData c (x i))
abbrev MatE (e : Env ι) (c : α → Data) {n m : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α) := Build e (fun i => matrixData c (M i))

abbrev QVecE (e : Env ι) {n : ι → ℕ} (x : ∀ i, Fin (n i) → ℚ) := VecE e encQ x
abbrev ZVecE (e : Env ι) {n : ι → ℕ} (x : ∀ i, Fin (n i) → ℤ) := VecE e encI x
abbrev QMatE (e : Env ι) {n m : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ) := MatE e encQ M
abbrev ZMatE (e : Env ι) {n m : ι → ℕ}
    (M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ) := MatE e encI M

theorem VecE.lift (q : VecE e c x) (v : Over e f ρ) : VecE f c (fun j => x (ρ j)) :=
  Build.lift (r:=ρ) q v

theorem MatE.lift (q : MatE e c M) (v : Over e f ρ) : MatE f c (fun j => M (ρ j)) :=
  Build.lift (r:=ρ) q v

theorem VecE.congr (q : VecE e c x) (p : ∀ i, x i = y i) : VecE e c y :=
  Build.congr q (fun i => congrArg (vectorData c) (p i))

theorem MatE.congr (q : MatE e c M) (p : ∀ i, M i = T i) : MatE e c T :=
  Build.congr q (fun i => congrArg (matrixData c) (p i))

theorem VecE.get (q : VecE e c x) (j : ∀ i, Fin (n i)) (v : NatE e (fun i => (j i).val)) :
    Build e (fun i => c (x i (j i))) :=
  Build.lookup (F:=fun i j => c (x i j)) q j v

theorem MatE.rowAt (q : MatE e c M) (j : ∀ i, Fin (n i)) (v : NatE e (fun i => (j i).val)) :
    VecE e c (fun i => M i (j i)) :=
  Build.lookup (F:=fun i j => vectorData c (M i j)) q j v

theorem MatE.get (q : MatE e c M) (j : ∀ i, Fin (n i)) (k : ∀ i, Fin (m i))
    (v : NatE e (fun i => (j i).val)) (w : NatE e (fun i => (k i).val)) :
    Build e (fun i => c (M i (j i) (k i))) :=
  (q.rowAt j v).get k w

theorem VecE.generate (h : NatE e n) (p : Poly e.s n) (x : ∀ i, Fin (n i) → α)
    (b : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ j : ∀ t, Fin (n (ρ t)), NatE f (fun t => (j t).val) →
        Build f (fun t => c (x (ρ t) (j t)))) : VecE e c x :=
  Build.tabulate h p (fun i j => c (x i j)) (b (tab_over h) (fun t => t.2) (tab_index h))

theorem MatE.generate (h : NatE e n) (u : NatE e m) (p : Poly e.s n) (v : Poly e.s m)
    (M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α)
    (b : ∀ {κ : Type} {f : Env κ} {ρ : κ → ι}, Over e f ρ →
      ∀ (j : ∀ t, Fin (n (ρ t))) (k : ∀ t, Fin (m (ρ t))),
      NatE f (fun t => (j t).val) → NatE f (fun t => (k t).val) →
        Build f (fun t => c (M (ρ t) (j t) (k t)))) : MatE e c M := by
  apply Build.tabulate h p (fun i j => vectorData c (M i j))
  have a := tab_over h
  apply VecE.generate (u.lift a) (a.poly v) (fun j => M j.1 j.2)
  intro κ f r w k z
  exact b (a.trans w) (fun t => (r t).2) k ((tab_index h).lift w) z

theorem MatE.transpose (q : MatE e c M)
    (h : NatE e n) (u : NatE e m) (p : Poly e.s n) (v : Poly e.s m) :
    MatE e c (fun i => (M i)ᵀ) := by
  apply MatE.generate u h v p
  intro κ f ρ w j k y z
  exact (q.lift w).get k j z y

theorem MatE.colAt (q : MatE e c M) (h : NatE e n) (p : Poly e.s n)
    (k : ∀ i, Fin (m i)) (w : NatE e (fun i => (k i).val)) :
    VecE e c (fun i => (M i).col (k i)) := by
  apply VecE.generate h p
  intro κ f ρ v j z
  exact (q.lift v).get j (fun t => k (ρ t)) z (w.lift v)

theorem vector_size {n b : ℕ} {x : Fin n → α} (h : ∀ i, (c (x i)).size ≤ b) :
    (vectorData c x).size ≤ n*(b+1)+2 := table_size h

theorem matrix_size {n m b : ℕ} {M : Matrix (Fin n) (Fin m) α}
    (h : ∀ i j, (c (M i j)).size ≤ b) :
    (matrixData c M).size ≤ n*(m*(b+1)+2+1)+2 :=
  table_size (fun i => vector_size (h i))

end ECDLP.RAM
