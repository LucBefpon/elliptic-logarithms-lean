import Review.formal.TateRAMSeeds
import Review.formal.RAMSweep

/-!
# One materialized row of suffix cells

There are m+1 cells over m data axes. The final cell is the unaugmented
suffix. All four values in every cell are canonical residues.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Tate.Schedule.Lazy ECDLP.Tate.Suffix
variable {X Y : ∀ i, (p i).K × (p i).K}
    {u v t : ∀ i, Four (p i).K} {E : ∀ i, Clear.Key (I i) → (p i).K}
open ECDLP.Tate.Lattice ECDLP.Parameters
variable [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {pick : ∀ i, Picker (I i)} {d : ∀ i, I i → ℤ} {k : ι → ℕ}

omit [∀ i, DecidableEq (I i)] in
theorem Signal.isZero (h : Signal e a d) (m : AxisE e a) :
    BoolE e (fun i => decide (d i=0)) := by
  let test := fun i j => decide (d i ((a i).enum j) = 0)
  let z := h.read (tab_over m.len) _ (IndexE.enum _ (fun j => j.2) (tab_index m.len))
  have t : BoolE (tab m.len) (fun j => test j.1 j.2) := z.eq (IntE.lit _ 0)
  apply BoolE.congr (BoolE.all m.len m.dim.poly.time test t)
  intro i
  simp only [test,decide_eq_decide,decide_eq_true_eq,funext_iff,Pi.zero_apply]
  exact ⟨fun t x => by simpa using t ((a i).enum.symm x),fun t x => t _⟩

omit [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)] in
theorem Signal.tail (h : Signal e a d) (v : NatE e k) :
    Signal e a (fun i => Suffix.tail (a i) (d i) (k i)) := by
  constructor
  intro κ f r w x hx
  exact (IntE.ite _ ((v.over w).le hx.ord) (h.read w x hx) (IntE.lit f 0)).congr
    (fun _ => (Suffix.tail_at ..).symm)

def rowData {I : Type} [DecidableEq I] [Fintype I] {p : Prime}
    (E : Clear.Key I → p.K) (pick : Picker I) (a : Axes I) (d : I → ℤ) (k : ℕ) : Data :=
  table fun i : Fin (a.size+1) => encodeFour (Suffix.row E pick a d k i.val)

structure RowE (e : Env ι) {p : ι → Prime} {I : ι → Type} [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (I i)] (a : ∀ i, Axes (I i)) (E : ∀ i, Clear.Key (I i) → (p i).K)
    (pick : ∀ i, Picker (I i)) (d : ∀ i, I i → ℤ) (k : ι → ℕ) : Prop where
  data : Build e (fun i => rowData (E i) (pick i) (a i) (d i) (k i))

namespace RowE

theorem lift (h : RowE e a E pick d k) (w : Over e f r) :
    RowE f (fun i => a (r i)) (fun i => E (r i)) (fun i => pick (r i))
      (fun i => d (r i)) (fun i => k (r i)) := ⟨h.data.lift w⟩

theorem get (h : RowE e a E pick d k) (m : PrimeE e p) (t : NatE e n)
    (lt : ∀ i, n i≤(a i).size) :
    FourE e (fun i => Suffix.row (E i) (pick i) (a i) (d i) (k i) (n i)) :=
  FourE.decode m (Build.lookup (F:=fun i j => encodeFour
    (Suffix.row (E i) (pick i) (a i) (d i) (k i) j.val)) h.data
      (fun i => (⟨n i,Nat.lt_succ_of_le (lt i)⟩ : Fin ((a i).size+1))) t)

theorem generate (m : AxisE e a)
    (step : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : κ → ℕ, NatE f j → (∀ i, j i≤(a (r i)).size) →
      FourE f (fun i => Suffix.row (E (r i)) (pick (r i)) (a (r i)) (d (r i)) (k (r i)) (j i))) :
    RowE e a E pick d k := by
  let len := m.len.add (NatE.lit _ 1)
  refine ⟨Build.tabulate len (m.dim.poly.add (Bound.lit _ 1)) _ ?_⟩
  exact (step (tab_over len) _ (tab_index len)
    (fun j => Nat.le_of_lt_succ (col_lt j))).encode

theorem room (m : Seeds e a E) (pick : ∀ i, Picker (I i)) (d : ∀ i, I i → ℤ)
    (k : ι → ℕ) : Poly e.s (fun i => (rowData (E i) (pick i) (a i) (d i) (k i)).size) := by
  have b (p : Prime) (v : Four p.K) : (encodeFour v).size ≤ 4*bits p.q+7 := by
    have u (x : p.K) := bits_monotone (x.val_lt.le)
    have := u v.1.1
    have := u v.1.2
    have := u v.2.1
    have := u v.2.2
    simp only [encodeFour,Data.size_pair,Data.size_n]
    omega
  refine (((m.axis.dim.poly.add (Bound.lit _ 1)).mul
    ((((Bound.lit _ 4).mul m.q.width).add (Bound.lit _ 7)).add (Bound.lit _ 1))).add
      (Bound.lit _ 2)).down ?_
  intro i
  exact table_size (fun _ => b _ _)
end RowE

end ECDLP.Tate.Uniform
