import Review.formal.GaussTheta
import Review.formal.PoissonPivot

/-!
# An exact single-coordinate Fourier transformation of the lattice sum

All other coordinates participate in the generally complex cross term.
The frequency convention is centered. Moving the center through a
Fourier transform therefore contributes a real constant -aᵢ bᵢ.
-/
noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix ComplexConjugate Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι}

def flip (s : Packet ι) (i : ι) : Packet ι where
  H := pivot s.H i
  a := Function.update s.a i (s.b i)
  b := Function.update s.b i (-s.a i)
  c := s.c - s.a i * s.b i

def rootFactor (s : Packet ι) (i : ι) := 1 / (s.H i i)^(1/2 : ℂ)

theorem Valid.flip (hs : s.Valid) (i : ι) : (s.flip i).Valid :=
  ⟨pivot_symm hs.1 i, hs.2.pivot hs.1 i⟩

theorem rootFactor_ne (hs : s.Valid) (i : ι) : s.rootFactor i ≠ 0 := by
  unfold rootFactor
  exact div_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (hs.2.ne i)))

def off (s : Packet ι) (x : ι → ℤ) (i : ι) :=
  Function.update (s.point x) i 0

def cross (s : Packet ι) (x : ι → ℤ) (i : ι) :=
  (s.H *ᵥ cV (s.off x i)) i

def rest (s : Packet ι) (x : ι → ℤ) (i : ι) :=
  quad s.H (cV (s.off x i)) - 2*I*((s.b ⬝ᵥ s.off x i+s.c : ℝ) : ℂ)

omit [Fintype ι] in
theorem upd (s : Packet ι) (x : ι → ℤ) (i : ι) (n : ℤ) :
    s.point (Function.update x i n) = s.off x i + Pi.single i ((n:ℝ) - s.a i) := by
  funext j
  by_cases h : j = i
  · simp [off,point,lattice,h]
  · simp [off,point,lattice,h]

omit [Fintype ι] in
theorem cupd (s : Packet ι) (x : ι → ℤ) (i : ι) (n : ℤ) :
    cV (s.point (Function.update x i n)) =
    Function.update (cV (s.off x i)) i ((n:ℂ) - s.a i) := by
  funext j
  by_cases h : j = i
  · simp [cV,point,lattice,h]
  · simp [off,cV,point,lattice,h]

omit [Fintype ι] in
theorem clear_off (s : Packet ι) (x : ι → ℤ) (i : ι) :
    clear i (cV (s.off x i)) = cV (s.off x i) := by
  funext j
  by_cases h : j = i
  · simp [off,cV,clear,h]
  · simp [clear,h]

omit [Fintype ι] in
theorem flip_off (s : Packet ι) (x : ι → ℤ) (i : ι) :
    (s.flip i).off x i = s.off x i := by
  funext j
  by_cases h : j = i
  · simp [off,h]
  · simp [off,point,flip,h]

theorem flip_dot (s : Packet ι) (x : ι → ℤ) (i : ι) :
    (s.flip i).b ⬝ᵥ s.off x i = s.b ⬝ᵥ s.off x i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [off,h]
  · simp [flip,h]

theorem line (hs : s.Valid) (x : ι → ℤ) (i : ι) (n : ℤ) :
    s.term (Function.update x i n) =
      ECDLP.Poisson.term (s.H i i) (s.cross x i) (s.a i) (s.b i) (s.rest x i) n := by
  rw [term, cupd, upd, quad_update hs.1, clear_off, dotProduct_add, dotProduct_single]
  unfold ECDLP.Poisson.term cross rest
  congr 1
  push_cast
  ring

theorem dual_line (hs : s.Valid) (x : ι → ℤ) (i : ι) (n : ℤ) :
    (s.flip i).term (Function.update x i n) =
      ECDLP.Poisson.term (1/s.H i i) (-I*s.cross x i / s.H i i) (s.b i) (-s.a i)
        (s.rest x i - (s.cross x i)^2/s.H i i + 2*I*s.a i*s.b i) n := by
  have hn := hs.2.ne i
  rw [term, cupd, upd, flip_off, dotProduct_add, dotProduct_single, flip_dot]
  simp only [flip, pivot_quad, clear, Function.update_self, Function.update_idem,
    ECDLP.Poisson.term, cross, rest]
  rw [show Function.update (cV (s.off x i)) i 0 = cV (s.off x i) from clear_off _ _ _]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem split (hs : s.Valid) (i : ι) :
    s.theta = ∑' y : {j // j ≠ i} → ℤ, ∑' n : ℤ,
      s.term (Function.update ((Equiv.funSplitAt i ℤ).symm (0,y)) i n) := by
  let e := (Equiv.prodComm _ _).trans (Equiv.funSplitAt i ℤ).symm
  have sm : Summable (s.term ∘ e) := e.summable_iff.mpr (summable hs)
  rw [theta, ← e.tsum_eq]
  refine sm.tsum_prod.trans ?_
  apply tsum_congr
  intro y
  apply tsum_congr
  intro n
  change s.term ((Equiv.funSplitAt i ℤ).symm (n,y)) = _
  congr 1
  funext j
  by_cases h : j = i
  · simp [h, Equiv.funSplitAt_symm_apply]
  · simp [h, Equiv.funSplitAt_symm_apply]

theorem theta_flip (hs : s.Valid) (i : ι) :
    s.theta = s.rootFactor i * (s.flip i).theta := by
  rw [split hs i, split (hs.flip i) i, ← tsum_mul_left]
  apply tsum_congr
  intro y
  let x := (Equiv.funSplitAt i ℤ).symm (0,y)
  simp_rw [line hs, dual_line hs]
  exact ECDLP.Poisson.pivot (hs.2.diag i) (s.cross x i) (s.a i) (s.b i) (s.rest x i)

end ECDLP.Gauss.Packet

