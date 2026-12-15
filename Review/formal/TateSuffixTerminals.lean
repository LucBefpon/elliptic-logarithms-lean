import Review.formal.TateSuffixSplit

/-!
# Exact support-one and support-two leaves in the public order
-/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Schedule.Lazy ECDLP.Clear
variable {I K : Type} [DecidableEq I] [Fintype I] [CommRing K]
    (E : Key I → K) (pick : Picker I) {v : I → ℤ}
open ECDLP.Tate.Uniform ECDLP.Tate.Schedule.Exec

variable {a : Axes I} {i j : I} {s t : ℤ}

omit [Fintype I] [DecidableEq I] in
theorem rank_injective (a : Axes I) : Function.Injective (rank a) :=
  fun _ _ h => a.enum.symm.injective (Fin.ext h)

omit [Fintype I] in
theorem sign_flip (p : s≠0) (h : s.natAbs≤1) (i : I) : -signBasis i s = signBasis i (-s) := by
  ext j
  simp only [Pi.neg_apply,sign_at p h,sign_at (neg_ne_zero.mpr p) (by simpa using h)]
  split <;> simp

theorem singleton (i : I) (p : s≠0) (h : s.natAbs≤1) :
    value E pick (signBasis i s) = single E i s := by
  have supp : support (signBasis i s) = {i} := by
    ext k
    simp [mem_support,sign_at p h,p]
  have hit : (support (signBasis i s)).Nonempty := by simp [supp]
  have hi : (pick _ hit).val=i := by
    have q := (pick _ hit).property
    simpa only [supp,Finset.mem_singleton] using q
  rw [value_one E pick hit (by simp [hi,supp]),hi,sign_at p h,ite_eq_left rfl]

variable {pick}

theorem Ordered.two (ord : Ordered a pick) (ij : rank a i < rank a j)
    (p : s≠0) (h : s.natAbs≤1) (q : t≠0) (g : t.natAbs≤1) :
    value E pick (signBasis i s + signBasis j t) =
      pair E i j (fun e => ij.ne (congrArg _ e)) s t := by
  have ne : i ≠ j := fun e => ij.ne (congrArg _ e)
  let v := signBasis i s + signBasis j t
  have vi : v i=s := by simp [v,sign_at p h,sign_at q g,ne]
  have vj : v j=t := by simp [v,sign_at p h,sign_at q g,ne.symm]
  have other (k : I) (l : k≠i) (m : k≠j) : v k=0 := by simp [v,sign_at p h,sign_at q g,l,m]
  have hv : Lattice.Signed v := by
    intro k
    by_cases d : k=i
    · simpa only [d,vi] using h
    by_cases e : k=j
    · simpa only [e,vj] using g
    simp [other k d e]
  have hi : i ∈ support v := mem_support.mpr (by rwa [vi])
  have hj : j ∈ (support v).erase i := Finset.mem_erase.mpr ⟨ne.symm,mem_support.mpr (by rwa [vj])⟩
  have min (k : I) (hk : k ∈ support v) : k=i ∨ k=j := by
    by_contra! z
    exact (mem_support.mp hk) (other k z.1 z.2)
  have l (k : I) (hk : k ∈ support v) : rank a i ≤ rank a k := by
    rcases min k hk with rfl|rfl
    · exact le_rfl
    exact ij.le
  have m (k : I) (hk : k ∈ (support v).erase i) : rank a j ≤ rank a k := by
    obtain ⟨d,c⟩ := Finset.mem_erase.mp hk
    rw [(min k c).resolve_left d]
  have r := ord.split E hv hi hj l m
  dsimp only at r
  rw [vi,vj, ite_eq_left (show v - signBasis i s - signBasis j t = 0 by unfold v; abel)] at r
  exact r
end ECDLP.Tate.Suffix
