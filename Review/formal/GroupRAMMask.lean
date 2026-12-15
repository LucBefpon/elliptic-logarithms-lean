import Review.formal.GroupRAMSearch

/-! Streaming ordinal realization of the signed subset traversals. -/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Signed Parameters Finset

namespace Search

def mask (m k : ℕ) := (range m).filter (fun j => k.testBit (m-1-j))

theorem mask_mem {m k j : ℕ} : j ∈ mask m k ↔ j<m ∧ k.testBit (m-1-j)=true := by
  simp only [mask,mem_filter,mem_range]

theorem mask_step (m k b : ℕ) (low : b<2) :
    mask (m+1) (2*k+b) = if b=1 then insert m (mask m k) else mask m k := by
  ext j
  by_cases h : j<m
  · have ne := h.ne
    have e : m+1-1-j=(m-1-j).succ := by omega
    have d : (2*k+b)/2=k := by omega
    split <;> simp only [mask_mem,e,Nat.testBit_succ,d,h,Nat.lt_succ_of_lt h,
      mem_insert,ne,false_or]
  · by_cases e : j=m
    · subst j
      have q : (2*k+b)%2=b := by omega
      split <;> simp_all only [mask_mem,Nat.lt_succ_self,Nat.lt_irrefl,mem_insert,
        Nat.add_sub_cancel,Nat.sub_self,Nat.testBit_zero,decide_eq_true_eq,true_or,
        false_and,true_and]
    · have ne : ¬j<m+1 := by omega
      split <;> simp [mask_mem,h,e,ne]

theorem mask_inj {x y m : ℕ} (hx : x<2^m) (hy : y<2^m) :
    mask m x=mask m y ↔ x=y := by
  refine ⟨fun p => Nat.eq_of_testBit_eq fun i => ?_,fun h => h ▸ rfl⟩
  by_cases lt : i<m
  · have e : m-1-i ∈ mask m x ↔ m-1-i ∈ mask m y := by rw [p]
    rw [mask_mem,mask_mem,show m-1-(m-1-i)=i by omega] at e
    rw [Bool.eq_iff_iff]
    simpa only [show m-1-i<m by omega,true_and] using e
  · have b := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt lt)
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (hx.trans_le b),Nat.div_eq_of_lt (hy.trans_le b)]

theorem mask_first {α : Type} (m : ℕ) (f : Finset ℕ → Option α) :
    scan false (fun i => f (mask m i)) (2^m) = firstSubset m f := by
  induction m generalizing f with
  | zero =>
    change f (mask 0 0) = f ∅
    simp [mask]
  | succ m ih =>
    rw [pow_succ',pair,firstSubset,← ih]
    simp only [mask_step m _ 1 (by decide),ite_true]
    have even (i : ℕ) : mask (m+1) (2*i)=mask m i :=
      mask_step m i 0 (by decide)
    simp only [even]

end Search

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
    {m : ι → ℕ} {x y : ι → Finset ℕ}

def MaskE (e : Env ι) (m : ι → ℕ) (x : ι → Finset ℕ) : Prop :=
  ∃ z : ι → ℕ, NatE e z ∧ (∀ i, z i<2^(m i)) ∧ ∀ i, x i=Search.mask (m i) (z i)

theorem MaskE.lift (a : MaskE e m x) (w : Over e d r) :
    MaskE d (fun j => m (r j)) (fun j => x (r j)) := by
  obtain ⟨z,c,p,t⟩ := a
  exact ⟨_,c.lift w,fun _ => p _,fun _ => t _⟩

theorem MaskE.eq (a : MaskE e m x) (b : MaskE e m y) :
    BoolE e (fun i => decide (x i=y i)) := by
  obtain ⟨z,c,p,t⟩ := a
  obtain ⟨u,d,q,v⟩ := b
  refine (c.eq d).congr ?_
  intro i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,t i,v i,Search.mask_inj (p i) (q i)]

theorem OptionE.firstSubset (h : NatE e m) (s : SmallDim e.s m)
    (f : ι → Finset ℕ → Option ℕ)
    (test : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ x : κ → Finset ℕ, MaskE d (fun j => m (r j)) x →
      OptionE d (fun j => f (r j) (x j))) :
    OptionE e (fun i => Signed.firstSubset (m i) (f i)) := by
  have count := (NatE.lit e 2).pow h s.poly
  refine (OptionE.scan false count (Poly.raise (Bound.lit _ 2) s)
    (fun i k => f i (Search.mask (m i) k)) ?_).change fun _ => Search.mask_first _ _
  intro κ d r w k hk lt
  exact test w _ ⟨k,hk,lt,fun _ => rfl⟩

theorem OptionE.firstPattern (h : NatE e m) (s : SmallDim e.s m)
    (f : ι → Pattern → Option ℕ)
    (test : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ x y : κ → Finset ℕ, MaskE d (fun j => m (r j)) x →
      MaskE d (fun j => m (r j)) y → OptionE d (fun j => f (r j) (x j,y j))) :
    OptionE e (fun i => Signed.firstPattern (m i) (f i)) := by
  apply OptionE.firstSubset h s (fun i a => Signed.firstSubset (m i)
    (fun b => if a=b then none else f i (a,b)))
  intro κ d r w a ha
  apply OptionE.firstSubset (h.lift w) (w.smallDim s)
    (fun j b => if a j=b then none else f (r j) (a j,b))
  intro μ g l v b hb
  exact OptionE.ite (fun j => a (l j)=b j) ((ha.lift v).eq hb) (OptionE.absent _)
    (test (w.trans v) _ _ (ha.lift v) hb)

end ECDLP.RAM

