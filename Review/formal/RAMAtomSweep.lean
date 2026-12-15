import Review.formal.RAMSweep
import Review.formal.NumericalTile

/-!
# Enumerating two finite boundary windows, including their overlap

Each level has four times the window radius many raw digits. A digit
from the right window is ignored exactly when its position already
belongs to the left window. Every raw point is still in the band.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}
variable {α : Type} {m d : ι → ℕ} {c : α → Data}
open ECDLP.Numerics ECDLP.Numerics.Boundary ECDLP.Poisson

namespace Windows

def sampleAt (L : ℕ) (m : ℤ) (t : ℕ) : ℤ :=
  if t < 2*L then t-(L:ℤ) else t-3*(L:ℤ)+2*m

def goodAt (L : ℕ) (m : ℤ) (t : ℕ) : Bool :=
  decide (t < 2*L) || decide ((L:ℤ) ≤ sampleAt L m t)

theorem sample_mem (L : ℕ) (m : ℤ) {t : ℕ} (h : t<4*L) :
    sampleAt L m t ∈ band m L := by
  simp only [sampleAt,band,window,mem_union,mem_Ico]
  split <;> omega

theorem unique (L : ℕ) (m : ℤ) (u v : ℕ) (a : goodAt L m u = true)
    (b : goodAt L m v = true) (eq : sampleAt L m u=sampleAt L m v) : u=v := by
  simp only [goodAt,Bool.or_eq_true,decide_eq_true_eq,sampleAt] at a b eq
  by_cases s : u<2*L <;> by_cases t : v<2*L <;> simp [s,t] at a b eq <;> omega

theorem onto (L : ℕ) {m s : ℤ} (pos : 0≤m) (h : s ∈ band m L) :
    ∃ t, t<4*L ∧ goodAt L m t=true ∧ sampleAt L m t=s := by
  simp only [band,window,mem_union,mem_Ico] at h
  by_cases q : s < (L:ℤ)
  · let t := (s+(L:ℤ)).toNat
    have a : t<2*L := by unfold t; omega
    refine ⟨t,by omega,by simp [goodAt,a],?_⟩
    rw [sampleAt,ite_eq_left a]
    unfold t
    omega
  let t := (s-2*m+3*(L:ℤ)).toNat
  have a : ¬ t<2*L := by unfold t; omega
  have y : sampleAt L m t=s := by
    rw [sampleAt,ite_eq_right a]
    unfold t
    omega
  exact ⟨t,by unfold t;omega,by simp [goodAt,y,not_lt.mp q],y⟩

def length (n : ℕ) := 2*(Poisson.width n)^2

def count (n : ℕ) := 1+levels n*(4*length n)

theorem length_eq (n : ℕ) : windowSize n=(length n:ℤ) := by
  simp only [windowSize,length]
  push_cast
  rfl

theorem length_pos (n : ℕ) : 0<length n := by
  unfold length Poisson.width
  positivity

def level (n k : ℕ) := (k-1)/(4*length n)
def slot (n k : ℕ) := (k-1)%(4*length n)

theorem level_lt (n : ℕ) (k : Fin (count n)) (p : k.val≠0) :
    level n k.val < levels n := by
  have h := k.isLt
  unfold count at h
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<4) (length_pos n))).mpr
  omega

theorem slot_lt (n k : ℕ) : slot n k < 4*length n :=
  Nat.mod_lt _ (Nat.mul_pos (by decide) (length_pos n))

def atom (n k : ℕ) : Atom :=
  if k=0 then none else
    some ⟨level n k, sampleAt (length n) (2^level n k) (slot n k)⟩

def keep (n k : ℕ) :=
  if k=0 then true else goodAt (length n) (2^level n k) (slot n k)

theorem inside (n : ℕ) (k : Fin (count n)) : atom n k.val ∈ atoms n := by
  unfold atom
  split
  · exact mem_insert_self _ _
  next h =>
    have a := level_lt n k h
    have b := sample_mem (length n) (2^level n k.val) (slot_lt n k.val)
    simp [atoms,length_eq,a,b]

theorem inject (n u v : ℕ) (a : keep n u=true) (b : keep n v=true)
    (h : atom n u=atom n v) : u=v := by
  by_cases s : u=0
  · by_cases t : v=0
    · omega
    · simp [atom,s,t] at h
  by_cases t : v=0
  · simp [atom,s,t] at h
  simp only [atom,keep,ite_eq_right s,ite_eq_right t,Option.some.injEq] at a b h
  have l : level n u=level n v := congrArg Sigma.fst h
  have e : sampleAt (length n) (2^level n u) (slot n u) =
      sampleAt (length n) (2^level n v) (slot n v) :=
    congrArg (fun z : Σ _ : ℕ, ℤ => z.2) h
  rw [l] at e a
  have z := unique _ _ _ _ a b e
  have left : slot n u+4*length n*level n u=u-1 := Nat.mod_add_div _ _
  have right : slot n v+4*length n*level n v=v-1 := Nat.mod_add_div _ _
  rw [z,l] at left
  omega

theorem cover (n : ℕ) (x : Atom) (h : x ∈ atoms n) :
    ∃ k : Fin (count n), keep n k.val=true ∧ atom n k.val=x := by
  rcases x with _|⟨j,s⟩
  · exact ⟨⟨0,Nat.add_pos_left Nat.one_pos _⟩,rfl,rfl⟩
  have r : j < levels n ∧ s ∈ band (2^j) (length n) := by
    simpa [atoms,length_eq] using h
  obtain ⟨t,u,a,b⟩ := onto _ (by positivity : (0:ℤ)≤2^j) r.2
  let k := t+4*length n*j+1
  have p : k < count n := by
    have z := Nat.mul_le_mul_left (4*length n) r.1
    rw [Nat.mul_succ,Nat.mul_comm _ (levels n)] at z
    unfold k count
    omega
  have ne : k ≠ 0 := Nat.succ_ne_zero _
  have q : level n k=j ∧ slot n k=t :=
    (Nat.div_mod_unique (Nat.mul_pos (by decide : 0<4) (length_pos n))).mpr
      ⟨by unfold k; omega,u⟩
  refine ⟨⟨k,p⟩,?_⟩
  simp only [keep,atom,ne,ite_false,q.1,q.2,a,b,and_self]

def enumeration (n : ℕ) : Sweep (atoms n) (count n) where
  read i := atom n i.val
  keep i := keep n i.val
  inside := inside n
  unique _ _ a b h := Fin.ext (inject n _ _ a b h)
  onto := cover n

end Windows

end ECDLP.RAM

