import Review.formal.GaussRAMProduct
import Review.formal.GaussGrowthFrame

/-!
# Polynomial envelopes for encodings and clearing denominators

The scale is independent of internal branches. The denominator product
is used solely in the bound and need not be formed by the program.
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


def signedSize (a : ℕ) := 2*(a+2)+1
def rationalSize (a u : ℕ) := signedSize (u+a)+(u+a+2)+1
def vectorSize (n s : ℕ) := n*(s+1)+2
def matrixSize (n m s : ℕ) := vectorSize n (vectorSize m s)

theorem encI_fits {z : ℤ} {a : ℕ} (h : z.natAbs ≤ 2^a) :
    (encI z).size ≤ signedSize a := by
  have p := bits_upper (show z.toNat ≤ 2^a by omega)
  have q := bits_upper (show (-z).toNat ≤ 2^a by omega)
  simp only [encI,Data.size_pair,Data.size_n,signedSize]
  omega

theorem encI_abs {z : ℤ} {a : ℕ} (h : |z| ≤ ((2^a:ℕ):ℤ)) :
    (encI z).size ≤ signedSize a := by
  apply encI_fits
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  exact h

theorem encQ_digit {x : ℚ} {a u : ℕ} (h : Digit x a u) :
    (encQ x).size ≤ rationalSize a u :=
  Nat.add_le_add_right (Nat.add_le_add (encI_fits h.sizes.2)
    (Nat.add_le_add_right (bits_upper h.sizes.1) 1)) 1

theorem range_size {n N a u : ℕ} {G : QMat n} (h : Range G N a u) :
    (matrixData encQ G).size ≤ matrixSize N N (rationalSize a u) := by
  apply le_trans (matrix_size (fun i j => encQ_digit (h.digit i j)))
  exact Nat.add_le_add_right (Nat.mul_le_mul h.rank
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.rank) 2) 1)) 2

theorem zLimit_size {n N a : ℕ} {M : ZMat n} (r : n ≤ N) (h : ZLimit M (2^a)) :
    (matrixData encI M).size ≤ matrixSize N N (signedSize a) := by
  apply le_trans (matrix_size (fun i j => encI_abs (h i j)))
  exact Nat.add_le_add_right (Nat.mul_le_mul r
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ r) 2) 1)) 2

theorem common_of_digit {n a u : ℕ} {G : QMat n} (h : ∀ i j, Digit (G i j) a u) :
    Range G n a (u * (n*n)) := by
  let Y (ij : Fin n × Fin n) := (G ij.1 ij.2).den
  refine ⟨le_rfl,fun i j => by exact_mod_cast (h i j).val,
    ∏ ij, Y ij,Finset.prod_pos (fun _ _ => Rat.den_pos _),?_,?_⟩
  · calc
      _ ≤ ∏ _ : Fin n × Fin n, 2^u := Finset.prod_le_prod (fun ij _ => (h ij.1 ij.2).den)
      _ = _ := by simp [pow_mul]
  · intro i j
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem Y (Finset.mem_univ (i,j))
    refine ⟨(G i j).num*d,?_⟩
    rw [hd]
    simp only [Y,Nat.cast_mul,mul_right_comm _ _ (G i j),Rat.den_mul_eq_num,Int.cast_mul,
      Int.cast_natCast]

theorem QMatE.envelope {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ}
    (v : QMatE e M) (h : NatE e n) (j : NatE e m) :
    ∃ k : ι → ℕ, Poly e.s k ∧ ∀ i p q, Digit (M i p q) (k i) (k i) := by
  have t := tab_over h
  have l := tab_over (j.lift t)
  have b : RatE (tab (j.lift t)) (fun i => M i.1.1 i.1.2 i.2) :=
    (v.lift (t.trans l)).get (fun i => i.1.2) (fun i => i.2) ((tab_index h).lift l)
      (tab_index (j.lift t))
  obtain ⟨k,p,u⟩ := RatE.envelope (t.trans l) b
  exact ⟨k,p,fun i j a => u ⟨⟨i,j⟩,a⟩⟩

theorem QMatE.range (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    ∃ a u : ι → ℕ, Poly e.s a ∧ Poly e.s u ∧ ∀ i, Range (G i) (n i) (a i) (u i) := by
  obtain ⟨k,f,g⟩ := v.envelope h h
  exact ⟨_,_,f,f.mul (p.mul p),fun i => common_of_digit (g i)⟩

theorem QMatE.window (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (r : ∀ i, Valid (G i)) :
    ∃ a u : ι → ℕ, Poly e.s a ∧ Poly e.s u ∧ ∀ i, Window (G i) (n i) (a i) (u i) := by
  obtain ⟨a,u,f,g,w⟩ := v.range h p
  exact ⟨a,u,f,g,fun i => ⟨le_rfl,r i,(w i).gram,(w i).common⟩⟩

theorem poly_signedSize (v : Poly s a) : Poly s (fun i => signedSize (a i)) := by
  unfold signedSize
  psize

theorem poly_rationalSize (v : Poly s a) (w : Poly s u) :
    Poly s (fun i => rationalSize (a i) (u i)) := by
  unfold rationalSize signedSize
  psize

theorem poly_vectorSize (v : Poly s n) (w : Poly s a) :
    Poly s (fun i => vectorSize (n i) (a i)) := by
  unfold vectorSize
  psize

theorem poly_matrixSize (v : Poly s n) (w : Poly s m) (z : Poly s a) :
    Poly s (fun i => matrixSize (n i) (m i) (a i)) :=
  poly_vectorSize v (poly_vectorSize w z)

theorem poly_minor (p : Poly s n) (v : Poly s a) (w : Poly s u) :
    Poly s (fun i => minorBits (n i) (a i) (u i)) := by
  unfold minorBits cofactorBits
  psize

theorem poly_det (p : Poly s n) (v : Poly s a) (w : Poly s u) :
    Poly s (fun i => determinantBits (n i) (a i) (u i)) := by
  have := poly_minor p v w
  unfold determinantBits
  psize

end ECDLP.RAM
