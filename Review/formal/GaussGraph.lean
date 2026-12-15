import Review.formal.GaussSelected
import Review.formal.IntegralPlane

/-!
# Fractional linear formula for every scalar Fourier prefix

Write Z = iH. Apply the integer word to the two starting frames
(I,0) and (0,I) to get the four blocks A,B,C,D. The lower graph
coordinate X = CZ+D is nonsingular throughout. The transformed
upper graph coordinate is Y = AZ+B, with Z'X = Y. This identity
will bound denominators without iterating numerical division.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Packet ι} {H : Matrix ι ι ℂ} {L R : Frame ι}
variable {D A B S N : ℕ}


def leftFrame (ι : Type) [DecidableEq ι] : Frame ι := ⟨1,0⟩
def rightFrame (ι : Type) [DecidableEq ι] : Frame ι := ⟨0,1⟩

def block (H : Matrix ι ι ℂ) (A B : Matrix ι ι ℤ) : Matrix ι ι ℂ :=
  asC A * (I • H) + asC B

structure Tracks (H : Matrix ι ι ℂ) (t : Packet ι) (L R : Frame ι) : Prop where
  valid : t.Valid
  graph : I • (t.H * block H L.q R.q) = block H L.p R.p
  nz : (block H L.q R.q).det ≠ 0

theorem tracks_start (h : s.Valid) : Tracks s.H s (leftFrame ι) (rightFrame ι) := by
  refine ⟨h,?_,?_⟩ <;> simp [leftFrame,rightFrame,block]

theorem block_replace (H : Matrix ι ι ℂ) (A B U V : Matrix ι ι ℤ) (i : ι) :
    block H (A.updateRow i (U i)) (B.updateRow i (V i)) =
    (block H A B).updateRow i ((block H U V) i) := by
  ext k j : 1
  by_cases h : k=i
  · subst k
    simp [block,asC,Matrix.mul_apply]
  · simp [block,asC,Matrix.mul_apply,Matrix.updateRow_ne h]

theorem block_neg (H : Matrix ι ι ℂ) (A B : Matrix ι ι ℤ) :
    block H (-A) (-B) = -block H A B := by
  rw [block,block,map_neg,map_neg,neg_mul,neg_add]

theorem block_shear (H : Matrix ι ι ℂ) (A B U V K : Matrix ι ι ℤ) :
    block H (A-K*U) (B-K*V) = block H A B - asC K * block H U V := by
  simp only [block,map_sub,map_mul,sub_mul,mul_add,Matrix.mul_assoc]
  abel

theorem rotate_matrix {X Y : Matrix ι ι ℂ} (i : ι) (hv : t.Valid)
    (he : I • (t.H * X) = Y) :
    I • (pivot t.H i * X.updateRow i (Y i)) = Y.updateRow i (-X i) := by
  have axis (k j : ι) : I*(t.H *ᵥ X.col j) k = Y k j :=
    congrArg (fun M : Matrix ι ι ℂ => M k j) he
  have col (j : ι) : (X.updateRow i (Y i)).col j = forward t.H i (X.col j) := by
    funext k
    by_cases e : k=i
    · subst k; simp [forward,axis]
    · simp [forward,e]
  ext k j : 1
  change I * (pivot t.H i *ᵥ (X.updateRow i (Y i)).col j) k = _
  rw [col,forward_mul hv.1 (hv.2.ne i)]
  by_cases e : k=i
  · subst k
    rw [Function.update_self,← mul_assoc,I_mul_I,neg_one_mul,updateRow_self]
    rfl
  rw [Function.update_of_ne e,updateRow_ne e,axis]

theorem rotate_factor {X Y : Matrix ι ι ℂ} (i : ι)
    (he : I • (t.H * X) = Y) :
    (X.updateRow i (Y i)).det = I*t.H i i * X.det := by
  have row : Y i = (I • t.H i) ᵥ* X := by
    rw [← he,smul_vecMul]
    rfl
  rw [row,vecMul_eq_sum,Matrix.det_updateRow_sum]
  rfl

theorem Tracks.rotate (h : Tracks H t L R) (i : ι) :
    Tracks H (t.flip i) (L.rotate i) (R.rotate i) := by
  have x : block H (L.rotate i).q (R.rotate i).q =
      (block H L.q R.q).updateRow i (block H L.p R.p i) :=
    block_replace H _ _ _ _ i
  have y : block H (L.rotate i).p (R.rotate i).p =
      (block H L.p R.p).updateRow i (-(block H L.q R.q) i) := by
    have eq := block_replace H L.p R.p (-L.q) (-R.q) i
    rw [block_neg] at eq
    exact eq
  refine ⟨h.valid.flip i,?_,?_⟩
  · rw [x,y]
    exact rotate_matrix i h.valid h.graph
  · rw [x,rotate_factor i h.graph]
    exact mul_ne_zero (mul_ne_zero I_ne_zero (h.valid.2.ne _)) h.nz

theorem Tracks.shear (h : Tracks H t L R) (K : Matrix ι ι ℤ) (hk : Kᵀ=K) :
    Tracks H (t.twist K) (L.move (.shear K hk)) (R.move (.shear K hk)) := by
  refine ⟨h.valid.twist hk,?_,h.nz⟩
  change I • (Metric.shear t.H K * block H L.q R.q) =
    block H (L.p-K*L.q) (R.p-K*R.q)
  rw [block_shear,Metric.shear,add_mul,Matrix.smul_mul,smul_add,smul_smul,I_mul_I,
    neg_smul,one_smul,h.graph,sub_eq_add_neg]

theorem Tracks.move (h : Tracks H t L R) {m : Move ι} (hm : m ≠ .all) :
    Tracks H (t.perform m).2 (L.move m) (R.move m) := by
  cases m with
  | one i => exact h.rotate i
  | all => contradiction
  | shear K hk => exact h.shear K hk

theorem Tracks.walk (h : Tracks H t L R) {l : List (Move ι)} (hl : ∀ m ∈ l, m ≠ .all) :
    Tracks H (t.transform l).2 (L.walk l) (R.walk l) := by
  induction l generalizing t L R with
  | nil => exact h
  | cons m l ih =>
    exact ih (h.move (hl m (List.mem_cons_self ..))) (fun k e => hl k (List.mem_cons_of_mem _ e))

theorem Tracks.fractional (h : Tracks H t L R) :
    I • t.H = block H L.p R.p * (block H L.q R.q)⁻¹ := by
  rw [←h.graph,← Matrix.smul_mul,Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.nz),
    Matrix.mul_one]

theorem fractional (hs : s.Valid) {l : List (Move ι)} (hl : ∀ m ∈ l, m ≠ .all) :
    let L := (leftFrame ι).walk l
    let R := (rightFrame ι).walk l
    (block s.H L.q R.q).det ≠ 0 ∧
      I • (s.transform l).2.H = block s.H L.p R.p * (block s.H L.q R.q)⁻¹ :=
  ⟨((tracks_start hs).walk hl).nz, ((tracks_start hs).walk hl).fractional⟩

end ECDLP.Gauss.Packet
