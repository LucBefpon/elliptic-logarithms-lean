import Review.formal.GaussReindex
import Mathlib.Tactic

/-!
The absolute amplification of any Fourier word is governed by a single
determinant involving the input. Along a pivot the complex matrix
P - i H Q changes by a row scaling followed by additions of that row.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def signal (H : Matrix ι ι ℂ) (F : Frame ι) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => (F.p i j:ℂ) - I * (H *ᵥ (fun r => (F.q r j : ℂ))) i)

theorem signal_eq (H : Matrix ι ι ℂ) (F : Frame ι) :
    signal H F = asC F.p - I • (H * asC F.q) := by
  ext i j : 1
  rfl

theorem signal_shear (H : Matrix ι ι ℂ) (F : Frame ι) (K : Matrix ι ι ℤ) (hK : Kᵀ=K) :
    signal (shear H K) (F.move (.shear K hK)) = signal H F := by
  simp only [signal_eq,shear,Frame.move,map_sub,map_mul,add_mul,smul_mul_assoc,
    smul_add,smul_smul,I_mul_I,neg_smul,one_smul]
  abel

private theorem pivot_row (H : Matrix ι ι ℂ) (sym : Hᵀ=H) (i j : ι) (hn : H i i ≠ 0)
    (v : ι → ℂ) (p t : ℂ) :
    (if j=i then -v i else t) - I*(pivot H i *ᵥ Function.update v i p) j =
      if j=i then -I/H i i * (p-I*(H *ᵥ v) i)
      else t-I*(H *ᵥ v) j + (-I*H i j)*(-I/H i i * (p-I*(H *ᵥ v) i)) := by
  rw [pivot_mul, show clear i (Function.update v i p) = clear i v by simp [clear],
    Function.update_self]
  by_cases eq : j=i
  · subst j
    simp only [ite_true,clear,side,Function.update_self,zero_sub,mul_neg,sub_neg_eq_add]
    rw [mul_split H v i i]
    unfold clear
    field_simp
    ring_nf
    simp only [I_sq,I_pow_three]
    ring
  · have cross : H j i = H i j := congrArg (fun M => M i j) sym
    rw [ite_eq_right eq,ite_eq_right eq]
    rw [show clear i (H *ᵥ clear i v) j = (H *ᵥ clear i v) j by simp [clear,eq],
        show side H i j = H i j by simp [side,eq],
        mul_split H v i j, mul_split H v i i, cross]
    field_simp
    ring_nf
    simp only [I_sq,I_pow_three]
    ring

theorem det_pivot (H : Matrix ι ι ℂ) (F : Frame ι) (sym : Hᵀ=H) (i : ι) (hn : H i i ≠ 0) :
    (signal (pivot H i) (F.rotate i)).det = -I/H i i * (signal H F).det := by
  let B := signal H F
  let c : ι → ℂ := fun j => if j=i then 0 else -I*H i j
  let U := B.updateRow i ((-I/H i i) • B i)
  have e : (signal (pivot H i) (F.rotate i)).det = U.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c i (by simp [c])
    intro j k
    have eq : (fun r => ((F.rotate i).q r k:ℂ)) =
        Function.update (fun r => (F.q r k:ℂ)) i (F.p i k:ℂ) := by
      funext r
      by_cases h : r=i
      · simp [Frame.rotate,h]
      · simp [Frame.rotate,h,Matrix.updateRow_ne]
    have ep : ((F.rotate i).p j k:ℂ) =
        if j=i then -(F.q i k:ℂ) else (F.p j k:ℂ) := by
      by_cases h : j=i
      · simp [Frame.rotate,h]
      · simp [Frame.rotate,h,Matrix.updateRow_ne]
    rw [signal,of_apply,eq,ep]
    have v := pivot_row H sym i j hn (fun r => (F.q r k:ℂ)) (F.p i k) (F.p j k)
    refine v.trans ?_
    by_cases h : j=i
    · subst j
      simp [U,B,signal,c]
    · simp [h,U,B,signal,c,Matrix.updateRow_ne]
  rw [e]
  unfold U B
  rw [det_updateRow_smul,updateRow_eq_self]

omit [Fintype ι] [DecidableEq ι] in
theorem root_sq (s : Packet ι) (i : ι) :
    ‖s.rootFactor i‖^2 = ‖-I/s.H i i‖ := by
  have h := cpow_mul_nat (s.H i i) (1/2) 2
  norm_num at h
  rw [rootFactor,←norm_pow,div_pow,one_pow, ← h]
  simp

def Balance (s : Packet ι) (F G : Frame ι) (r : ℂ × Packet ι) :=
  ‖(signal r.2.H G).det‖ = ‖r.1‖^2 * ‖(signal s.H F).det‖

variable {s : Packet ι}

theorem Balance.trans {F G L : Frame ι} {r t : ℂ × Packet ι}
    (h : s.Balance F G r) (g : r.2.Balance G L t) : s.Balance F L (bond r t) := by
  unfold Balance at *
  simp only [bond,norm_mul,g,h]
  ring

theorem balance_one (hs : s.Valid) (F : Frame ι) (i : ι) :
    s.Balance F (F.rotate i) (s.rootFactor i,s.flip i) := by
  simp only [Balance,flip,det_pivot s.H F hs.1 i (hs.2.ne i),norm_mul,root_sq]

theorem balance_rotations (hs : s.Valid) (F : Frame ι) (r : List ι) :
    s.Balance F (F.walk (r.map Move.one)) (s.rotations r) := by
  induction r generalizing s F with
  | nil => simp [Balance,rotations]
  | cons i r ih => exact (balance_one hs F i).trans (ih (hs.flip i) (F.rotate i))

theorem balance_perform (hs : s.Valid) (F : Frame ι) (m : Move ι) :
    s.Balance F (F.move m) (s.perform m) := by
  cases m with
  | one i => exact balance_one hs F i
  | all =>
    rw [←F.walk_all]
    exact balance_rotations hs F _
  | shear K h => simp only [Balance,perform,twist,signal_shear,norm_one,one_pow,one_mul]

theorem balance_transform (hs : s.Valid) (F : Frame ι) (l : List (Move ι)) :
    s.Balance F (F.walk l) (s.transform l) := by
  induction l generalizing s F with
  | nil => simp [Balance,transform]
  | cons m l ih =>
    exact (balance_perform hs F m).trans (ih (keeps_perform hs F m).valid _)

theorem amplification (hs : s.Valid) {F : Frame ι} {l : List (Move ι)}
    (hq : (F.walk l).q = 0) (hu : IsUnit (F.walk l).p.det) :
    ‖(s.transform l).1‖^2 * ‖(signal s.H F).det‖ = 1 := by
  have h := balance_transform hs F l
  unfold Balance at h
  rw [←h,signal_eq,hq,map_zero,mul_zero,smul_zero,sub_zero]
  change ‖((F.walk l).p.map (fun z : ℤ => (z:ℂ))).det‖ = 1
  rw [←Int.cast_det]
  rcases Int.isUnit_iff.mp hu with e|e <;> simp [e]

end ECDLP.Gauss.Packet
