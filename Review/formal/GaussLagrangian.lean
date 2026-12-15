import Review.formal.GaussProjected
import Review.formal.GaussBounds

/-!
# A primitive isotropic frame with uniformly short columns

The argument is by dimension. A nonzero short vector gives a short
horizontal unit vector in suitable coordinates. Complete this vector by
lifting the recursively constructed frame of the principal submatrix,
rounding in the removed direction, then pull the whole frame back.
No lower spectral bound or condition number occurs in the result.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix ECDLP.Gauss.Metric ECDLP.Gauss.Layer
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι}

def Good (s : Packet ι) (F : Frame ι) : Prop :=
  F.Isotropic ∧ F.Primitive ∧ ∀ i, gram s.H F i i ≤ envelope ι

theorem grow (i : ι) : envelope (Rest i) + 2 * (Fintype.card ι:ℝ) ≤ envelope ι := by
  have lt : Fintype.card (Rest i) + 1 ≤ Fintype.card ι :=
    Fintype.card_subtype_lt (x:=i) (fun h => h rfl)
  have le : (Fintype.card (Rest i):ℝ)+1 ≤ Fintype.card ι := by exact_mod_cast lt
  unfold envelope
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι),
    pow_le_pow_left₀ (by positivity) le 2]

omit [Fintype ι] in
private theorem col (i : ι) (a : ℤ) (v : Rest i → ℤ)
    (A : Matrix (Rest i) (Rest i) ℤ) (j : Rest i) :
    (fun l => (block i a v A l j.val:ℝ)) = pad i (v j:ℝ) (fun l => (A l j:ℝ)) := by
  apply funext
  refine by_coord (i:=i) ?_ ?_
  · simp
  · intro l; simp

theorem grow_frame (hs : s.Valid) {i : ι}
    (small : (s.H.map re)⁻¹ i i ≤ 2*(Fintype.card ι:ℝ))
    {F : Frame (Rest i)} (hf : (lower s i).Good F) :
    ∃ G, s.Good G := by
  have lift_each (j : Rest i) := Layer.lift hs i (fun l => (F.p l j:ℝ)) (fun l => (F.q l j:ℝ))
  choose v hv using lift_each
  refine ⟨extend i F v, extend_iso hf.1 _, extend_prim hf.2.1 _, ?_⟩
  refine by_coord (i:=i) ?_ ?_
  · have q : ∀ j, (extend i F v).q j i = 0 := by
      refine by_coord (i:=i) ?_ ?_ <;> simp [extend]
    have p : ∀ j, j ≠ i → (extend i F v).p j i = 0 := by
      intro j hj
      change block i 1 v F.p (⟨j,hj⟩ : Rest i).val i = _
      rw [block_rest, pad_self]
    rw [horiz _ q p]
    simp only [extend,block_first,pad_self,Int.cast_one,one_pow,one_mul]
    exact small.trans ((le_add_of_nonneg_left (envelope_pos _).le).trans (grow i))
  · intro j
    rw [gram_axis]
    simp only [extend,col,Pi.zero_apply,Int.cast_zero]
    apply (hv j).trans
    rw [← gram_axis]
    exact (add_le_add (hf.2.2 j) small).trans (grow i)

theorem empty_frame [IsEmpty ι] (s : Packet ι) : ∃ F, s.Good F := by
  refine ⟨⟨1,0⟩,?_,?_,fun i => isEmptyElim i⟩
  · simp [Frame.Isotropic]
  · exact ⟨1,0,by simp⟩

theorem short_frame {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Packet ι} (hs : s.Valid) : ∃ F, s.Good F := by
  cases isEmpty_or_nonempty ι with
  | inl e => exact empty_frame _
  | inr ne =>
    obtain ⟨c⟩ := ne
    obtain ⟨l,i,_,small⟩ := short_axis hs c
    let t := (s.transform l).2
    have ht : t.Valid := (keeps_transform hs ⟨0,0⟩ l).valid
    have subvalid := lower_valid ht i
    obtain ⟨F,hF⟩ := short_frame subvalid
    obtain ⟨G,hG⟩ := grow_frame ht small hF
    obtain ⟨L,iso,prim,hL⟩ := Frame.preimage hG.1 hG.2.1 l
    refine ⟨L,iso,prim,?_⟩
    rw [← (keeps_transform hs L l).invariant,hL]
    exact hG.2.2
termination_by Fintype.card ι
decreasing_by exact Fintype.card_subtype_lt (x:=i) (fun h => h rfl)

end ECDLP.Gauss.Packet

