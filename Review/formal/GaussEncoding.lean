import Review.formal.GaussPacketBounds
import Review.formal.RationalPacket

/-!
# Exact packet encodings

All comparisons concern the reduced numerators and positive denominators
of Lean rationals. The input common denominator is used in proofs only.
A complex entry is represented by a pair of independent rationals.
-/

namespace ECDLP.Gauss.QPacket
open Matrix Complex
open ECDLP.Gauss.Quotient (Whole Fits)
open ECDLP.Gauss.Quotient.Ambient (Size)
open ECDLP.Gauss.Packet (Scaled Origin Envelope)
open DLog.RationalInput (value)
open ECDLP.Numerics (Pair)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : QPacket ι} {A B D E : ℕ} {q : ℚ} {z : Pair}


def PairSize (z : Pair) (A : ℕ) := Size z.1 A ∧ Size z.2 A

structure Encoded (s : QPacket ι) (A : ℕ) : Prop where
  matrix : ∀ i j, PairSize (s.H i j) A
  fst : ∀ i, Size (s.a i) A
  snd : ∀ i, Size (s.b i) A
  phase : Size s.c A

theorem size_mono (h : Size q A) (e : A ≤ B) : Size q B :=
  ⟨h.1.trans e,h.2.trans e⟩

theorem PairSize.mono (h : PairSize z A) (e : A ≤ B) : PairSize z B :=
  ⟨size_mono h.1 e,size_mono h.2 e⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Encoded.mono (h : Encoded s A) (e : A ≤ B) : Encoded s B :=
  ⟨fun i j => (h.matrix i j).mono e,fun i => size_mono (h.fst i) e,
    fun i => size_mono (h.snd i) e,size_mono h.phase e⟩

theorem clean (q : ℚ) (D : ℕ) : Scaled D (q:ℝ) ↔ Whole ((D:ℚ)*q) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,by exact_mod_cast h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by exact_mod_cast h⟩

theorem pair_clean (z : Pair) (D : ℕ) :
    (D:ℂ)*value z ∈ Packet.plane ↔ Scaled D (z.1:ℝ) ∧ Scaled D (z.2:ℝ) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,by simpa [value] using congrArg Complex.re h⟩,
      ⟨b,by simpa [value] using congrArg Complex.im h⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a,b,by apply Complex.ext <;> simp [value,ha,hb]⟩

theorem rat_bound (h : Size q A) : |(q:ℝ)| ≤ (A:ℝ) := by exact_mod_cast h.abs

theorem PairSize.bound (h : PairSize z A) : ‖value z‖ ≤ ((2*A:ℕ):ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,two_mul]
  exact add_le_add (rat_bound h.1) (rat_bound h.2)

abbrev Place (ι : Type) := ((ι × ι) ⊕ (ι × ι)) ⊕ (ι ⊕ ι) ⊕ Unit

def entry (s : QPacket ι) : Place ι → ℚ :=
  Sum.elim (Sum.elim (fun p => (s.H p.1 p.2).1) (fun p => (s.H p.1 p.2).2))
    (Sum.elim (Sum.elim s.a s.b) (fun _ => s.c))

def common (s : QPacket ι) := ∏ j, (s.entry j).den

omit [DecidableEq ι] in
theorem common_pos (s : QPacket ι) : 0 < s.common := Finset.prod_pos fun _ _ => Rat.den_pos _

omit [DecidableEq ι] in
theorem scaled_entry (s : QPacket ι) (a : Place ι) :
    Scaled s.common (s.entry a:ℝ) := by
  obtain ⟨e,he⟩ := Finset.dvd_prod_of_mem (fun j => (s.entry j).den) (Finset.mem_univ a)
  rw [clean]
  refine ⟨(s.entry a).num * e,?_⟩
  rw [common,he,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]

omit [DecidableEq ι] [Fintype ι] in
theorem Encoded.entry_size (h : Encoded s A) (a : Place ι) : Size (s.entry a) A := by
  rcases a with (p|p)|((i|i)|u)
  · exact (h.matrix p.1 p.2).1
  · exact (h.matrix p.1 p.2).2
  · exact h.fst i
  · exact h.snd i
  · exact h.phase

def count (d : ℕ) := d*d+d*d+(d+d+1)

omit [DecidableEq ι] in
theorem Encoded.common_le (h : Encoded s A) : s.common ≤ A^(count (Fintype.card ι)) :=
  calc
    _ ≤ ∏ _ : Place ι, A := Finset.prod_le_prod (fun j _ => (h.entry_size j).1)
    _ = _ := by simp [Place,count]

omit [DecidableEq ι] in
theorem Encoded.origin (h : Encoded s A) : Origin s.val s.common (2*A) := by
  have ha : 1 ≤ A := s.c.den_pos.trans_le h.phase.1
  have e : A ≤ 2*A := Nat.le_mul_of_pos_left A (by decide)
  have one := ha.trans e
  have wide := h.mono e
  refine ⟨s.common_pos,?_,fun i j => (h.matrix i j).bound,?_,
    ⟨one,fun i => rat_bound (wide.fst i),fun i => rat_bound (wide.snd i),?_⟩⟩
  · intro i j
    exact (pair_clean (s.H i j) _).mpr ⟨s.scaled_entry (.inl (.inl (i,j))),
      s.scaled_entry (.inl (.inr (i,j)))⟩
  · exact Packet.ExactCenters.start (fun i => s.scaled_entry (.inr (.inl (.inl i))))
      (fun i => s.scaled_entry (.inr (.inl (.inr i)))) (s.scaled_entry (.inr (.inr ())))
  · exact (rat_bound wide.phase).trans (le_self_pow₀ (Nat.one_le_cast.mpr one) (by decide))

def scalarCap (D A : ℕ) := D + D*A
def planeCap (B : ℕ) := scalarCap (B^2) B
def encodingCap (D B A : ℕ) :=
  planeCap B + scalarCap (2*D) A + scalarCap (Packet.phaseDen D) (A^2)

theorem scaled_size (hd : 0 < D) (h : Scaled D (q:ℝ)) (b : |(q:ℝ)| ≤ (A:ℝ)) :
    Size q (scalarCap D A) := by
  have a : |q| ≤ (A:ℚ) := by exact_mod_cast b
  obtain ⟨u,v⟩ := ((clean q D).mp h).sizes hd a
  rw [← Int.natCast_natAbs,Int.ofNat_le] at v
  exact ⟨u.trans (Nat.le_add_right _ _),v.trans (Nat.le_add_left _ _)⟩

theorem pair_size (hd : 0 < E) (he : E ≤ B^2) (hm : (E:ℂ)*value z ∈ Packet.plane)
    (hb : ‖value z‖ ≤ (B:ℝ)) : PairSize z (planeCap B) := by
  have up : scalarCap E B ≤ planeCap B :=
    Nat.add_le_add he (Nat.mul_le_mul_right _ he)
  have cl := (pair_clean z E).mp hm
  exact ⟨size_mono (scaled_size hd cl.1 ((abs_re_le_norm _).trans hb)) up,
    size_mono (scaled_size hd cl.2 ((abs_im_le_norm _).trans hb)) up⟩

omit [Fintype ι] [DecidableEq ι] in
theorem from_envelope (hd : 0 < D) (h : Envelope s.val D B A) :
    Encoded s (encodingCap D B A) := by
  obtain ⟨⟨E,ne,up,cl⟩,b⟩ := h.matrix.data
  have fst : planeCap B ≤ encodingCap D B A :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have snd : scalarCap (2*D) A ≤ encodingCap D B A :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have pos : 0 < 2*D := by positivity
  refine ⟨fun i j => (pair_size (z:=s.H i j) ne up (cl i j) (b i j)).mono fst,
    fun i => size_mono (scaled_size pos (h.exactCenters.fst i) (h.centers.fst i)) snd,
    fun i => size_mono (scaled_size pos (h.exactCenters.snd i) (h.centers.snd i)) snd,?_⟩
  have p : 0 < Packet.phaseDen D := by unfold Packet.phaseDen; positivity
  have b' : |(s.c:ℝ)| ≤ ((A^2:ℕ):ℝ) := by rw [Nat.cast_pow]; exact h.centers.phase
  exact size_mono (scaled_size p h.exactCenters.phase b') (Nat.le_add_left _ _)

end ECDLP.Gauss.QPacket
