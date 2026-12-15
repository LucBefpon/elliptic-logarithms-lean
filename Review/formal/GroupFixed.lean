import Review.formal.GroupRAMEncoding

/-!
# Fixed-width coefficients without a cardinality field
Each field digit has a single extra top bit. In the low-first binary
representation this appends exactly one high marker to a block of
bits(p) digits, including any required zero padding.
-/
namespace ECDLP.Fixed
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters ECDLP.RAM
open ECDLP.BitStacks (binaryWord binary_length num num_high num_short)
open WeierstrassCurve

def code (p x : ℕ) := x + 2^bits p

theorem interval {p x : ℕ} (h : x<p) :
    2^bits p ≤ code p x ∧ code p x < 2^(bits p+1) := by
  have z := Parameters.floor p
  unfold code
  rw [pow_succ]
  omega

theorem fixed {p x : ℕ} (h : x<p) :
    (num (code p x)).length = bits p+1 ∧ bits (code p x) = bits p+1 := by
  obtain ⟨u,v⟩ := interval h
  have pos := (Nat.two_pow_pos _).trans_le u
  have l : bits p < (num (code p x)).length :=
    Nat.lt_of_not_ge fun w => (num_high _).not_ge
      ((Nat.pow_le_pow_right (by decide : 0<2) w).trans u)
  have b := (Nat.le_log2 pos.ne').mpr u
  have a := (Nat.log2_lt pos.ne').mpr v
  exact ⟨le_antisymm (num_short v) l,show (code p x).log2+1=bits p+1 by omega⟩

def block (F : Extension) (x : Fin F.degree → ZMod F.p) : Data :=
  table fun j => .n (code F.p (x j).val)

variable {F : Extension} {W : Affine F.K}

def relation (F : Extension) := block F fun j => F.c[j.val]
def value (x : F.K) := block F x.get

def point (P : W.Point) : Data := .pair (.n (Extension.tag P))
  (.pair (value (F:=F) (Extension.x P)) (value (F:=F) (Extension.y P)))

def curve (W : Affine F.K) : Data :=
  let v := value (F:=F)
  .pair (v W.a₁) (.pair (v W.a₂) (.pair (v W.a₃) (.pair (v W.a₄) (v W.a₆))))

def input (i : Problem) : Data :=
  .pair (.pair (.n i.F.p) (.pair (.n i.F.degree) (relation i.F)))
    (.pair (curve (F:=i.F) i.W) (.pair (point (F:=i.F) i.P) (point (F:=i.F) i.Q)))

private theorem all_size (k : ℕ) (x : List Data) (h : ∀ y ∈ x, y.size=k) :
    (pack x).size = x.length*(k+1)+2 := by
  induction x with
  | nil => rw [List.length_nil,zero_mul];rfl
  | cons v x ih =>
    rw [pack_cons,Data.size_pair,h v (by simp),ih (fun y e => h y (by simp [e])),
      List.length_cons,Nat.add_mul,one_mul]
    omega

theorem block_size (x : Fin F.degree → ZMod F.p) :
    (block F x).size=F.degree*(bits F.p+3)+2 := by
  unfold block table
  rw [all_size (bits F.p+2),List.length_ofFn]
  intro y m
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
  rw [Data.size_n,(fixed (ZMod.val_lt (x j))).2]

theorem bound (x : Fin F.degree → ZMod F.p) :
    bits F.q ≤ (block F x).size ∧ (block F x).size ≤ 5*bits F.q := by
  rw [block_size]
  have a := F.card_bits
  have h := F.words_log
  have b := F.deg_log
  unfold bits at *
  simp only [Nat.mul_add,Nat.mul_one] at a ⊢
  omega

theorem value_size (x : F.K) : (value (F:=F) x).size ≤ 5*bits F.q := (bound x.get).2

theorem point_size (P : W.Point) : (point (F:=F) P).size ≤ 10*bits F.q+4 := by
  have h : (Data.n (Extension.tag P)).size=2 := by cases P <;> rfl
  have a := value_size (F:=F) (Extension.x P)
  have b := value_size (F:=F) (Extension.y P)
  simp only [point,Data.size_pair,h]
  omega

theorem curve_size (W : Affine F.K) : (curve (F:=F) W).size ≤ 25*bits F.q+4 := by
  have a := value_size (F:=F) W.a₁
  have b := value_size (F:=F) W.a₂
  have c := value_size (F:=F) W.a₃
  have d := value_size (F:=F) W.a₄
  have e := value_size (F:=F) W.a₆
  simp only [curve,Data.size_pair]
  omega

theorem tree (i : Problem) : bits i.F.q ≤ (input i).size ∧ (input i).size ≤ 64*bits i.F.q := by
  have h := bound (F:=i.F) (fun j => i.F.c[j.val])
  have a := curve_size (F:=i.F) i.W
  have b := point_size (F:=i.F) i.P
  have c := point_size (F:=i.F) i.Q
  have v := (small_bits (b:=i.F.degree) (Nat.succ_pos _)).trans (i.F.deg_log.trans (Nat.le_succ _))
  have p := i.F.word_bits
  have z : 2 ≤ bits i.F.q := bits_monotone (i.F.prime.two_le.trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) i.F.p))
  simp only [input,relation,Data.size_pair,Data.size_n]
  change bits i.F.degree ≤ bits i.F.q at v
  omega

theorem length (i : Problem) :
    bits i.F.q ≤ (binaryWord (input i)).length ∧
    (binaryWord (input i)).length ≤ 128*bits i.F.q :=
  ⟨(tree i).1.trans (binary_lower _),(binary_length _).trans
    ((Nat.mul_le_mul_left _ (tree i).2).trans_eq (by ring))⟩

end ECDLP.Fixed

