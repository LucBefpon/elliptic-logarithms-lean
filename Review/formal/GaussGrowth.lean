import Review.formal.Parameters
import Review.formal.GaussRatCharge

/-!
# Uniform space and time bounds for indexed families

Allow the index to record an input or any legal internal branch. The
degree or exponent chosen once for a family is independent of its index.
Scale.standard recovers the original field-bit schedule. A second
instance uses the boxed sum's input size, precision and dimension directly.
Subexp is the bound by a fixed power of the chosen time base. Only the
standard schedule asserts a subexponential rate in s.bits.
-/


namespace ECDLP.Gauss.Growth

open ECDLP.Parameters

variable {ι : Type*}


structure Scale (ι : Type*) where
  bits : ι → ℕ
  positive : ∀ i, 0 < bits i
  extent : ι → ℕ
  axes : ι → ℕ
  clock : ι → ℕ
  room : ∀ i, bits i + 1 ≤ extent i
  enough : ∀ i, dim (bits i) ≤ axes i
  fits : ∀ i, axes i ≤ extent i
  paced : ∀ i, width (bits i) ≤ clock i
  counter : ∀ i, clock i ≤ (extent i)^2
  sweep : ∀ i, (extent i)^(axes i) ≤ 2^(2*clock i)

def Scale.standard (b : ι → ℕ) (h : ∀ i, 0 < b i) : Scale ι where
  bits := b
  positive := h
  extent i := b i + 1
  axes i := dim (b i)
  clock i := width (b i)
  room _ := le_rfl
  enough _ := le_rfl
  fits _ := Nat.succ_le_succ (Nat.div_le_self _ _)
  paced _ := le_rfl
  counter i := (width_le (h i)).trans (Nat.le_self_pow (by decide) _)
  sweep i := by simpa using absorb (h i) 0 1

def Scale.reindex {κ : Type*} (s : Scale ι) (f : κ → ι) : Scale κ :=
  ⟨fun j => s.bits (f j),fun j => s.positive (f j),fun j => s.extent (f j),
    fun j => s.axes (f j),fun j => s.clock (f j),fun j => s.room (f j),
    fun j => s.enough (f j),fun j => s.fits (f j),fun j => s.paced (f j),
    fun j => s.counter (f j),fun j => s.sweep (f j)⟩

theorem Scale.extent_two (s : Scale ι) (i : ι) : 2 ≤ s.extent i :=
  (Nat.succ_le_succ (s.positive i)).trans (s.room i)

theorem Scale.axis_pos (s : Scale ι) (i : ι) : 0 < s.axes i :=
  (Nat.succ_pos _).trans_le (s.enough i)

theorem Scale.tick (s : Scale ι) (i : ι) : 0 < s.clock i :=
  (width_pos _).trans_le (s.paced i)

structure Base (ι : Type*) where
  size : ι → ℕ
  two : ∀ i, 2 ≤ size i

def Bound (u : Base ι) (f : ι → ℕ) := ∃ k : ℕ, ∀ i, f i ≤ (u.size i)^k

def Scale.poly (s : Scale ι) : Base ι :=
  ⟨s.extent,s.extent_two⟩

def Scale.exp (s : Scale ι) : Base ι :=
  ⟨fun i => 2^s.clock i,fun i => by
    simpa using Nat.pow_le_pow_right (n:=2) (by decide) (s.tick i)⟩

abbrev Poly (s : Scale ι) := Bound s.poly
abbrev Subexp (s : Scale ι) := Bound s.exp

def SmallDim (s : Scale ι) (f : ι → ℕ) := ∃ k : ℕ, ∀ i, f i ≤ k * s.axes i

variable {s : Scale ι} {u : Base ι} {f g : ι → ℕ}

theorem Bound.lit (u : Base ι) (k : ℕ) : Bound u (fun _ => k) :=
  ⟨k,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (u.two i) k)⟩

theorem Bound.down (h : Bound u f) (l : ∀ i, g i ≤ f i) : Bound u g := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,fun i => (l i).trans (p i)⟩

theorem Bound.add (h : Bound u f) (t : Bound u g) : Bound u (fun i => f i + g i) := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := t
  refine ⟨max k l+1,fun i => ?_⟩
  have a : 1 ≤ u.size i := (by decide : 1 ≤ 2).trans (u.two i)
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ (u.two i))
  rw [mul_two]
  exact Nat.add_le_add ((p i).trans (Nat.pow_le_pow_right a (le_max_left _ _)))
    ((q i).trans (Nat.pow_le_pow_right a (le_max_right _ _)))

theorem Bound.mul (h : Bound u f) (t : Bound u g) : Bound u (fun i => f i * g i) := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := t
  exact ⟨k+l,fun i => by rw [pow_add]; exact Nat.mul_le_mul (p i) (q i)⟩

theorem Bound.pow (h : Bound u f) (l : ℕ) : Bound u (fun i => (f i)^l) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k*l,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (p i) _⟩

theorem Bound.max (h : Bound u f) (t : Bound u g) : Bound u (fun i => max (f i) (g i)) :=
  (h.add t).down (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem Bound.log (h : Bound u f) : Bound u (fun i => (f i).log2) :=
  h.down (fun _ => Nat.log2_le_self _)

theorem Scale.input (s : Scale ι) : Poly s s.bits :=
  ⟨1,fun i => by rw [pow_one]; exact (Nat.le_succ _).trans (s.room i)⟩

theorem Scale.clockPoly (s : Scale ι) : Poly s s.clock := ⟨2,s.counter⟩

theorem Scale.digits (s : Scale ι) : SmallDim s (fun i => dim (s.bits i)) :=
  ⟨1,fun i => (s.enough i).trans (one_mul _).symm.le⟩

theorem SmallDim.lit (s : Scale ι) (k : ℕ) : SmallDim s (fun _ => k) :=
  ⟨k,fun i => Nat.le_mul_of_pos_right k (s.axis_pos i)⟩

theorem SmallDim.down (h : SmallDim s f) (p : ∀ i, g i ≤ f i) : SmallDim s g := by
  obtain ⟨k,l⟩ := h
  exact ⟨k,fun i => (p i).trans (l i)⟩

theorem SmallDim.add (h : SmallDim s f) (t : SmallDim s g) : SmallDim s (fun i => f i+g i) := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := t
  exact ⟨k+l,fun i => by rw [Nat.add_mul]; exact Nat.add_le_add (p i) (q i)⟩

theorem SmallDim.scale (h : SmallDim s f) (c : ℕ) : SmallDim s (fun i => c*f i) := by
  obtain ⟨k,p⟩ := h
  exact ⟨c*k,fun i => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (p i)⟩

theorem SmallDim.poly (h : SmallDim s f) : Poly s f := by
  obtain ⟨k,p⟩ := h
  have e : Poly s s.axes := ⟨1,fun i => by rw [pow_one]; exact s.fits i⟩
  exact ((Bound.lit s.poly k).mul e).down p

theorem Poly.time (h : Poly s f) : Subexp s f := by
  obtain ⟨k,p⟩ := h
  refine ⟨2*k,fun i => (p i).trans ?_⟩
  change (s.extent i)^k ≤ (2^s.clock i)^(2*k)
  rw [pow_mul,←pow_mul (2:ℕ),Nat.mul_comm (s.clock i)]
  apply Nat.pow_le_pow_left
  exact (Nat.le_self_pow (s.axis_pos i).ne' _).trans (s.sweep i)

theorem Poly.raise (h : Poly s f) (t : SmallDim s g) :
    Subexp s (fun i => (f i)^(g i)) := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := t
  refine ⟨2*(k*l),fun i => ?_⟩
  apply (Nat.pow_le_pow_left (p i) (g i)).trans
  change ((s.extent i)^k)^(g i) ≤ (2^s.clock i)^(2*(k*l))
  rw [←pow_mul,pow_mul (2^s.clock i),←pow_mul (2:ℕ),Nat.mul_comm (s.clock i)]
  apply le_trans _ (Nat.pow_le_pow_left (s.sweep i) (k*l))
  rw [←pow_mul,Nat.mul_comm (s.axes i),Nat.mul_assoc]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) (s.extent_two i)) (Nat.mul_le_mul_left _ (q i))

theorem Subexp.explicit (h : Subexp s f) :
    ∃ c : ℕ, ∀ i, f i ≤ 2^(c*s.clock i) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,fun i => by rw [Nat.mul_comm,pow_mul]; exact p i⟩

theorem Subexp.rate (h : Subexp s f) (k : ℕ)
    (standard : ∀ i, s.clock i = width (s.bits i)) :
    ∃ n : ℕ, ∀ i, n ≤ s.bits i → (f i)^k ≤ 2^(s.bits i) := by
  obtain ⟨c,p⟩ := h.explicit
  refine ⟨2^(16*(k*c)*(k*c)+2),fun i l => ?_⟩
  apply (Nat.pow_le_pow_left (p i) k).trans
  rw [standard,← pow_mul,Nat.mul_comm _ k,← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (sublinear _ _ l)

end ECDLP.Gauss.Growth
