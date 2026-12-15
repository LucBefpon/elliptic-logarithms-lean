import Review.formal.TateTransferReader

/-!
# Composition of the per-prime query and signed CRT
The uniform charge for an external read includes field-word transfer,
the scalar input reader and any box calls. It also bounds one elementary
target-ring operation when the final polynomial is evaluated.
-/
namespace ECDLP.Tate.Schedule.Transfer
set_option autoImplicit false
open ECDLP.Clear
open Integer (fan)
noncomputable section

def readerTime (N t : Nat) := fan N*(fieldBudget N*t)
def innerTime (N t : Nat) := fan N^22*readerTime N t
def totalTime (N t : Nat) := fan N*innerTime N t

set_option exponentiation.threshold 8192 in
theorem total_eq (N t : Nat) : totalTime N t=fan N^7844*t := by
  change fan N*(fan N^22*(fan N*(fan N^7820*t)))=_
  rw [←mul_assoc (fan N) (fan N^7820),←pow_succ',←mul_assoc (fan N^22),
    ←pow_add,←mul_assoc,←pow_succ']

set_option exponentiation.threshold 8192 in
theorem base_bound (N : Nat) : fan N^5≤fieldBudget N :=
  Nat.pow_le_pow_right Integer.Register.fan_pos (by decide : 5≤7820)

theorem field_pos (N : Nat) : 1≤fieldBudget N :=
  (Nat.pow_pos Integer.Register.fan_pos).trans_le (base_bound N)

theorem reader_big (N t : Nat) : t≤readerTime N t :=
  (Nat.le_mul_of_pos_left _ (field_pos N)).trans
    (Nat.le_mul_of_pos_left _ Integer.Register.fan_pos)

theorem inner_big (N t : Nat) : t≤ innerTime N t :=
  (reader_big N t).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos Integer.Register.fan_pos))

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (p : Plan I) (enum : Enumeration I) (L : BasisLift R p.n)
    (W : WeierstrassCurve.Affine R) (d : Curve.Data I R)
    (sym : ∀ i j, d.cp i j=d.cp j i) (box : BoxFeeds I p.cut p.bits)

theorem read_bounds (j q t s : Nat) (ht : 1≤t) :
    let a := read p enum L W d sym box j q
    a.time t≤readerTime p.scans t ∧ a.space s≤live I+s+40 := by
  have pos : 1≤fieldBudget p.scans*t := Nat.mul_pos (field_pos _) ht
  unfold read
  split
  · rename_i hq
    let g := Integer.modulus (p:=0) p.cut hq
    have a : g.code.elapsed 1≤fieldBudget p.scans*t :=
      (g.time 1 le_rfl).trans (Nat.mul_le_mul (base_bound _) ht)
    have b : g.code.peak 1≤31 := g.live 1 le_rfl
    have r : 4≤fan p.scans := by unfold fan; omega
    have up : 4*(fieldBudget p.scans*t)≤readerTime p.scans t := Nat.mul_le_mul_right _ r
    dsimp only [prepend]
    split
    · change g.code.elapsed 1+2+1≤_ ∧ g.code.peak 1+4+1≤_
      omega
    rename_i ne
    let e : p.Prime := ⟨q,(good p hq ne).1,hq,(good p hq ne).2⟩
    let : Fact q.Prime := ⟨(good p hq ne).2⟩
    obtain ⟨l,m⟩ := query_bounds p enum L W d sym box e j t s ht
    change g.code.elapsed 1+2+(query p enum L W d sym box e j).code.elapsed t≤_ ∧
      g.code.peak 1+4+(query p enum L W d sym box e j).code.peak s≤_
    omega
  exact ⟨ht.trans (reader_big _ _),by simp [reject]⟩

def register (p₀ : Nat) (hp : 0<p₀) (j : Nat) :
    Integer.Register p.scans p₀ 22 274
      (Entry.integer p₀ (values p L W d sym box) j) := by
  let r := fun q => (read p enum L W d sym box j q).val
  have e : r=Entry.residueAt (values p L W d sym box) j :=
    funext (read_eq p enum L W d sym box j)
  let v := Integer.reconstruct (r:=r) (read_small p enum L W d sym box j) p.cut hp
  exact Integer.Register.cast
    (congrArg (SignedCRT.fromPrimes (p₀:Int) p.cut p.bits) e) v

theorem register_bounds (p₀ : Nat) (hp : 0<p₀) (j t s : Nat) (ht : 1≤t) :
    let a := (register p enum L W d sym box p₀ hp j).code
    a.run=Entry.integer p₀ (values p L W d sym box) j ∧
    a.elapsed (readerTime p.scans t)≤ innerTime p.scans t ∧
    a.peak (live I+s+40)≤live I+s+172 ∧
    a.magnitude≤Integer.size p.scans p₀^274 :=
  let a := register p enum L W d sym box p₀ hp j
  ⟨a.exact,a.time _ (ht.trans (reader_big _ _)),a.live _ (by omega),a.mag⟩

end
end ECDLP.Tate.Schedule.Transfer
