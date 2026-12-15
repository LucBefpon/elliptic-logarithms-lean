import Review.formal.TateLazySample

/-!
# Guarded auxiliary-prime dispatch using the tree-free query
With the original charge at scalar reads, every eligible prime accepts
the same field result and the same outer resource ceiling.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open Clear Transfer LaurentReader Integer
noncomputable section
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (p : Plan I) (enum : Enumeration I) (L : BasisLift R p.n)
    (W : WeierstrassCurve.Affine R) (d : Curve.Data I R)
    (sym : ∀ i j, d.cp i j=d.cp j i) (box : BoxFeeds I p.cut p.bits)
    (char : Nat) (z : Price) (hi : Fintype.card I≤4*p.d)

def query (e : p.Prime) (j : Nat) : Word e.F 7817 (Fraction.depth I) :=
  Word.extract j fun x =>
    finish (w:=account p char z) (atPoint p L W d sym e x) enum (capacity p e)
      p.pick (box e x) e.hi.le hi

theorem query_eq (e : p.Prime) (j : Nat) :
    (query p enum L W d sym box char z hi e j).run=
    (Transfer.query p enum L W d sym box e j).run := by
  simp only [query,Transfer.query,Word.run_extract]
  apply congrArg (Interpolation.recover j)
  funext x
  exact finish_eq (w:=account p char z) _ _ _ _ _ _ _

set_option exponentiation.threshold 8192 in
theorem query_bounds (e : p.Prime) (j t s : Nat) (ht : 1≤t) :
    let a := (query p enum L W d sym box char z hi e j).code
    a.elapsed t ≤ fieldBudget p.scans*t ∧ a.peak s ≤ Transfer.live I+s := by
  let a := query p enum L W d sym box char z hi e j
  have f : radix e.F≤8*(p.scans+2) := by
    unfold radix
    rw [ZMod.card]
    have : e.q<p.scans := e.hi
    omega
  have h : a.code.time≤fieldBudget p.scans := by
    apply a.time.trans
    apply le_trans (Nat.mul_le_mul_right _ (capacity p e).narrow)
    rw [←pow_add,show 3+7817=7820 by decide]
    unfold fieldBudget
    exact Nat.pow_le_pow_left f _
  exact ⟨(a.code.elapsed_le t ht).trans (Nat.mul_le_mul_right _ h),
    (a.code.peak_le s).trans (Nat.add_le_add_right a.space _)⟩

def accept (e : p.Prime) (j : Nat) : Answer :=
  let a := query p enum L W d sym box char z hi e j
  ⟨a.run.val,fun t => a.code.elapsed t,fun s => a.code.peak s⟩

def readPrime (j q : Nat) : Answer :=
  if h : q<p.scans then
    let g := Integer.modulus (p:=0) p.cut h
    prepend g.code (if u : g.code.run=1 then reject
      else accept p enum L W d sym box char z hi ⟨q,(good p h u).1,h,(good p h u).2⟩ j)
  else reject

theorem readPrime_eq (j q : Nat) :
    (readPrime p enum L W d sym box char z hi j q).val=
      (Transfer.read p enum L W d sym box j q).val := by
  unfold readPrime Transfer.read
  split
  · dsimp only [prepend]
    split
    · rfl
    simp only [accept,Transfer.accept,query_eq]
  rfl

theorem read_bounds (j q t s : Nat) (ht : 1≤t) :
    let a := readPrime p enum L W d sym box char z hi j q
    a.time t≤readerTime p.scans t ∧ a.space s≤Transfer.live I+s+40 := by
  have pos : 1≤fieldBudget p.scans*t := Nat.mul_pos (field_pos _) ht
  unfold readPrime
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
    obtain ⟨l,m⟩ := query_bounds p enum L W d sym box char z hi e j t s ht
    change g.code.elapsed 1+2+(query p enum L W d sym box char z hi e j).code.elapsed t≤_ ∧
      g.code.peak 1+4+(query p enum L W d sym box char z hi e j).code.peak s≤_
    omega
  exact ⟨ht.trans (reader_big _ _),by simp [reject]⟩

end
end ECDLP.Tate.Schedule.Lazy
