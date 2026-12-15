import Review.formal.TateLaurentScan

/-!
# Public box growth theorems
This is a compositional result. The numerical time and space bounds on
admissible tabulated inputs and the cost of the public input reader are
parameters of the statement.
-/
namespace ECDLP.Tate.Schedule.LaurentReader.Growth
set_option autoImplicit false
open Clear Clear.Radix Parameters Gauss.Growth
variable {ι : Type*} {s : Scale ι} {m : ι → Nat} {z : ι → Price}

theorem width_poly (s : Scale ι) : Poly s (fun i => width (s.bits i)) :=
  (s.input.add (Bound.lit _ 1)).down (fun i => width_le (s.positive i))

theorem scans (h : ∀ i, m i≤4*dim (s.bits i)) :
    Subexp s (fun i => scan (s.bits i) (m i)) := by
  let n := Bound.lit s.exp
  have d := s.digits.poly.time
  have a : Subexp s m := ((n 4).mul d).down h
  have w := (width_poly s).time
  have c := (((n 2).mul w).add (n 9)).mul d
  have mass := power h (r:=fun i => exponent (s.bits i) (m i)) (fun _ => le_rfl)
  have H := ((rate a (n 2)).mul mass).add (n 1)
  have b := c.add ((rate a s.input.time).mul mass)
  have l := power h (r:=m) (fun i => by unfold exponent; omega)
  have p := power h (r:=fun i => price (s.bits i) (m i)) (fun i => by unfold exponent; omega)
  have r := power h (r:=fun i => 20*m i+54) (fun i => by unfold exponent; omega)
  have raw := (((((n 16).add ((n 8).mul l)).add H).add
    ((H.add (n 4)).mul H)).add (H.mul (H.mul H))).add (outer H)
  have branch := ((a.mul H).add (p.mul (r.mul H))).add H
  have cut := (((raw.add b).add branch).add (allowance a H)).add (n 4)
  exact ((n 2).mul ((n 8).mul (((cut.add b).add (n 4)).pow 2))).add (n 1)

theorem limit (s : Scale ι) :
    Subexp s (fun i => LaurentReader.limit (s.bits i)) := by
  simp only [LaurentReader.limit,single_scan,pair_scan]
  exact (scans (m:=fun i => 2*dim (s.bits i)) (fun _ => by omega)).max
    (scans (m:=fun i => 4*dim (s.bits i)) (fun _ => le_rfl))

theorem work (s : Scale ι) :
    Subexp s (fun i => LaurentReader.work (LaurentReader.limit (s.bits i))) :=
  (((limit s).add (Bound.lit _ 8)).pow 4).down (fun _ => work_le)

set_option exponentiation.threshold 24000 in
theorem duration (t : Subexp s (fun i => (z i).time)) :
    Subexp s (fun i => LaurentReader.duration (s.bits i) (z i)) :=
  (((Bound.lit s.exp 8).mul ((work s).add (Bound.lit _ 2))).pow 23519).mul t

theorem hold (u : Poly s (fun i => (z i).space)) :
    Poly s (fun i => LaurentReader.hold (s.bits i) (z i)) :=
  u.add ((Bound.lit _ 100000).mul ((s.digits.poly.add (Bound.lit _ 1)).pow 2))

theorem wordBits (s : Scale ι) :
    ∃ f : ι → Nat, Poly s f ∧ ∀ i, ∀ N≤LaurentReader.limit (s.bits i), ∀ p≤2^s.bits i,
      Integer.size (LaurentReader.work N) (p+span (13*dim (s.bits i)) N)^7200 < 2^f i := by
  obtain ⟨k,h⟩ := (limit s).explicit
  let n := Bound.lit s.poly
  let K := fun i => k*s.clock i
  refine ⟨fun i => LaurentReader.wordBits (dim (s.bits i)) (K i) (s.bits i),?_,
    fun i N l p hp => word_power _ (l.trans (h i)) hp⟩
  have a := (n k).mul s.clockPoly
  have b := ((n 4).mul (a.add (n 4))).add s.input
  have d := ((n 13).mul s.digits.poly).add (n 1)
  exact (((n 6).add (b.mul d)).mul (n 7200)).add (n 1)

end ECDLP.Tate.Schedule.LaurentReader.Growth
