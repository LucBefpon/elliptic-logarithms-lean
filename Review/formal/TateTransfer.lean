import Review.formal.TateTransferCharge

/-!
# A resource-bounded transfer with an external box coefficient reader
Use a single target-ring accumulator, visiting the signed recovered
coefficients from high to low. No parameter here requires storage of a
residue array or of the lifted integer polynomial.
-/
namespace ECDLP.Tate.Schedule.Transfer
set_option autoImplicit false
open Finset ECDLP.Clear
open Integer (fan)
noncomputable section
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

def horner (α : R) (a : Nat → Int) : Nat → R → R
  | 0, x => x
  | n+1, x => horner α a n (x*α+(a n:R))

theorem horner_eq (α : R) (a : Nat → Int) (n : Nat) (x : R) :
    horner α a n x=x*α^n+∑ j ∈ range n, (a j:R)*α^j := by
  induction n generalizing x with
  | zero => simp [horner]
  | succ n ih => rw [horner,ih,sum_range_succ,pow_succ]; ring

variable (p : Plan I) (enum : Enumeration I) (L : BasisLift R p.n)
    (W : WeierstrassCurve.Affine R) (d : Curve.Data I R)
    (sym : ∀ i j, d.cp i j=d.cp j i) (box : BoxFeeds I p.cut p.bits)
    (p₀ : Nat) (hp : 0<p₀)

def execute : R :=
  horner L.alpha (fun j => (register p enum L W d sym box p₀ hp j).code.run) (p.bits+1) 0

theorem execute_eq :
    execute p enum L W d sym box p₀ hp=
    Clear.transfer p₀ L.alpha p.pick p.power (p.charts L W d sym) box := by
  rw [execute,horner_eq,zero_mul,zero_add]
  unfold Clear.transfer Entry.evaluate
  exact sum_congr rfl (fun j _ => congrArg (fun z : Int => (z:R)*L.alpha^j)
    (register p enum L W d sym box p₀ hp j).exact)

def time (t : Nat) :=
  t+∑ j ∈ range (p.bits+1),
    ((register p enum L W d sym box p₀ hp j).code.elapsed (readerTime p.scans t)+3*t)

def space (s : Nat) :=
  8+max s ((range (p.bits+1)).sup (fun j =>
    (register p enum L W d sym box p₀ hp j).code.peak (live I+s+40)))

omit [DecidableEq I] in
theorem scans : p.bits+1≤p.scans := by
  unfold Plan.scans SignedCRT.span SignedCRT.bound
  have t := Nat.le_mul_of_pos_right (p.cut+p.bits+4) (by omega : 0<p.cut+p.bits+4)
  rw [sq]
  omega

theorem time_le (t : Nat) (ht : 1≤t) :
    time p enum L W d sym box p₀ hp t≤totalTime p.scans t := by
  have base := inner_big p.scans t
  have each (j : Nat) (_ : j ∈ range (p.bits+1)) :
      (register p enum L W d sym box p₀ hp j).code.elapsed (readerTime p.scans t)+3*t
        ≤ 4*innerTime p.scans t := by
    have e := (register_bounds p enum L W d sym box p₀ hp j t 0 ht).2.1
    omega
  have h := sum_le_card_nsmul _ _ _ each
  rw [card_range,smul_eq_mul] at h
  unfold time
  calc
    _ ≤ innerTime p.scans t+(p.bits+1)*(4*innerTime p.scans t) := Nat.add_le_add base h
    _ = (1+4*(p.bits+1))*innerTime p.scans t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by have := scans p; unfold fan; omega)

theorem space_le (s : Nat) :
    space p enum L W d sym box p₀ hp s≤live I+s+180 := by
  rw [space]
  have k (j : Nat) (_ : j ∈ range (p.bits+1)) :
      (register p enum L W d sym box p₀ hp j).code.peak (live I+s+40) ≤ live I+s+172 :=
    (register_bounds p enum L W d sym box p₀ hp j 1 s le_rfl).2.2.1
  exact (Nat.add_le_add_left (max_le (by omega : s≤live I+s+172) (Finset.sup_le k)) 8).trans
    (by omega)

theorem bounds (t s : Nat) (ht : 1≤t) :
    execute p enum L W d sym box p₀ hp=
      Clear.transfer p₀ L.alpha p.pick p.power (p.charts L W d sym) box ∧
    time p enum L W d sym box p₀ hp t≤fan p.scans^7844*t ∧
    space p enum L W d sym box p₀ hp s≤live I+s+180 ∧
    ∀ j, (register p enum L W d sym box p₀ hp j).code.magnitude≤Integer.size p.scans p₀^274 :=
  ⟨execute_eq ..,(time_le p enum L W d sym box p₀ hp t ht).trans_eq (total_eq _ _),
    space_le ..,fun j => (register p enum L W d sym box p₀ hp j).mag⟩

end
end ECDLP.Tate.Schedule.Transfer
