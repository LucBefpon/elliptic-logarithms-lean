import Review.formal.GroupPolynomialLift
import Review.formal.GroupWork
import Review.formal.TateTransfer

/-!
Streaming evaluation in both directions. Source reductions use one
Horner pass over the input coefficients. The final target pass keeps
one coefficient vector and consumes one signed CRT result at a time.
-/
namespace ECDLP.GroupReduction.PolynomialField
open Trace Work Polynomial Clear Finset ECDLP.Tate.Schedule

variable {A : Type} {u v t s k : ℕ}

def stream (step : A → ℤ → A) (u v : ℕ) (paid : ℕ → Run ℤ) : ℕ → A → Run A
  | 0, x => .atom x 1 1
  | k+1, x =>
    ((paid k).frame u v).next fun z => stream step u v paid k (step x z)

lemma stream_bound [CommRing A] {paid : ℕ → Run ℤ} {plain : ℕ → ℤ}
    {step : A → ℤ → A} {α : A} (u v : ℕ) (x : A)
    (update : ∀ a z, step a z = a*α+(z:A))
    (budget : ∀ i < k, Fits (paid i) (plain i) t s) :
    Fits (stream step u v paid k x) (Transfer.horner α plain k x)
      (k*(t+u)+1) (s+v+1) := by
  induction k generalizing x with
  | zero =>
    rw [stream,Transfer.horner,zero_mul,zero_add]
    exact (Fits.atom ..).weaken le_rfl (by omega)
  | succ k ih =>
    rw [stream,Transfer.horner,Nat.succ_mul k,← update]
    refine Fits.weaken (Fits.next ((budget k (by omega)).frame u v) (u:=k*(t+u)+1)
      (v:=s+v+1) ?_) (by omega) (by omega)
    exact ih _ (fun i hi => budget i (by omega))

variable {p n b cut : ℕ} [hp : Fact p.Prime] {c : Vector (ZMod p) (n+1)}

def targetStep (x : Block c) (z : ℤ) : Block c := Block.shift x + cast c z

lemma targetStep_eq (x : Block c) (z : ℤ) :
    targetStep x z = x*Block.root c + (z : Block c) := by
  rw [targetStep,Block.mul_root,cast_eq]

def targetTime (n : ℕ) := 32*(n+1)+8
def targetLive (n : ℕ) := 16*(n+1)+8

def collect (c : Vector (ZMod p) (n+1)) (paid : ℕ → Run ℤ) (k : ℕ) : Run (Block c) :=
  (stream targetStep (targetTime n) (targetLive n) paid k 0).frame
    (targetTime n) (targetLive n)

lemma collect_bound {paid : ℕ → Run ℤ} {plain : ℕ → ℤ}
    (c : Vector (ZMod p) (n+1))
    (budget : ∀ i < k, Fits (paid i) (plain i) t s) :
    Fits (collect c paid k) (Transfer.horner (Block.root c) plain k 0)
      (targetTime n + (k*(t+targetTime n)+1)) (targetLive n + (s+targetLive n+1)) :=
  (stream_bound _ _ _ targetStep_eq budget).frame _ _

theorem evaluate_bound {paid : ℕ → Run ℤ} (c : Vector (ZMod p) (n+1))
    (a : Entry.Values cut b)
    (budget : ∀ i ≤ b, Fits (paid i) (Entry.integer p a i) t s) :
    Fits (collect c paid (b+1)) (Entry.evaluate p (Block.root c) a)
      (targetTime n + ((b+1)*(t+targetTime n)+1)) (targetLive n + (s+targetLive n+1)) := by
  refine (collect_bound (plain:=Entry.integer p a) (k:=b+1) c
    (fun i hi => budget i (by omega))).result ?_
  rw [Transfer.horner_eq,zero_mul,zero_add]
  rfl

def source (e : Entry cut b) (z : e.F) (x : Block c) : Run e.F :=
  stream (fun y a => y*z+(a:e.F)) 8 8 (fun i => .atom (entry x i) 4 4) (n+1) 0

omit hp in
theorem source_bound (e : Entry cut b) (z : e.F) (x : Block c) :
    Fits (source e z x) (e.reduction z (write x)) ((n+1)*12+1) 13 := by
  refine (stream_bound (α:=z) (plain:=entry x) (step:=fun y a => y*z+(a:e.F))
    (paid:=fun i => .atom (entry x i) 4 4) 8 8 0 (fun _ _ => rfl)
    (k:=n+1) (fun i _ => Fits.atom _ 4 4)).result ?_
  rw [Transfer.horner_eq,zero_mul,zero_add]
  change _ = Polynomial.eval₂ _ _ _
  simp only [write,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Int.coe_castRingHom]

end ECDLP.GroupReduction.PolynomialField
