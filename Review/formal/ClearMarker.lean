import Review.formal.ClearScale
import Review.formal.GroupTateSize

/-!
# Common denominator of the entire marked sum

The exponent of the common scale depends on bounds alone, including the
number of digits. The number of candidates never enters this exponent.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open ECDLP.Tate ECDLP.GroupReduction.RadixBox MathProofs.EllipticThreshold.ThetaMarker

variable {A R I : Type} [CommRing R] {X : A → R}
namespace Scale
variable (s : Scale X) {n : ℕ}

theorem prod {J : Type} (f : J → R) (l : List J) (h : ∀ j ∈ l, s.Stored n (f j)) :
    s.Stored (n+l.length) ((l.map f).prod) := by
  induction l with
  | nil =>
    rw [List.map_nil,List.prod_nil]
    exact (s.budget.one (n := n)).down
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.add_succ]
    exact s.mul (s.up (h j (List.mem_cons_self ..)) (Nat.le_add_right _ _))
      (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))

theorem sum {J : Type} (f : J → R) (l : List J) (h : ∀ j ∈ l, s.Stored n (f j)) :
    s.Stored (n+l.length) ((l.map f).sum) := by
  induction l with
  | nil =>
    rw [List.map_nil,List.sum_nil]
    exact (s.budget.zero (n := n)).down
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_succ]
    exact s.add (s.up (h j (List.mem_cons_self ..)) (Nat.le_add_right _ _))
      (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))

end Scale

def read {G : Type} [AddCommGroup G] (k : G → Coordinate R)
    (C : Tate.Cubic R) (g : G) (x : ℕ → G) : Marker.Gate → R
  | .step j f => Reads.O k C (x j) (f.m/2)
  | .delta i j => Reads.delta k g (x i) (x j)
  | .left i j => Reads.left k g (x i) (x j)
  | .right i j => Reads.right k g (x i) (x j)

def product (f : Marker.Gate → R) (u : List Marker.Gate) := (u.map f).prod

def total (f : Marker.Gate → R) (T : Tree) := ((Marker.code T).map (product f)).sum

theorem field_eq {K G : Type} [Field K] [AddCommGroup G] (k : G → Coordinate K)
    (C : Tate.Cubic K) (g : G) (x : ℕ → G) (T : Tree) :
    total (read k C g x) T = (Reads.coded k C g x).poly (Marker.code T) := by
  have h : read k C g x = (Reads.coded k C g x).read := by funext z; cases z <;> rfl
  rw [h]
  rfl

def Fits (k : ℕ) (g : I → ℤ) (x : ℕ → I → ℤ) (z : Marker.Gate) :=
  ∀ v ∈ arguments g x z, ∀ i, (v i).natAbs ≤ 2^k

variable [DecidableEq I] [Fintype I]
namespace Model
variable (M : Model I R) (pick : Lattice.Picker I)

def gate (g : I → ℤ) (x : ℕ → I → ℤ) := read M.k (Curve.cubic M.W) g x

def gateCost (I : Type) [Fintype I] (k l : ℕ) := cost I k+9*l+3

variable {g : I → ℤ} {x : ℕ → I → ℤ} {n D k l : ℕ}

theorem stored_gate (z : Marker.Gate) (ok : z.fits n D) (hd : D < 2^l)
    (h : Fits k g x z) :
    (M.scale pick).Stored (gateCost I k l) (M.gate g x z) := by
  let s := M.scale pick
  let B := s.budget
  let p : ∀ y, y ∈ arguments g x z → B.Pair (cost I k) (M.k y) :=
    fun y hy => M.index pick k _ (h y hy)
  unfold gateCost gate
  cases z with
  | step j f =>
    have lim : f.m ≤ D := ok.2
    let u := (M.scaled pick).coefs.up (show 8 ≤ cost I k by unfold cost; omega)
    let a := p (x j+x j) (by simp [arguments])
    exact s.up (u.odd a l (f.m/2) (by omega)).down (by omega)
  | delta i j | left i j | right i j =>
    simp only [arguments] at p
    let a := p _ (.head _)
    let b := p _ (.tail _ (.head _))
    let c := p _ (.tail _ (.tail _ (.head _)))
    first
    | exact s.up (B.times (a.det b) c.e).down (by omega)
    | exact s.up (B.times (B.neg (a.det b)) c.e).down (by omega)

def bill (I : Type) [Fintype I] (k l d : ℕ) := gateCost I k l+3*d+2*d

theorem cleared {T : Tree} {d : ℕ} (ok : T.Bounded D) (hd : D < 2^l)
    (dep : T.depthOK d) (short : T.leaves ≤ 2*d)
    (h : ∀ u ∈ Marker.code T, ∀ z ∈ u, Fits k g x z) :
    let n := bill I k l d
    let s := M.scale pick
    Height M.env (20*Fintype.card I+55+2*n)
      (s.w^(2^n)*total (M.gate g x) T) := by
  let s := M.scale pick
  have hmon (u) (hu : u ∈ Marker.code T) :
      s.Stored (gateCost I k l+3*d) (product (M.gate g x) u) := by
    have len := Marker.length_bound T dep u hu
    exact s.up (s.prod _ _ (fun z hz =>
      M.stored_gate pick z (Marker.code_fit T le_rfl ok u hu z hz) hd (h u hu z hz))) (by omega)
  have small := (Marker.count T).1
  have bound : s.Stored (bill I k l d) (total (M.gate g x) T) :=
    s.up (s.sum _ _ hmon) (by unfold bill; omega)
  change Height M.env (20*Fintype.card I+55+2*bill I k l d) _
  rw [show 20*Fintype.card I+55=s.limit+1 by rw [show s.limit=_ from M.limit_eq pick]]
  exact bound

end Model
end ECDLP.Clear
