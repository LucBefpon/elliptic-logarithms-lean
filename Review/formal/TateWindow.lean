import Review.formal.TateSeeds

/-!
# Public rank-two evaluation in a four-cell window

The center of the child window is the componentwise floor half of the
parent center. The floor and ceiling halves of every parent cell belong to
the child window. The recursion performs one recursive call, independent
of the number of cells, and a fixed number of arithmetic operations per bit.
-/
namespace ECDLP.Tate.RankTwo
set_option autoImplicit false
open ECDLP.Tate.Lattice
variable {R : Type} [CommRing R]

theorem ext {p q : Index} (a : p 0=q 0) (b : p 1=q 1) : p=q :=
  funext (Fin.forall_fin_two.mpr ⟨a,b⟩)

/-- A window addressed by the four binary offsets. -/
structure Window (R : Type) where
  c00 : Coordinate R
  c01 : Coordinate R
  c10 : Coordinate R
  c11 : Coordinate R

def binary (v : Index) := ∀ i, 0 ≤ v i ∧ v i ≤ 1

namespace Window

def tabulate (f : Index → Coordinate R) : Window R :=
  ⟨f 0,f (basis 1),f (basis 0),f (basis 0 + basis 1)⟩

def read (t : Window R) (d : Index) :=
  if d 0=0 then (if d 1=0 then t.c00 else t.c01)
  else if d 1=0 then t.c10 else t.c11

omit [CommRing R] in
theorem table_read (f : Index → Coordinate R) {d : Index} (b : binary d) :
    (tabulate f).read d=f d := by
  have h := b 0
  have k := b 1
  rw [read]
  split <;> split <;> dsimp only [tabulate] <;>
    apply congrArg f <;> apply ext <;> simp [basis_apply] <;> omega

def Correct (t : Window R) (k : Index → Coordinate R) (c : Index) :=
  ∀ d, binary d → t.read d=k (c+d)
end Window

def floorHalf (v : Index) : Index := fun i => v i / 2

def ceilHalf (v : Index) : Index := fun i => v i - v i / 2

theorem halves (v : Index) : ceilHalf v + floorHalf v = v := by
  funext i
  simp [ceilHalf,floorHalf]

theorem offsets (c : Index) {d : Index} (b : binary d) :
    binary (ceilHalf (c+d)-floorHalf c) ∧ binary (floorHalf (c+d)-floorHalf c) ∧
    binary (ceilHalf (c+d)-floorHalf (c+d)) := by
  refine ⟨?_,?_,?_⟩ <;> intro i <;>
    simp only [Pi.sub_apply,Pi.add_apply,ceilHalf,floorHalf] <;> have := b i <;> omega

variable (C : Cubic R) (s : Seeds (Fin 2) R) (inv : R → R)

def tiny (v : Index) : Coordinate R :=
  if v 0=0 then (if v 1=0 then .zero else s.single 1)
  else if v 1=0 then s.single 0
  else if v 0=v 1 then s.pair 0 1
  else C.addition (s.single 0) (s.single 1) (s.pair 0 1) (inv (s.pair 0 1).e)

def cell (u : Window R) (center v : Index) : Coordinate R :=
  let p := ceilHalf v
  let q := floorHalf v
  let x := u.read (p-center)
  if p-q=0 then C.dbl x
  else
    let y := u.read (q-center)
    let d := tiny C s inv (p-q)
    C.addition x y d (inv d.e)

def make : Nat → Index → Window R
  | 0,c => Window.tabulate (fun d => tiny C s inv (c+d))
  | n+1,c =>
    let t := make n (floorHalf c)
    Window.tabulate (fun d => cell C s inv t (floorHalf c) (c+d))

def fits (n : Nat) (v : Index) := ∀ i, -(2: Int)^n ≤ v i ∧ v i < (2:Int)^n

theorem fits_half {n : Nat} {c : Index} (h : fits (n+1) c) : fits n (floorHalf c) := by
  intro i
  have a := h i
  rw [pow_succ] at a
  simp only [floorHalf]
  omega

variable {C s inv} {k : Index → Coordinate R} (f : Family C k)
  (a : ∀ v, binary v → v ≠ 0 → IsUnit (k v).e)
  (m : Matches s k) (u : ∀ r, IsUnit r → r*inv r=1)
include f a m u

theorem tiny_eq (v : Index) (h : ∀ i, (v i).natAbs≤1) : tiny C s inv v = k v := by
  have e := f.addition (basis 0) (-basis 1)
  rw [f.even,sub_neg_eq_add,←sub_eq_add_neg] at e
  have pos : binary (basis 0+basis 1) := by intro i; fin_cases i <;> simp [basis_apply]
  have sub := C.addition_eq e (u _ (a _ pos (Curve.small_plus 0 1 (by decide)).1))
  have i := h 0
  have j := h 1
  rw [tiny]
  split
  · split
    · rw [show v=0 by exact ext (by assumption) (by assumption),f.zero]
    · rw [m.single]
      by_cases p : v 1=1
      · rw [show v=basis 1 by apply ext <;> simp [basis_apply] <;> omega]
      · rw [show v= -basis 1 by apply ext <;> simp [basis_apply] <;> omega,f.even]
  · split
    · rw [m.single]
      by_cases p : v 0=1
      · rw [show v=basis 0 by apply ext <;> simp [basis_apply] <;> omega]
      · rw [show v= -basis 0 by apply ext <;> simp [basis_apply] <;> omega,f.even]
    · split
      · rw [m.pair _ _ (by decide)]
        by_cases p : v 0=1
        · rw [show v=basis 0+basis 1 by apply ext <;> simp [basis_apply] <;> omega]
        · rw [show v= -(basis 0+basis 1) by apply ext <;> simp [basis_apply] <;> omega,f.even]
      · rw [m.single,m.single,m.pair _ _ (by decide),sub]
        by_cases p : v 0=1
        · rw [show v=basis 0-basis 1 by apply ext <;> simp [basis_apply] <;> omega]
        · rw [show v= -(basis 0-basis 1) by apply ext <;> simp [basis_apply] <;> omega,f.even]

theorem cell_eq {c d : Index} (t : Window R) (b : binary d)
    (e : t.Correct k (floorHalf c)) : cell C s inv t (floorHalf c) (c+d) = k (c+d) := by
  obtain ⟨x,y,z⟩ := offsets c b
  have h : ∀ i, ((ceilHalf (c+d)-floorHalf (c+d)) i).natAbs≤1 := by
    intro i; have := z i; omega
  dsimp only [cell]
  rw [e _ x,add_sub_cancel]
  split
  next same =>
    have q := sub_eq_zero.mp same
    rw [q,←f.double]
    have eq := halves (c+d)
    rw [q] at eq
    rw [eq]
  next ne =>
    rw [e _ y,add_sub_cancel,tiny_eq f a m u _ h]
    rw [C.addition_eq (f.addition _ _) (u _ (a _ z ne)),halves]

theorem make_correct (n : Nat) (c : Index) (h : fits n c) :
    (make C s inv n c).Correct k c := by
  induction n generalizing c with
  | zero =>
    intro d b
    rw [make,Window.table_read _ b]
    apply tiny_eq f a m u
    intro i
    have r := h i
    have t := b i
    rw [pow_zero] at r
    simp only [Pi.add_apply]
    omega
  | succ n ih =>
    intro d b
    rw [make,Window.table_read _ b]
    exact cell_eq f a m u _ b (ih _ (fits_half h))

theorem eval_correct (n : Nat) (v : Index) (h : fits n v) : (make C s inv n v).c00=k v := by
  have e := make_correct f a m u n v h 0 (by intro i; simp)
  rw [add_zero] at e
  exact e

end ECDLP.Tate.RankTwo
