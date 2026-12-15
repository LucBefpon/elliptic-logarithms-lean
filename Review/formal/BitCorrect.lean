import Review.formal.BitBranch
import Review.formal.BitFinite

/-!
# The whole compiler, with both time and storage guarantees
A fixed finite control and a fixed number of stacks execute each source
program on binary input. Every transition, including loop control and
cleanup, is included in the bound.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM
variable {M : ℕ} {c d e : Cmd}

private theorem atom_bound {F B X Y M A R : ℕ} (s : Pile)
    (p : 8*F+8192*(M+1) ≤ B) (q : X+Y+1 ≤ M) (b : B ≤ R) (a : A ≤ 2*X) :
    F+256*(M+1) ≤ B ∧ A+1+mass s+(F+256*(M+1)) ≤ mass s+R := by omega

theorem atomic (h : ∀ x, ∃ y, c.eval x=Run.atom x y ∧ ∀ M, x.size ≤ M → y.size ≤ M →
    ∀ s : Pile, Fast (compile c) (wire x::s) (wire y::s) (fee (2*M+2)+256*(M+1))) :
    Supports c := by
  intro x M room s
  obtain ⟨y,a,u⟩ := h x
  rw [a] at room ⊢
  simp only [Run.atom] at room ⊢
  have z := price M
  have v := wire_len x
  have b := Nat.le_mul_of_pos_left (budget M) (frames_pos c)
  have l := atom_bound s z room b v
  rw [one_mul]
  exact (u M (by omega) (by omega) s).space.weaken l.1 l.2

theorem supports (c : Cmd) : Supports c := by
  induction c with
  | seq a b h g => exact h.seq g
  | pair a b h g => exact h.pair g
  | branch a b c h g p => exact h.choose g p
  | fold a b c h g p => exact h.collect g p
  | lit n =>
    apply atomic
    intro x
    exact ⟨.n n,rfl,fun _ a b s => (replace_spec x n s).weaken (by omega)⟩
  | arg =>
    apply atomic
    intro x
    exact ⟨x,rfl,fun _ _ _ s => (Fast.skip _).weaken (by omega)⟩
  | first =>
    apply atomic
    intro x
    exact ⟨x.first,rfl,fun _ a _ s => (left_eq x s).weaken (by omega)⟩
  | second =>
    apply atomic
    intro x
    exact ⟨x.second,rfl,fun _ a _ s => (right_eq x s).weaken (by omega)⟩
  | tag =>
    apply atomic
    intro x
    exact ⟨.n x.tag,rfl,fun _ a _ s => (tag_spec x s).weaken (by omega)⟩
  | op o =>
    apply atomic
    intro x
    exact ⟨.n (o.run x.first.num x.second.num),rfl,fun M a b s => applyOp_eq o x M s a b⟩

def physical (c : Cmd) := FiniteControl.machine (compile c)
def runtime (c : Cmd) (x : Data) := (c.eval x).ticks * budget (c.eval x).peak
def workspace (c : Cmd) (x : Data) :=
  frames c * budget (c.eval x).peak + (physical c).k

theorem compiler (c : Cmd) (x : Data) :
    (physical c).Realizes (wire x) (wire (c.eval x).out) (runtime c x) (workspace c x) := by
  have y := FiniteControl.realizes (supports c x _ le_rfl [])
  rw [mass_nil,zero_add] at y
  exact y

variable {ι : Type} {a : Scale ι} {h : ι → ℕ} {σ : Env ι} {z : ι → Data}

theorem polyBudget (b : Poly a h) : Poly a (fun i => budget (h i)) := by
  have r := ((Bound.lit _ 2).mul b).add (Bound.lit _ 2)
  have s := (Bound.lit _ 16384).mul ((r.add (Bound.lit _ 1)).pow 3)
  exact ((Bound.lit _ 8).mul s).add ((Bound.lit _ 8192).mul (b.add (Bound.lit _ 1)))

theorem realize (v : Build σ z) :
    ∃ (T : FiniteControl.Machine) (time space : ι → ℕ),
      Subexp σ.s time ∧ Poly σ.s space ∧
      ∀ i, T.Realizes (wire (σ.arg i)) (wire (z i)) (time i) (space i) := by
  obtain ⟨c,out,time,live⟩ := v
  have b := polyBudget live
  refine ⟨physical c,fun i => runtime c (σ.arg i),fun i => workspace c (σ.arg i),
    time.mul b.time,((Bound.lit _ (frames c)).mul b).add (Bound.lit _ (physical c).k),?_⟩
  intro i
  rw [←out]
  exact compiler c _

end ECDLP.BitStacks

