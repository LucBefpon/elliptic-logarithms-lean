import Review.formal.BitLoop

/-!
# Selecting exactly one subprogram from the decoded predicate
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM
variable {M : ℕ} {c d e : Cmd}

def selected (n : ℕ) (d e : Cmd) (x : Data) := if n=0 then e.eval x else d.eval x

theorem pick (q : Supports d) (r : Supports e) (n : ℕ) (x : Data) (M : ℕ)
    (a : (selected n d e x).peak ≤ M) (s : Pile) :
    let z := selected n d e x
    Runs (.test nonempty (.erase ▷ₛ compile d) (.erase ▷ₛ compile e))
      (num n::wire x::s) (wire z.out::s)
      (6*(num n).length+3+z.ticks*budget M+2)
      (max (mass (num n::wire x::s)+(6*(num n).length+3))
        (mass s+(frames d+frames e)*budget M)) := by
  apply Runs.peek
  by_cases u : n=0
  · simp only [selected,ite_eq_left u] at a ⊢
    rw [(empty_num n).mpr u,ite_eq_right (by decide)]
    exact ((Fast.erase _ _).space ≫ₘ r x M a s).weaken le_rfl
      (by rw [Nat.add_mul];omega)
  · simp only [selected,ite_eq_right u] at a ⊢
    rw [ite_eq_left (Bool.eq_true_of_not_eq_false (mt (empty_num n).mp u))]
    exact ((Fast.erase _ _).space ≫ₘ q x M a s).weaken le_rfl
      (by rw [Nat.add_mul];omega)

theorem Supports.choose (p : Supports c) (q : Supports d) (r : Supports e) :
    Supports (.branch c d e) := by
  intro x M room s
  let a := c.eval x
  let z := selected a.out.num d e x
  change a.peak+z.peak+1 ≤ M at room
  have u : a.peak ≤ M := by omega
  have v : z.peak ≤ M := by omega
  have y := pick q r a.out.num x M v s
  have g := (Fast.copy (wire x) s).space ≫ₘ p x M u (wire x::s) ≫ₘ
    (takeNum_spec a.out _).space ≫ₘ y
  have l := wire_len x
  have m := wire_len a.out
  have t := num_size a.out
  have b := price M
  have ax : x.size ≤ a.peak := Eval.input c x
  have out := a.fits
  change Runs _ _ (wire z.out::s) ((a.ticks+z.ticks+1)*budget M)
    (mass s+(frames c+frames d+frames e+1)*budget M)
  refine g.weaken ?_ ?_
  · simp only [Nat.add_mul,one_mul]
    dsimp only [z,a] at *
    omega
  · simp only [mass_cons,Nat.add_mul,one_mul]
    omega

theorem Supports.seq (p : Supports c) (q : Supports d) : Supports (.seq c d) := by
  intro x M room s
  simp only [Cmd.eval,Run.thenDo,compile,frames] at room ⊢
  have z := price M
  refine (p x M (by omega) s ≫ₘ q _ M (by omega) s).weaken ?_ ?_ <;>
    simp only [Nat.add_mul,one_mul] <;> omega

theorem Supports.pair (p : Supports c) (q : Supports d) : Supports (.pair c d) := by
  intro x M room s
  simp only [Cmd.eval,Run.pair,compile,frames] at room ⊢
  have a := (c.eval x).fits
  have b := wire_len x
  have r := wire_len (c.eval x).out
  have z := price M
  have h := (Fast.copy (wire x) s).space ≫ₘ p x M (by omega) (wire x::s) ≫ₘ
    (q x M (by omega) s).under _ ≫ₘ (merge_eq _ _ _).space
  refine h.weaken ?_ ?_
  · simp only [Nat.add_mul,one_mul]
    omega
  · have f := (d.eval x).fits
    have g := wire_len (d.eval x).out
    simp only [mass_cons,Nat.add_mul,one_mul]
    omega

end ECDLP.BitStacks

