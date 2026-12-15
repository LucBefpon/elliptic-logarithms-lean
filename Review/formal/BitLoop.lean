import Review.formal.BitIteration

/-!
# Resource preservation for the entire counted loop

A prefix walk extends backwards from a final empty counter. The proof
bounds peak storage by a maximum, independent of the number of iterations.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM
variable {M : ℕ} {c d e : Cmd}

theorem loop_eq (h : Supports c) (x : Data) (u : Run) (n M : ℕ) (s : Pile)
    (q : (num n).length ≤ M) (a : x.size ≤ M)
    (b : (Run.go x c.eval u n).peak ≤ M) :
    let v := Run.go x c.eval u n
    Runs (.loop nonempty (iteration (compile c))) (num n::[]::wire x::wire u.out::s)
      ([]::num n::wire x::wire v.out::s)
      (1+(v.ticks-u.ticks)*budget M) (mass s+(frames c+1)*budget M) := by
  let v := Run.go x c.eval u n
  have step : Runs (.loop nonempty (iteration (compile c))) (state x n n v s)
      ([]::num n::wire x::wire v.out::s) 1 (mass ([]::num n::wire x::wire v.out::s)) := by
    rw [state,Nat.sub_self,num_zero]
    exact Runs.stop (g:=nonempty) (x:=[]) rfl _ _
  have w := walk h x u n n M s q le_rfl b step
  simp only [state,Nat.sub_zero,num_zero] at w
  have z := price M
  have f := wire_len x
  have y := (wire_len v.out).trans (Nat.mul_le_mul_left 2 (v.fits.trans b))
  refine w.weaken le_rfl ?_
  simp only [mass_cons,List.length_nil,Nat.add_mul,one_mul]
  omega

theorem recycle_eq (x y : Data) (n : ℕ) (s : Pile) :
    Fast recycle ([]::num n::wire x::wire y::s) (wire y::s)
      (6*(num n).length+12*x.size+9) := by
  have a := wire_len x
  exact (Fast.finish _ ≫ₛ Fast.erase _ _ ≫ₛ Fast.erase _ _).weaken (by omega)

theorem Supports.collect (p : Supports c) (q : Supports d) (r : Supports e) :
    Supports (.fold c d e) := by
  intro x M room s
  let a := c.eval x
  let n := a.out.num
  let u := d.eval x
  let v := Run.go x e.eval u n
  change a.peak+v.peak+1 ≤ M at room
  have a₁ : a.peak ≤ M := by omega
  have v₁ : v.peak ≤ M := by omega
  have g : u.peak ≤ v.peak ∧ u.ticks ≤ v.ticks := go_le _ _ _ _
  have u₁ := g.1.trans v₁
  have sx := (Eval.input c x).trans a₁
  have ax := a.fits.trans a₁
  have ln : (num n).length ≤ M := (num_size a.out).trans ax
  have run := loop_eq r x u n M s ln sx v₁
  have fin := run ≫ₘ (recycle_eq x v.out n s).space
  have seed := (Fast.copy (wire x) s).space ≫ₘ (q x M u₁ s).under _
  have init := seed.under (num n) ≫ₘ ((Fast.start (wire x::wire u.out::s)).under _).space ≫ₘ fin
  have t := (Fast.copy (wire x) s).space ≫ₘ p x M a₁ (wire x::s) ≫ₘ
    (takeNum_spec a.out _).space ≫ₘ init
  have w := price M
  have y := wire_len x
  change Runs _ _ (wire v.out::s) ((a.ticks+v.ticks+1)*budget M)
    (mass s+(frames c+frames d+frames e+1)*budget M)
  refine t.weaken ?_ ?_
  · simp only [Nat.add_mul,one_mul,Nat.sub_mul]
    have f := Nat.mul_le_mul_right (budget M) g.2
    dsimp only [a,u,v,n] at *
    omega
  · have sy := a.fits
    have su := u.fits
    have sv := v.fits
    have yz := wire_len a.out
    have yu := wire_len u.out
    have yv := wire_len v.out
    simp only [Nat.add_mul,one_mul,mass_cons,List.length_nil]
    dsimp only [a,u,v,n] at *
    omega

end ECDLP.BitStacks

