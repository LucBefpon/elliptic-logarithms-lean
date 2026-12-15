import Review.formal.BitCorrect

/-!
# Reading the serialization from left to right
Physical tracks store stacks from bottom to top. Two explicitly charged
reversals allow the same left-to-right binary input and output convention.
-/
namespace ECDLP.BitStacks
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine
open ECDLP.Parameters ECDLP.Gauss.Growth
variable {p q r : Prog} {s t u : Pile} {x y z : Strip} {a b : Symbol}
variable {i j k l m n : ℕ} {g : Option Symbol → Bool} {f : Option Symbol → Prog}
open ECDLP.RAM
variable {M : ℕ} {c d e : Cmd}


def orient (p : Prog) := Prog.rev ▷ₛ p ▷ₛ .rev

theorem Runs.reverse_io (h : Runs p [x] [y] i m) :
    Runs (orient p) [x.reverse] [y.reverse] (i+12*m+2) (7*m) := by
  have u : x.length+1 ≤ m ∧ y.length+1 ≤ m := by
    obtain ⟨_,_,v,_,bound⟩ := h
    obtain ⟨a,b,_⟩ := v.sizes
    simp only [mass_cons,mass_nil] at a b
    omega
  have v := (Fast.rev x.reverse []).space
  rw [List.reverse_reverse] at v
  apply (v ≫ₘ h ≫ₘ (Fast.rev y []).space).weaken
  · rw [List.length_reverse]
    omega
  · simp only [mass_cons,mass_nil,List.length_reverse]
    omega

variable {ι : Type} {σ : Env ι} {z : ι → Data}

theorem oriented (v : Build σ z) :
    ∃ (T : FiniteControl.Machine) (time space : ι → ℕ),
      Subexp σ.s time ∧ Poly σ.s space ∧
      ∀ i, T.Realizes (wire (σ.arg i)).reverse (wire (z i)).reverse (time i) (space i) := by
  obtain ⟨c,out,time,live⟩ := v
  have b := polyBudget live
  have g := (Bound.lit _ (frames c)).mul b
  let T := FiniteControl.machine (orient (compile c))
  refine ⟨T,_,_,((time.mul b.time).add (Poly.time ((Bound.lit _ 12).mul g))).add (Bound.lit _ 2),
    ((Bound.lit _ 7).mul g).add (Bound.lit _ T.k),?_⟩
  intro i
  rw [←out]
  have u := supports c (σ.arg i) _ le_rfl []
  rw [mass_nil,zero_add] at u
  exact FiniteControl.realizes u.reverse_io


end ECDLP.BitStacks

