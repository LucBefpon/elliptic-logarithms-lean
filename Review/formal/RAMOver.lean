import Review.formal.RAMBuild

/-!
# Uniform subcalls in enlarged contexts

An enlarged context preserves the input length parameter and admits one
fixed program recovering the outer argument. Restriction, adjoining a
register, and nesting enlarged contexts all preserve these conditions.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth
variable {ι κ μ : Type}

structure Over (e : Env ι) (f : Env κ) (r : κ → ι) : Prop where
  scale : f.s = scaleAt e.s r
  arg : Build f (fun j => e.arg (r j))

variable {e : Env ι} {f : Env κ} {g : Env μ} {r : κ → ι} {s : μ → κ}
    {x : ι → Data} {n : ι → ℕ}

theorem Build.lift (h : Build e x) (w : Over e f r) :
    Build f (fun j => x (r j)) := by
  have d : w.arg.outputEnv = e.pull r := by
    unfold Build.outputEnv Env.pull
    simp only [w.scale]
  exact w.arg.comp (d.symm ▸ h.pull r)

namespace Over

theorem refl (e : Env ι) : Over e e id := ⟨rfl,Build.arg _⟩

theorem pull (e : Env ι) (r : κ → ι) : Over e (e.pull r) r :=
  ⟨rfl,Build.arg _⟩

theorem push (e : Env ι) (x : ι → Data) (h : Poly e.s (fun i => (x i).size)) :
    Over e (e.push x h) id :=
  ⟨rfl,(Build.arg (e.push x h)).fst⟩

theorem extend (e : Env ι) (r : κ → ι) (x : κ → Data)
    (h : Poly (e.pull r).s (fun i => (x i).size)) :
    Over e ((e.pull r).push x h) r :=
  ⟨rfl,(Build.arg ((e.pull r).push x h)).fst⟩

theorem restrict (e : Env ι) (p : ι → Prop) :
    Over e (e.pull (Subtype.val : {i // p i} → ι)) Subtype.val := pull _ _

theorem trans (v : Over e f r) (w : Over f g s) :
    Over e g (fun j => r (s j)) :=
  ⟨by rw [w.scale,v.scale]; rfl,v.arg.lift w⟩

theorem bits (v : Over e f r) (j : κ) : f.s.bits j = e.s.bits (r j) := by
  rw [v.scale]
  rfl

theorem poly (v : Over e f r) (h : Poly e.s n) :
    Poly f.s (fun j => n (r j)) := by
  rw [v.scale]
  exact poly_pull h r

theorem subexp (v : Over e f r) (h : Subexp e.s n) :
    Subexp f.s (fun j => n (r j)) := by
  rw [v.scale]
  exact subexp_pull h r

theorem smallDim (v : Over e f r) (h : SmallDim e.s n) :
    SmallDim f.s (fun j => n (r j)) := by
  obtain ⟨k,u⟩ := h
  exact ⟨k,fun j => by rw [v.scale]; exact u _⟩

end Over
end ECDLP.RAM
