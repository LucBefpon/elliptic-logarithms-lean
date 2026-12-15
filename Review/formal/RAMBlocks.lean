import Review.formal.RAMDigits

/-!
# Construction of the full factor list from the radix and the order

The state with k processed positions represents the k leading digits
with their trailing powers of the radix already attached.
-/
namespace ECDLP.RAM.MarkerProgram
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
open ECDLP.Tate.Uniform
open MathProofs.EllipticThreshold.ThetaMarker
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {r : β → Data} {l m : ι → List α}
variable {d n D j : ι → ℕ}

open ECDLP.Marker
variable {T : ι → Tree} {a : ι → List Factor}
variable {base : ι → Factor} {u : ι → List (List Factor)}

def stage (b : Factor) (n j k : ℕ) :=
  (blocks b k (n / b.m^j)).map (· ++ List.replicate j b)

theorem stage_next (b : Factor) (n j k : ℕ) : stage b n j (k+1) =
    addDigit b j (n/b.m^j%b.m) (stage b n (j+1) k) := by
  simp only [stage,blocks,List.map_append,List.map_map,Function.comp_def,
    List.append_assoc,List.cons_append,List.nil_append,addDigit,Nat.div_div_eq_div_mul,
    pow_succ,List.replicate_succ]

theorem stage_size {b : Factor} (p : 0 < b.m) {j k d : ℕ} (v : k+j ≤ d) (n : ℕ) :
    (enc leaf (stage b n j k)).size ≤ listLimit (2*d) (leafLimit d (b.m^d) b.m) := by
  apply chainSize
  · rw [stage,List.length_map]
    exact (blocks_len b _ _).trans (by omega)
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  obtain ⟨f,t,_,u,r,rfl⟩ := blocks_shape b p _ _ x hx
  rw [List.cons_append,←List.replicate_add]
  apply leafSize
  · rw [weight,weight_replicate]
    exact (Nat.mul_le_mul_right _ u.le).trans (by
      rw [←pow_succ']
      exact Nat.pow_le_pow_right p (by omega))
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact u.le
    rw [(List.mem_replicate.mp hy).2]
  · rw [List.length_cons,List.length_replicate]
    omega

theorem blocksE (b : NatE e (fun i => (base i).m)) (pos : ∀ i, 0 < (base i).m)
    (h : NatE e d) (p : Poly e.s d) (q : NatE e n) :
    Chain e leaf (fun i => blocks (base i) (d i) (n i)) := by
  let z := fun i k => enc leaf (stage (base i) (n i) (d i-k) k)
  have room : ShortStates e d z := by
    refine (poly_pull (listPoly ((Bound.lit _ 2).mul p)
      (leafPoly p (b.pow h p).width b.width)) row).down ?_
    intro t
    have a : col t < d (row t) := col_lt t
    apply stage_size (pos (row t))
    omega
  have seed : Build e (fun i => z i 0) := NatE.lit _ 0
  have step : Build (visit h room) (fun v => z (row v) (col v+1)) := by
    have w := visit_over h room
    let j := fun v : Rows d => d (row v)-(col v+1)
    have u : NatE (visit h room) j := NatE.sub (h.lift w) ((visit_index h room).add (NatE.lit _ 1))
    have a : Poly (visit h room).s j := (w.poly p).down fun _ => Nat.sub_le _ _
    have r : NatE (visit h room) (fun v => (base (row v)).m) := b.lift w
    have y := LeafE.replicate (base:=fun v => base (row v)) r (fun v => pos (row v)) u a
    have x := (NatE.div (q.lift w) (r.pow u a)).mod r
    have s : Chain (visit h room) leaf (fun v =>
        stage (base (row v)) (n (row v)) (d (row v)-col v) (col v)) := visit_state h room
    apply (addDigitE y x s).congr
    intro v
    have t : d (row v)-(col v+1)+1=d (row v)-col v := by
      have := col_lt v
      omega
    unfold z
    rw [stage_next,t]
  exact (Build.fold h p.time z seed room step).congr fun i => by simp [z,stage]

end ECDLP.RAM.MarkerProgram

