import Review.formal.RAMBlocks
import Review.formal.GroupTateInput

/-!
# A uniform constructor of the homogeneous marker expansion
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

theorem radixE (b : NatE e (fun i => (base i).m)) (pos : ∀ i, 0 < (base i).m)
    (h : NatE e d) (p : Poly e.s d) (q : NatE e n) (lo : ∀ i, 0 < n i)
    (hi : ∀ i, n i < (base i).m^(d i)) : TreeE e (fun i => radix (base i) (d i) (n i)) := by
  have g (i) : ∃ x t, blocks (base i) (d i) (n i) = x::t := by
    have v := blocks_size (base i) (pos i) _ _ (hi i)
    cases y : blocks (base i) (d i) (n i) with
    | nil =>
      rw [y] at v
      exact False.elim ((lo i).ne (show 0 = n i from v))
    | cons a t => exact ⟨a,t,rfl⟩
  choose x t w using g
  have eq (i) : radix (base i) (d i) (n i) = assemble (x i) (t i) := by rw [radix,w]
  have y : Build e (fun i => .pair (leaf (x i)) (enc leaf (t i))) :=
    (blocksE (base:=base) b pos h p q).congr fun i => by dsimp only; rw [w]; rfl
  have s : Chain e leaf t := y.snd
  have head : LeafE e x := y.fst
  have bound (i) : Within (d i) (2*d i) (n i) (base i).m (assemble (x i) (t i)) := by
    rw [←eq]
    obtain ⟨a,c,f,z,_⟩ := radix_spec (base i) (pos i) _ _ (lo i) (hi i)
    exact ⟨a.le,(Tree.term_count _).symm.le.trans z,c,f⟩
  have len := s.length ((NatE.lit _ 2).mul h) ((Bound.lit _ 2).mul p) (fun i => by
    have m := blocks_len (base i) (d i) (n i)
    rw [w,List.length_cons] at m
    omega)
  have z : TreeE e (fun i => assemble (x i) (t i)) := by
    apply s.descend len (fun i l => treeData (assemble (x i) l)) head.start
    · refine (poly_pull (treePoly p ((Bound.lit _ 2).mul p) q.width b.width) row).down ?_
      intro v
      exact ((bound v.1).drop _).size
    · intro κ f ρ v a l u r
      exact TreeE.join (T:=fun i => assemble (x (ρ i)) (l i)) (a:=a) r u
  exact z.congr fun i => by dsimp only; rw [eq]

open ECDLP.GroupReduction ECDLP.GroupReduction.RadixBox
variable {b p : ι → ℕ}

theorem treeE (h : NatE e (fun i => dim (b i))) (pd : SmallDim e.s (fun i => dim (b i)))
    (q : NatE e n) (u : NatE e D) (a : ∀ i, RadixData (b i) (p i) (n i) (D i)) :
    TreeE e (fun i => tree (b i) (n i) (D i)) := by
  have odd (i) := Nat.odd_iff.mp (a i).odd
  apply (radixE (base:=fun i => factor (D i) (odd i)) u
    (fun i => (Nat.two_pow_pos _).trans (a i).lower) h pd.poly q
    (fun i => (a i).positive) (fun i => (a i).size.trans_lt (a i).room)).congr
  intro i
  dsimp only
  rw [tree,dite_eq_left (odd i)]

theorem TreeE.lookup (t : TreeE e T) (h : NatE e d) (pd : SmallDim e.s d)
    (bound : ∀ i l, l ∈ code (T i) → l.length ≤ 3*d i) (w : Over e f ρ)
    (a : ∀ j, Fin (code (T (ρ j))).length) (u : NatE f (fun j => (a j).val)) :
    GatesE f (fun j => (code (T (ρ j))).get (a j)) := by
  have y : Chain f gateData (fun j => (code (T (ρ j))).get (a j)) :=
    (t.rows.vec.lift w).get a u
  have v (j) := bound (ρ j) _ (List.get_mem _ (a j))
  exact ⟨y.length ((NatE.lit _ 3).mul (h.lift w)) (w.poly (pd.scale 3).poly) v,
    (w.smallDim (pd.scale 3)).down v,y.vec⟩

end ECDLP.RAM.MarkerProgram

