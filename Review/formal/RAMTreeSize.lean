import Review.formal.RAMTree

/-!
# Size of the encoded marker tree at any intermediate stage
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

def listLimit (k b : ℕ) := k*(b+1)+2
def gateLimit (n D : ℕ) := bits n+bits n+bits D+8
def leafLimit (d n D : ℕ) := bits n+1+listLimit d (gateLimit n D)+1
def treeLimit (d k n D : ℕ) :=
  let m := gateLimit n D
  bits n+1+(k+2+(listLimit k m + listLimit k (listLimit (d+k) m)+1)+1)+1

theorem chainSize {l : List α} {k b : ℕ} (w : l.length ≤ k)
    (h : ∀ z ∈ l, (c z).size ≤ b) : (enc c l).size ≤ listLimit k b := by
  have v : ∀ x ∈ l.map c, x.size ≤ b := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact h _ hz
  exact (pack_bound v).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact w)) _)

theorem gateSize {n D : ℕ} (g : Gate) (p : g.fits n D) :
    (gateData g).size ≤ gateLimit n D := by
  cases g with
  | step x y =>
    have a := bits_monotone p.1
    have b := bits_monotone p.2
    change 2 + (bits x+1+(bits y.m+1)+1)+1 ≤ bits n+bits n+bits D+8
    omega
  | delta x y | left x y | right x y =>
    change x+y ≤ n at p
    have a := bits_monotone (show x ≤ n by omega)
    have b := bits_monotone (show y ≤ n by omega)
    have h : 3+(bits x+1+(bits y+1)+1)+1 ≤ gateLimit n D := by unfold gateLimit;omega
    first
    | exact h
    | exact (Nat.add_le_add_right (Nat.add_le_add_right (show 2 ≤ 3 by decide) _) _).trans h

theorem leafSize {d n D : ℕ} {l : List Factor}
    (w : weight l ≤ n) (s : Small D l) (h : l.length ≤ d) :
    (leaf l).size ≤ leafLimit d n D := by
  have q := chainSize (c:=gateData) ((digits_length l).le.trans h)
    (fun x a => gateSize x (digits_fit _ w s x a))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ (bits_monotone w)) q) 1

structure Within (d k n D : ℕ) (t : Tree) : Prop where
  order : t.order ≤ n
  leaves : t.leaves ≤ k
  factors : t.Bounded D
  depth : t.depthOK d

theorem Within.size {d k n D : ℕ} {t : Tree} (w : Within d k n D t) :
    (treeData t).size ≤ treeLimit d k n D := by
  have b := w.leaves
  have c := count t
  have q : (enc gateData (off t)).size ≤ listLimit k (gateLimit n D) :=
    chainSize (by omega) (fun x hx => gateSize _ (off_fit t w.order x hx))
  have r : (enc (enc gateData) (code t)).size ≤ listLimit k (listLimit (d+k) (gateLimit n D)) := by
    refine chainSize (by omega) ?_
    intro l hl
    have v := length_bound t w.depth l hl
    exact chainSize (by omega) (fun x a => gateSize _ (code_fit t w.order w.factors l hl x a))
  have z := bits_monotone w.order
  have y : bits t.leaves ≤ k+1 := Nat.succ_le_succ ((Nat.log2_le_self _).trans b)
  simp only [treeData,treeLimit,Data.size_pair,Data.size_n]
  omega

theorem Within.drop {d k n D : ℕ} {a : List Factor} {l : List (List Factor)}
    (h : Within d k n D (assemble a l)) (t : ℕ) : Within d k n D (assemble a (l.drop t)) := by
  induction t generalizing l with
  | zero => simpa using h
  | succ t ih =>
    cases l with
    | nil => exact h
    | cons x l =>
      refine ih (l:=l) ⟨?_,?_,h.factors.2,h.depth.2⟩
      · exact (Nat.le_add_left ..).trans h.order
      · exact (Nat.le_add_left ..).trans h.leaves

variable {s : Scale ι} {k : ι → ℕ}

theorem listPoly (pk : Poly s k) (pn : Poly s n) : Poly s (fun i => listLimit (k i) (n i)) :=
  (pk.mul (pn.add (Bound.lit _ 1))).add (Bound.lit _ 2)

theorem gatePoly (pn : Poly s (fun i => bits (n i))) (pD : Poly s (fun i => bits (D i))) :
    Poly s (fun i => gateLimit (n i) (D i)) :=
  ((pn.add pn).add pD).add (Bound.lit _ 8)

theorem leafPoly (pd : Poly s d) (pn : Poly s (fun i => bits (n i)))
    (pD : Poly s (fun i => bits (D i))) :
    Poly s (fun i => leafLimit (d i) (n i) (D i)) :=
  ((pn.add (Bound.lit _ 1)).add (listPoly pd (gatePoly pn pD))).add (Bound.lit _ 1)

theorem treePoly (pd : Poly s d) (pk : Poly s k) (pn : Poly s (fun i => bits (n i)))
    (pD : Poly s (fun i => bits (D i))) :
    Poly s (fun i => treeLimit (d i) (k i) (n i) (D i)) := by
  let p := gatePoly pn pD
  let x := ((listPoly pk p).add (listPoly pk (listPoly (pd.add pk) p))).add (Bound.lit _ 1)
  exact ((pn.add (Bound.lit _ 1)).add (((pk.add (Bound.lit _ 2)).add x).add
    (Bound.lit _ 1))).add (Bound.lit _ 1)

end ECDLP.RAM.MarkerProgram

