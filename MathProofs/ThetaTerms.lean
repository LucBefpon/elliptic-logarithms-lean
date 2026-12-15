import MathProofs.ThetaTree

/-! Standalone selection of the finite combinatorics from the supplied snapshot. -/
namespace MathProofs.EllipticThreshold.ThetaMarker

inductive Symbol where
  | a (i : Int)
  | b (i : Int)
  | reg (f : Factor) (j : Nat)

def leafTerm : List Factor → List Symbol
  | [] => []
  | f::fs => .reg f (weight fs) :: leafTerm fs

theorem leafTerm_length (fs : List Factor) : (leafTerm fs).length=fs.length := by
  induction fs with
  | nil => rfl
  | cons f l ih => rw [leafTerm,List.length_cons,List.length_cons,ih]

namespace Tree

def factors : Tree → List Symbol
  | .leaf _ => []
  | .join l r => .b ((l.order:Int)-(r.order:Int)) :: (l.factors++r.factors)

def first (l r : Tree) : List Symbol :=
  .b l.order :: .a (-(r.order:Int)) :: .a (-(r.order:Int)) :: r.factors

def second (l r : Tree) : List Symbol :=
  .b (-(r.order:Int)) :: .a l.order :: .a l.order :: l.factors

def terms : Tree → List (List Symbol)
  | .leaf fs => [leafTerm fs]
  | .join l r => (l.terms.map (l.first r ++ ·)) ++ (r.terms.map (l.second r ++ ·))

def leaves : Tree → Nat
  | .leaf _ => 1
  | .join l r => l.leaves+r.leaves

def depthOK (d : Nat) : Tree → Prop
  | .leaf fs => fs.length≤d
  | .join l r => l.depthOK d ∧ r.depthOK d

theorem term_count (t : Tree) : t.terms.length = t.leaves := by
  induction t with
  | leaf fs => rfl
  | join l r il ir => rw [terms,List.length_append,List.length_map,List.length_map,il,ir,leaves]

theorem factor_count (t : Tree) : t.factors.length+1=t.leaves := by
  induction t with
  | leaf fs => rfl
  | join l r il ir =>
    rw [factors,leaves,List.length_cons,List.length_append];omega

theorem term_size {d : Nat} (t : Tree) (ok : t.depthOK d) (z : List Symbol)
    (hz : z∈t.terms) : z.length+3 ≤ d+3*t.leaves := by
  induction t generalizing z with
  | leaf fs =>
    rw [terms,List.mem_singleton] at hz
    rw [hz,leafTerm_length,leaves]
    change fs.length≤d at ok
    omega
  | join l r il ir =>
    rw [terms,List.mem_append] at hz
    rw [leaves]
    rcases hz with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      rw [List.length_append,first,List.length_cons,List.length_cons,List.length_cons]
      have := il ok.1 y hy
      have := r.factor_count
      omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      rw [List.length_append,second,List.length_cons,List.length_cons,List.length_cons]
      have := ir ok.2 y hy
      have := l.factor_count
      omega

end Tree

end MathProofs.EllipticThreshold.ThetaMarker
