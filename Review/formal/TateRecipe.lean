import Review.formal.TateScale

/-!
# Recipes for homogeneous Kummer values

A recipe is an arithmetic formula indexed by its output lattice vector.
The only denominators required by its addition and triple nodes are
units whenever all nonzero signed subsets have invertible denominators.
-/
namespace ECDLP.Tate.Lattice
set_option autoImplicit false
variable {I : Type}

def Small (v : I → Int) := v ≠ 0 ∧ ∀ i, (v i).natAbs ≤ 1

inductive Recipe (I : Type) [DecidableEq I] : (I → Int) → Type
  | zero : Recipe I 0
  | single (i : I) : Recipe I (basis i)
  | pair (i j : I) (h : i≠j) : Recipe I (basis i+basis j)
  | neg {p : I → Int} (x : Recipe I p) : Recipe I (-p)
  | double {p : I → Int} (x : Recipe I p) : Recipe I (p+p)
  | add {p q : I → Int} (x : Recipe I p) (y : Recipe I q) (d : Recipe I (p-q))
      (hd : Small (p-q)) : Recipe I (p+q)
  | triple {p q r : I → Int}
      (x : Recipe I p) (y : Recipe I q) (z : Recipe I r)
      (xy : Recipe I (p+q)) (xz : Recipe I (p+r)) (yz : Recipe I (q+r)) (dm : Recipe I (q-r))
      (h1 : Small (p+(q-r))) (h2 : Small (p-(q-r))) (h3 : Small (p+r))
      (h4 : Small (p-r)) (h5 : Small q) : Recipe I (p+q+r)

end ECDLP.Tate.Lattice
