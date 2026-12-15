import Review.formal.Polar

/-!
# Quadraticity on the unbounded lattice
The statement is about signed, unclipped exponents. Passing to their
nonnegative shifts is justified separately, and only on the box.
-/
namespace ECDLP.Laurent
set_option autoImplicit false
open ECDLP.Polar

variable {I D V : Type} [AddCommGroup V]

def Degree (e : V → Word I) := ∀ i, Quad (fun y => e y i)

namespace Degree
variable {e f : V → Word I} {g v w : V → Vec I} {s : V → Slots}

theorem add (a : Degree e) (b : Degree f) : Degree (fun y => e y + f y) :=
  fun i => (a i).add (b i)

theorem base {n z : V → ℤ} {p : V → Vec I} {b : V → I → I → ℤ}
    (hn : Quad n) (hz : Quad z) (hp : ∀ i, Quad (fun y => p y i))
    (hb : ∀ i j, Quad (fun y => b y i j)) : Degree (fun y => word (n y) (z y) (p y) (b y)) := by
  rintro ((_|_)|i|⟨i,j⟩)
  · exact hn
  · exact hz
  · exact hp i
  · exact hb i j

theorem diagonal (a : ∀ i, Aff (fun y => v y i)) (k : ℕ) : Degree (fun y => diag (v y) k) :=
  base (Aff.const _).quad (Aff.const _).quad (fun _ => (Aff.const 0).quad)
    (fun i j => ((a i).mul (a j)).left _)

theorem single (a : ∀ i, Aff (fun y => v y i)) {z : V → ℤ} (b : Aff z) :
    Degree (fun y => half (v y) (z y)) :=
  base b.tri b.quad (fun i => (a i).mul (((b.left 2).sub (Aff.const 1)).left 2))
    (fun _ _ => (Aff.const 0).quad)

theorem product (p : ∀ i, Aff (fun y => g y i)) (a : ∀ i, Aff (fun y => v y i))
    (b : ∀ i, Aff (fun y => w y i)) (t : ∀ i, Aff (fun y => s y i)) :
    Degree (fun y => joined (g y) (v y) (w y) (s y)) :=
  (((diagonal p _).add (diagonal a _)).add (diagonal b _)).add
    (((single a (t 0)).add (single p (t 1))).add ((single b (t 2)).add (single b (t 3))))

theorem multiple (a : ∀ i, Aff (fun y => v y i)) (m : ℕ)
    {n z k : V → ℤ} (hn : Quad n) (hz : Aff z) (hk : Aff k) :
    Degree (fun y => odd (v y) m (n y) (z y) (k y)) := by
  unfold odd shift
  refine ((diagonal a _).add (base (Aff.const _).quad (Aff.const _).quad
    (fun i => ((a i).right _).quad) (fun _ _ => (Aff.const 0).quad))).add ?_
  exact base hn hz.quad (fun i => (a i).mul (hk.left 4)) (fun _ _ => (Aff.const 0).quad)

theorem central (a : ∀ i, Aff (fun y => v y i)) (m e : ℕ) (t : ∀ i, Aff (fun y => s y i)) :
    Degree (fun y => center (v y) m e (s y)) := by
  have l := ((t 0).add (t 1)).add (Aff.const (e:ℤ))
  exact multiple a m l.neg.tri l ((((t 0).sub (t 1)).left ((2*m+1:ℕ):ℤ)).add (t 2))

theorem sides (a : ∀ i, Aff (fun y => v y i)) (m : ℕ) (neg : Bool)
    (t : ∀ i, Aff (fun y => s y i)) : Degree (fun y => side (v y) m neg (s y)) := by
  have r := (t 1).add (Aff.const 1)
  have n := (((t 0).tri.add r.neg.tri).add (r.mul (t 2)))
  have u := (t 0).left ((2*m+1:ℕ):ℤ)
  cases neg
  · exact multiple a m n ((t 0).add r) (u.add (t 2))
  · exact multiple a m n ((t 0).add r) ((u.sub (t 2)).sub (Aff.const 1))

theorem one (g : Vec I) {x : V → ℕ → Vec I} (a : ∀ j i, Aff (fun y => x y j i))
    (z : Marker.Gate) (b : Fin 4) (t : ∀ i, Aff (fun y => s y i)) :
    Degree (fun y => gate g (x y) z b (s y)) := by
  have p (i : I) : Aff (fun _ : V => g i) := Aff.const _
  have pp (i : I) := (p i).add (p i)
  cases z with
  | step i f =>
    by_cases h : b.val < 2
    · simp only [gate,ite_eq_left h]
      exact central (a i) _ _ t
    · simp only [gate,ite_eq_right h]
      exact sides (a i) _ _ t
  | delta i j =>
    exact product (g:=fun _ => g) p (v:=fun y => x y i-x y j+(g+g))
      (fun k => ((a i k).sub (a j k)).add (pp k)) (w:=fun _ => g) p t
  | left i j =>
    exact product (g:=fun _ => g) p (v:=fun y => x y i+(g+g))
      (fun k => (a i k).add (pp k)) (w:=fun y => x y j-g) (fun k => (a j k).sub (p k)) t
  | right i j =>
    exact product (g:=fun _ => g) p (v:=fun y => x y j-(g+g))
      (fun k => (a j k).sub (pp k)) (w:=fun y => x y i+g) (fun k => (a i k).add (p k)) t

end Degree

variable [Fintype D]

def indices (x : ℕ → I → LinearIndex D) (y : Vec D) (j : ℕ) (i : I) := (x j i).eval y

omit [Fintype D] in
theorem coordinate (i : D) : Aff (fun x : Vec D => x i) := by
  intro x y
  simp [diff]

theorem degree_entry (g : Vec I) (x : ℕ → I → LinearIndex D) (a : Gates) (b : Choice a) :
    Degree (entry g (indices x) a b) := by
  intro k
  simp only [entry,Finset.sum_apply]
  refine Quad.sum (fun i _ => Degree.one (s := fun y : Vec (Ax D a) => slots y i)
    g (x:=fun y => indices x (rest y)) ?_ _ _ (fun j => coordinate (Sum.inr (i,j) : Ax D a)) k)
  intro j i
  exact (Aff.const (x j i).base).add (Aff.sum (fun t _ =>
    (coordinate (Sum.inl t : Ax D a)).left ((x j i).coeff t)))

end ECDLP.Laurent
