import Review.formal.ClearForm

/-!
# Linear operations on the terms of a circuit polynomial
A continuation describes an operation on a monomial. This avoids both a
multivariate polynomial instance and any dependence on the order of
the monomials. This linear extension is a specification only.
-/
namespace ECDLP.Clear.Form
set_option autoImplicit false
variable {A R S : Type} [CommRing R] [CommRing S]

def terms : Form A → (List A → R) → R
  | .var a, h => h [a]
  | .lit k, h => k.val * h []
  | .neg p, h => -terms p h
  | .add p q, h => terms p h + terms q h
  | .mul p q, h => terms p (fun u => terms q (fun v => h (u++v)))

theorem terms_map (p : Form A) (f : R →+* S) (h : List A → R) :
    f (p.terms h) = p.terms (fun u => f (h u)) := by
  induction p generalizing h <;> simp only [terms,map_neg,map_add,map_mul,map_natCast, *]

theorem terms_eval_aux (p : Form A) (X : A → R) (c : R) :
    p.terms (fun u => c * (u.map X).prod) = p.eval X * c := by
  induction p generalizing c with
  | var a => simp [terms,eval,mul_comm]
  | lit k => simp [terms,eval]
  | neg p hp => simp [terms,eval,hp]
  | add p q hp hq => simp [terms,eval,hp,hq,add_mul]
  | mul p q hp hq =>
    rw [terms,eval]
    simp_rw [List.map_append,List.prod_append,←mul_assoc,hq]
    simp_rw [←mul_assoc (q.eval X) c, hp, mul_assoc]

theorem terms_eval (p : Form A) (X : A → R) :
    p.terms (fun u => (u.map X).prod) = p.eval X := by
  simpa using terms_eval_aux p X 1

theorem terms_sum {J : Type} (s : Finset J) (p : Form A) (f : J → R) (h : J → List A → R) :
    p.terms (fun u => ∑ j ∈ s, f j * h j u) = ∑ j ∈ s, f j * p.terms (h j) := by
  induction p generalizing h with
  | var => rfl
  | lit k =>
    simp only [terms,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  | neg p hp => simp only [terms,hp,mul_neg,Finset.sum_neg_distrib]
  | add p q hp hq => simp only [terms,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul p q hp hq =>
    simp only [terms]
    simp_rw [hq (fun j v => h j (_ ++ v))]
    exact hp (fun j u => q.terms (fun v => h j (u ++ v)))

theorem terms_congr (p : Form A) {f g : List A → R}
    (h : ∀ u, u.length ≤ p.mass → f u = g u) : p.terms f = p.terms g := by
  induction p generalizing f g with
  | var => exact h _ (by simp [mass])
  | lit k => rw [terms,terms,h _ (by simp)]
  | neg p hp => exact congrArg Neg.neg (hp h)
  | add p q hp hq =>
    rw [mass] at h
    exact congrArg₂ (·+·) (hp (fun u hu => h u (by omega)))
      (hq (fun v hv => h v (by omega)))
  | mul p q hp hq =>
    rw [mass] at h
    exact hp fun u hu => hq fun v hv => h (u++v) (by simp;omega)

end ECDLP.Clear.Form
