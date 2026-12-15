import Review.formal.TateRAMCRT
import Review.formal.GroupRAMField

/-!
# Reading and recovering signed coefficients at variable auxiliary primes
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.SignedCRT ECDLP.Clear Finset
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {n b cut k j : ι → ℕ} {m d : ι → ℕ → ℤ} {p : ι → ℤ}
open ECDLP.GroupReduction ECDLP.GroupReduction.PolynomialField
variable {F : ι → Extension} {u : ∀ i, Entry (cut i) (b i)}
    {x : ∀ i, (F i).K} {t : ∀ i, (u i).F} {V : ∀ i, Entry.Values (cut i) (b i)}

abbrev primeOf {h n : ℕ} (v : Entry h n) : Prime := ⟨v.q,v.prime⟩

theorem source {cut b : ι → ℕ} {u : ∀ i, Entry (cut i) (b i)}
    (bank : BankE e F) (h : FieldE e (F:=F) x)
    {v : ∀ i, (u i).F} (z : Elem e (p:=fun i => primeOf (u i)) v) :
    Elem e (p:=fun i => primeOf (u i))
      (fun i => (u i).reduction (v i) (PolynomialField.write (x i))) := by
  refine Elem.congr (z.toPrimeE.sumRange bank.degree bank.length.time
    (fun i j => (entry (x i) j : (u i).F) * v i ^ j) ?_) ?_
  · intro κ f r w j hj lt
    let k := fun i => (⟨j i,lt i⟩ : Fin (F (r i)).degree)
    have c : IntE f (fun i => entry (x (r i)) (j i)) :=
      (IntE.natCast (FieldE.get (FieldE.over h w) k hj)).congr
        (fun i => by rw [entry,dite_eq_left (lt i)])
    have a := z.lift w
    exact (a.toPrimeE.integer c).mul (a.pow hj ((w.subexp bank.length.time).down (fun i => (lt i).le)))
  intro i
  change _ = Polynomial.eval₂ _ _ _
  simp only [PolynomialField.write,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_pow,Polynomial.eval₂_X,Int.coe_castRingHom]

structure SamplesE (e : Env ι) {cut b : ι → ℕ} (V : ∀ i, Entry.Values (cut i) (b i)) : Prop where
  cap : NatE e cut
  len : NatE e b
  time : Subexp e.s (fun i => SignedCRT.span (cut i) (b i))
  get : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ u : ∀ i, Entry (cut (r i)) (b (r i)), PrimeE f (fun i => primeOf (u i)) →
    ∀ z : ∀ i, (u i).F, Elem f (p:=fun i => primeOf (u i)) z →
    Elem f (p:=fun i => primeOf (u i)) (fun i => V (r i) (u i) (z i))

namespace SamplesE
variable (h : SamplesE e V)
include h

theorem lift (w : Over e f r) :
    SamplesE f (cut:=fun i => cut (r i)) (b:=fun i => b (r i)) (fun i => V (r i)) :=
  ⟨h.cap.over w,h.len.over w,w.subexp h.time,fun z => h.get (w.trans z)⟩

theorem integer (v : NatE e k) (pos : ∀ i, 0 < k i) (idx : NatE e j) :
    IntE e (fun i => Entry.integer (k i) (V i) (j i)) := by
  refine fromPrimes (IntE.natCast v) (fun i => by exact_mod_cast pos i) h.cap h.len h.time ?_
  intro κ f r w l hl ok
  let u := fun i => (⟨l i,(ok i).1,(ok i).2.1,(ok i).2.2⟩ : Entry (cut (r i)) (b (r i)))
  have q : PrimeE f (fun i => primeOf (u i)) :=
    ⟨hl,(w.subexp h.time).down (fun i => (ok i).2.1.le)⟩
  have m := q.recover (idx.over w) (fun i => V (r i) (u i))
    (fun t => h.get (w.trans t) _ (q.lift t))
  refine (IntE.natCast m.val).congr ?_
  intro i
  rw [Entry.residueAt,dite_eq_left (ok i)]

end SamplesE
end ECDLP.Tate.Uniform
