import Review.formal.PostLayout

/-!
# Moving and writing on the represented tracks
-/
namespace ECDLP.Post
set_option autoImplicit false
open Turing
open ECDLP.BitStacks (Symbol Strip)
open ECDLP.BitStacks.FiniteControl (File single Machine Op cells)
variable {k n i j l m N : ℕ}
variable {f g h : Grid k} {U V : Tape (Letter k)}
variable {Λ : Type} [Inhabited Λ] {M : TM0.Machine (Letter k) Λ}
variable {q r u : Λ} {v : File k}

def Travel (M : TM0.Machine (Letter k) Λ) (N : ℕ)
    (f : Grid k) (i : ℕ) (q : Λ) (g : Grid k) (j : ℕ) (r : Λ) (t : ℕ) : Prop :=
  ∀ U : Tape (Letter k), At f i U → ∃ V : Tape (Letter k), At g j V ∧
    Path M N i ⟨q,U⟩ j ⟨r,V⟩ t

namespace Travel

theorem nil (a : i ≤ N) : Travel M N f i q f i q 0 :=
  fun U h => ⟨U,h,.done a⟩

theorem thenDo (a : Travel M N f i q g j r n) (b : Travel M N g j r h l u m) :
    Travel M N f i q h l u (n+m) := by
  intro U p
  obtain ⟨V,y,o⟩ := a U p
  obtain ⟨W,z,s⟩ := b V y
  exact ⟨W,z,o.add s⟩

theorem grow (a : Travel M N f i q g j r n) (b : n ≤ m) : Travel M N f i q g j r m := by
  intro U p
  obtain ⟨V,y,o⟩ := a U p
  exact ⟨V,y,o.grow b⟩

theorem right (a : i+1 ≤ N) (e : M q (glyph f i) = some (r,.move .right)) :
    Travel M N f i q f (i+1) r 1 := by
  intro U p
  rw [←p.head] at e
  exact ⟨_,p.right,.one (.right e) (by omega) a⟩

theorem left (a : i+1 ≤ N) (e : M q (glyph f (i+1:ℕ)) = some (r,.move .left)) :
    Travel M N f (i+1) q f i r 1 := by
  intro U p
  rw [←p.head] at e
  exact ⟨_,p.left,.one (.left e) a (by omega)⟩

theorem same (a : i ≤ N) (e : M q (glyph f i) = some (r,.write (glyph f i))) :
    Travel M N f i q f i r 1 := by
  intro U p
  rw [←p.head] at e
  have edge := Edge.write (i:=i) (T:=U) e
  rw [Tape.write_self] at edge
  exact ⟨_,p,.one edge a a⟩

theorem put (a : i+1 ≤ N) (e : M q (false,f i) = some (r,.write (false,g i)))
    (off : ∀ j, j ≠ i → g j=f j) :
    Travel M N f (i+1) q g (i+1) r 1 := by
  intro U p
  have b : U.head = (false,f i) := p.head
  have t : M q U.head = some (r,.write (false,g i)) := by rw [b];exact e
  exact ⟨_,p.put off,.one (.write t) a a⟩

end Travel

theorem length_le (v : File k) (a : Fin k) : (v a).length ≤ cells v := by
  unfold cells
  exact (Finset.single_le_sum (f:=fun i => (v i).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)).trans (Nat.le_add_right ..)

theorem inside (v : File k) (a : Fin k) (p : i < (v a).length) :
    ∃ b, body v i a = some b := by
  have u : i < (v a).reverse.length := by rw [List.length_reverse]; exact p
  exact ⟨_,List.getElem?_eq_getElem u⟩

theorem at_end (v : File k) (a : Fin k) : body v (v a).length a = none :=
  List.getElem?_eq_none List.length_reverse.le

theorem last_eq (v : File k) (a : Fin k) : (glyph (body v) (v a).length).2 a = (v a).head? := by
  cases e : v a with
  | nil => rfl
  | cons b t =>
    change body v t.length a = some b
    simp only [body,e,List.reverse_cons]
    rw [List.getElem?_append_right List.length_reverse.le,List.length_reverse,Nat.sub_self]
    rfl

def putFile (v : File k) (a : Fin k) (b : Symbol) := Function.update v a (b::v a)
def popFile (v : File k) (a : Fin k) := Function.update v a (v a).tail

theorem changed {x : Strip} (a : Fin k) (v : File k) (i : ℕ) :
    body (Function.update v a x) i = Function.update (body v i) a x.reverse[i]? := by
  funext j
  by_cases z : j=a <;> simp [body,z]

theorem put_here (a : Fin k) (b : Symbol) (v : File k) :
    body (putFile v a b) (v a).length = Function.update (body v (v a).length) a (some b) := by
  rw [putFile,changed,List.reverse_cons,List.getElem?_append_right List.length_reverse.le,
    List.length_reverse,Nat.sub_self]
  rfl

theorem put_away (a : Fin k) (b : Symbol) (v : File k) (i : ℕ) (p : i ≠ (v a).length) :
    body (putFile v a b) i = body v i := by
  rw [putFile,changed,List.reverse_cons]
  have q : ((v a).reverse++[b])[i]? = body v i a := by
    by_cases u : i < (v a).length
    · exact List.getElem?_append_left (by rwa [List.length_reverse])
    · rw [List.getElem?_eq_none (by simp;omega),body,List.getElem?_eq_none (by simp;omega)]
  rw [q,Function.update_eq_self]

theorem pop_here (a : Fin k) (v : File k) :
    body (popFile v a) (v a).tail.length = Function.update (body v (v a).tail.length) a none := by
  rw [popFile,changed,List.getElem?_eq_none List.length_reverse.le]

theorem pop_away (a : Fin k) (v : File k) (i : ℕ) (p : i ≠ (v a).tail.length) :
    body (popFile v a) i = body v i := by
  rw [popFile,changed]
  have q : (v a).tail.reverse[i]? = body v i a := by
    unfold body
    cases e : v a with
    | nil => rfl
    | cons b t =>
      rw [e,List.tail_cons] at p
      rw [List.tail_cons,List.reverse_cons]
      by_cases u : i<t.length
      · exact (List.getElem?_append_left (by rwa [List.length_reverse])).symm
      · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]
  rw [q,Function.update_eq_self]

end ECDLP.Post

