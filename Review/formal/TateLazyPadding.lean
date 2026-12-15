import Review.formal.TateLazyTab

/-!
# Erasing depth padding after specialization
Every terminal arithmetic expression may use its actual depth, even
when reached near the root of a much deeper traversal.
-/
namespace ECDLP.Tate.Schedule.Lazy
set_option autoImplicit false
open ECDLP.Tate.Lattice Clear
variable {I K : Type} [DecidableEq I] [CommRing K] (E : Key I → K)
    {v p q r : I → Int} {k l : Nat}

def actual (t : Recipe I v) (k : Nat) (h : t.depth≤k) : Four K :=
  leaf E (k:=k) ⟨t,h⟩

def child (u : Four K) : (Stream.budget K).Pair 8 (⟨0,0⟩:Coordinate PUnit) :=
  ⟨u.1,u.2⟩

def square (u : Four K) : Four K :=
  collect ((Stream.ready E).coefs.dbl (child u))

def plus (u v w : Four K) : Four K :=
  collect ((Stream.ready E).coefs.addition (x:=0) (child u) (child v) (child w) w.1.swap)

theorem collect_cast {n : Nat} {p q : Coordinate PUnit} (e : p=q)
    (u : (Stream.budget K).Pair n p) : collect (u.cast e)=collect u := rfl

theorem collect_up {n m : Nat} {p : Coordinate PUnit}
    (u : (Stream.budget K).Pair n p) (e : n≤m) : collect (u.up e)=collect u := rfl

theorem plus_eq {n : Nat} {p q r : Coordinate PUnit}
    (a : (Stream.budget K).Pair n p) (b : (Stream.budget K).Pair n q)
    (c : (Stream.budget K).Pair n r) (h : 8≤n) (x : PUnit) :
    collect (((Stream.ready E).coefs.up h).addition (x:=x) a b c c.e.swap)=
      plus E (collect a) (collect b) (collect c) := by
  simp -index only [collect,plus,child,Clear.Budget.Coefs.addition,Clear.Budget.Coefs.mixed,
    Clear.Budget.Coefs.up,Clear.Budget.Pair.det,Clear.Budget.times,Clear.Budget.minus,
    Clear.Budget.sub,Clear.Budget.sq,Clear.Budget.two,Stream.budget]

theorem actual_double (a : Recipe I p) (h : a.double.depth≤k) (g : a.depth≤k-1) :
    actual E a.double k h = square E (actual E a (k-1) g) := by
  unfold actual leaf
  dsimp only
  rw [Clear.Budget.ReadyAt.recipe]
  rfl

theorem actual_plus (a : Recipe I p) (b : Recipe I q) (c : Recipe I (p-q))
    (s : Lattice.Small (p-q)) (h : (a.add b c s).depth≤k)
    (g : a.depth≤k-1) (i : b.depth≤k-1) (j : c.depth≤k-1) :
    actual E (a.add b c s) k h =
      plus E (actual E a (k-1) g) (actual E b (k-1) i) (actual E c (k-1) j) := by
  unfold actual leaf
  dsimp only
  rw [Clear.Budget.ReadyAt.recipe,collect_cast,collect_up]
  exact plus_eq E _ _ _ _ _

theorem actual_join (a : Recipe I p) (b : Recipe I q) (c : Recipe I r)
    (d : Recipe I (p+q)) (e : Recipe I (p+r)) (f : Recipe I (q+r)) (m : Recipe I (q-r))
    (h₁ : Lattice.Small (p+(q-r))) (h₂ : Lattice.Small (p-(q-r)))
    (h₃ : Lattice.Small (p+r)) (h₄ : Lattice.Small (p-r)) (h₅ : Lattice.Small q)
    (h : (a.triple b c d e f m h₁ h₂ h₃ h₄ h₅).depth≤k)
    (i : a.depth≤k-1) (j : b.depth≤k-1) (g : c.depth≤k-1)
    (u : d.depth≤k-1) (w : e.depth≤k-1) (x : f.depth≤k-1) (y : m.depth≤k-1) :
    actual E (a.triple b c d e f m h₁ h₂ h₃ h₄ h₅) k h =
      combine (actual E a (k-1) i) (actual E b (k-1) j) (actual E c (k-1) g)
        (actual E d (k-1) u) (actual E e (k-1) w) (actual E f (k-1) x)
        (actual E m (k-1) y) := by
  unfold actual leaf
  dsimp only
  rw [Clear.Budget.ReadyAt.recipe]
  rfl

theorem actual_eq (t : Recipe I v) (h : t.depth≤k) (u : t.depth≤l) :
    actual E t k h=actual E t l u := by
  induction t generalizing k l with
  | zero | single | pair =>
    unfold actual leaf
    dsimp only
    rw [Clear.Budget.ReadyAt.recipe,Clear.Budget.ReadyAt.recipe]
    rfl
  | neg a ih =>
    unfold actual leaf
    dsimp only
    rw [Clear.Budget.ReadyAt.recipe,Clear.Budget.ReadyAt.recipe]
    rw [Recipe.depth] at h u
    exact ih (by omega) (by omega)
  | double a ih =>
    rw [Recipe.depth] at h u
    rw [actual_double _ _ _ (by omega), actual_double _ _ _ (by omega), ih _ _]
  | add a b c h₁ x y z =>
    rw [Recipe.depth] at h u
    rw [actual_plus _ _ _ _ _ _ (by omega) (by omega) (by omega),
      actual_plus _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    congr 1
    · exact x _ _
    · exact y _ _
    exact z _ _
  | triple a b c d e f m h₁ h₂ h₃ h₄ h₅ i j r s x y z =>
    rw [Recipe.depth] at h u
    rw [actual_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega),
        actual_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
    congr 1
    · exact i _ _
    · exact j _ _
    · exact r _ _
    · exact s _ _
    · exact x _ _
    · exact y _ _
    exact z _ _

end ECDLP.Tate.Schedule.Lazy
