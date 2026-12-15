import Review.formal.MarkerTree

/-!
Expanding the homogeneous addition tree requires only one product per
digit summand. Each gate will give a bounded number of homogeneous
abscissas or one odd homogeneous multiplication quotient.
-/

namespace ECDLP.Marker
open MathProofs.EllipticThreshold.ThetaMarker

inductive Gate
  | step (j : ℕ) (f : Factor)
  | delta (i j : ℕ)
  | left (i j : ℕ)
  | right (i j : ℕ)

def Gate.fits (n D : ℕ) : Gate → Prop
  | .step j f => j ≤ n ∧ f.m ≤ D
  | .delta i j | .left i j | .right i j => i+j ≤ n

def digits : List Factor → List Gate
  | [] => []
  | f :: l => .step (weight l) f :: digits l

def off : Tree → List Gate
  | .leaf _ => []
  | .join a b => .delta a.order b.order :: (off a ++ off b)

def code : Tree → List (List Gate)
  | .leaf l => [digits l]
  | .join a b =>
    ((code a).map ((.left a.order b.order :: off b) ++ ·)) ++
    ((code b).map ((.right a.order b.order :: off a) ++ ·))

variable {K : Type} [Field K] (t : Marker K)

def read : Gate → K
  | .step j f => t.step j (f.m/2)
  | .delta i j => t.delta i j
  | .left i j => t.left i j
  | .right i j => t.right i j

def mon (u : List Gate) : K := (u.map t.read).prod

def poly (us : List (List Gate)) : K := (us.map t.mon).sum

theorem digits_eq (l : List Factor) : t.mon (digits l) = t.leaf l := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [digits,leaf,←ih]; simp [mon,read]

theorem off_eq (T : Tree) : t.mon (off T) = t.denom T := by
  induction T with
  | leaf => rfl
  | join a b ha hb =>
    rw [off,denom,←ha,←hb]
    simp [mon,read,mul_assoc]

theorem expand (u : List Gate) (us : List (List Gate)) :
    t.poly (us.map (u ++ ·)) = t.mon u * t.poly us := by
  induction us with
  | nil => simp [poly]
  | cons v vs ih =>
    simp only [List.map_cons,poly,List.sum_cons] at ih ⊢
    rw [ih,mul_add]
    simp [mon]

theorem code_eq (T : Tree) : t.poly (code T) = t.num T := by
  induction T with
  | leaf l => rw [code,num,←t.digits_eq]; simp [poly]
  | join a b ha hb =>
    have h (x y : List (List Gate)) : t.poly (x++y) = t.poly x + t.poly y := by
      simp [poly]
    rw [code,h,t.expand,t.expand,ha,hb,num,← t.off_eq,← t.off_eq]
    simp [mon,read]

theorem digits_length (l : List Factor) : (digits l).length = l.length := by
  induction l <;> simp_all [digits]

theorem count (T : Tree) : (code T).length = T.leaves ∧ (off T).length+1 = T.leaves := by
  induction T with
  | leaf => simp [Tree.leaves,code,off]
  | join a b ha hb =>
    simp only [Tree.leaves,code,off,List.length_map,List.length_append,List.length_cons]
    omega

theorem length_bound (T : Tree) {d : ℕ} (h : T.depthOK d) :
    ∀ u ∈ code T, u.length + 1 ≤ d + T.leaves := by
  induction T with
  | leaf l =>
    intro u hu
    rw [code,List.mem_singleton] at hu
    rw [hu,digits_length,Tree.leaves]
    exact Nat.succ_le_succ h
  | join a b l r =>
    intro u hu
    rw [Tree.leaves]
    rw [code,List.mem_append] at hu
    rcases hu with hu|hu
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [List.length_append,List.length_cons]
      have := l h.1 _ hv
      have := count b
      omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [List.length_append,List.length_cons]
      have := r h.2 _ hv
      have := count a
      omega

theorem digits_fit (l : List Factor) {n D : ℕ} (le : weight l ≤ n) (small : Small D l) :
    ∀ z ∈ digits l, z.fits n D := by
  induction l with
  | nil => simp [digits]
  | cons f l ih =>
    rw [weight] at le
    have hf := factor_odd f
    have v : weight l ≤ n :=
      (Nat.le_mul_of_pos_left _ (show 0 < f.m by omega)).trans le
    intro z hz
    rw [digits,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact ⟨v,small f (by simp)⟩
    · exact ih v (fun x hx => small x (List.mem_cons_of_mem _ hx)) z hz

theorem off_fit (T : Tree) {n D : ℕ} (le : T.order ≤ n) :
    ∀ z ∈ off T, z.fits n D := by
  induction T with
  | leaf => simp [off]
  | join a b ha hb =>
    rw [Tree.order] at le
    intro z hz
    rw [off,List.mem_cons,List.mem_append] at hz
    rcases hz with rfl|hz|hz
    · exact le
    · exact ha (by omega) z hz
    · exact hb (by omega) z hz

theorem code_fit (T : Tree) {n D : ℕ} (le : T.order ≤ n) (small : T.Bounded D) :
    ∀ u ∈ code T, ∀ z ∈ u, z.fits n D := by
  induction T with
  | leaf l =>
    intro u hu
    rw [code,List.mem_singleton] at hu
    subst u
    exact digits_fit l le small
  | join a b ha hb =>
    rw [Tree.order] at le
    intro u hu z hz
    rw [code,List.mem_append] at hu
    rcases hu with hu|hu
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [List.mem_append,List.mem_cons] at hz
      rcases hz with (rfl|hz)|hz
      · exact le
      · exact off_fit b (by omega) z hz
      · exact ha (by omega) small.1 v hv z hz
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [List.mem_append,List.mem_cons] at hz
      rcases hz with (rfl|hz)|hz
      · exact le
      · exact off_fit a (by omega) z hz
      · exact hb (by omega) small.2 v hv z hz

theorem compile (base : Factor) {d n : ℕ} (hp : 0<base.m) (lo : 0<n) (hi : n<base.m^d) :
    let T := radix base d n
    (code T).length ≤ 2*d ∧
    (∀ u ∈ code T, u.length+1 ≤ 3*d ∧ ∀ z ∈ u, z.fits n base.m) ∧
    (∀ {K : Type} [Field K] (t : Marker K), t.poly (code T) = t.num T) := by
  let T := radix base d n
  obtain ⟨wt,b,dep,len,_⟩ := radix_spec base hp d n lo hi
  have card : T.leaves ≤ 2*d := by rw [← Tree.term_count]; exact len
  refine ⟨(count T).1.le.trans card,fun u hu =>
    ⟨?_, code_fit T wt.le b u hu⟩,fun t => code_eq t T⟩
  have := length_bound T dep u hu
  omega

end ECDLP.Marker
