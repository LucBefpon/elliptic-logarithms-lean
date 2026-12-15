import Review.formal.GroupRAMInjective
import Review.formal.GroupRAMAnswer

/-!
# Public binary syntax using ordinary lists of naturals

The input record contains neither typed field elements nor proof data.
A list gives coefficients from the constant coefficient upwards. No tag
or argument is available for the order, a factoring or a computation
hint. The optional coordinate pair is absent exactly at infinity.
-/
namespace ECDLP.Wire
set_option autoImplicit false

abbrev Coefficients := List ℕ
abbrev Coordinates := Option (Coefficients × Coefficients)

structure Record where
  p : ℕ
  degree : ℕ
  relation : Coefficients
  a₁ : Coefficients
  a₂ : Coefficients
  a₃ : Coefficients
  a₄ : Coefficients
  a₆ : Coefficients
  P : Coordinates
  Q : Coordinates
  deriving DecidableEq, Repr

def magnitude (u : ℕ) : List Bool :=
  if u = 0 then [false] else true :: decide (u%2 = 1) :: magnitude (u/2)
termination_by u
decreasing_by omega

def natural (u : ℕ) := false :: magnitude u

def pair (x y : List Bool) := true :: (x ++ y)

def vector : Coefficients → List Bool
  | [] => natural 0
  | a::l => pair (natural a) (vector l)

def coordinates (degree : ℕ) : Coordinates → List Bool
  | none =>
    let z := vector (List.replicate degree 0)
    pair (natural 0) (pair z z)
  | some (x,y) => pair (natural 1) (pair (vector x) (vector y))

def input (r : Record) :=
  let field := pair (natural r.p) (pair (natural r.degree) (vector r.relation))
  let equation := pair (vector r.a₁) (pair (vector r.a₂) (pair (vector r.a₃)
    (pair (vector r.a₄) (vector r.a₆))))
  pair field (pair equation (pair (coordinates r.degree r.P) (coordinates r.degree r.Q)))

def output (order : ℕ) (log : Option ℕ) :=
  pair (natural order) (natural (match log with | none => 0 | some k => k+1))

open RAM BitStacks

private theorem magnitude_eq (n : ℕ) : (mark (num n)).map bit = magnitude n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,num_zero,magnitude,ite_eq_left rfl]
      rfl
    rw [magnitude,ite_eq_right z,num_cons z,mark,List.map_cons,List.map_cons,
      ih _ (show n/2 < n by omega)]
    rfl

theorem number_eq (n : ℕ) : binaryWord (.n n) = natural n := by
  rw [binaryWord,wire,List.map_cons,magnitude_eq]
  rfl

theorem pair_eq (x y : Data) :
    binaryWord (.pair x y) = pair (binaryWord x) (binaryWord y) := by
  simp only [binaryWord,wire,List.map_cons,List.map_append,bit_sym,pair]

def vectorTree (v : Coefficients) := pack (v.map Data.n)

theorem vector_eq (v : Coefficients) : binaryWord (vectorTree v) = vector v := by
  induction v with
  | nil => exact number_eq 0
  | cons a v ih =>
    change binaryWord (.pair (.n a) (vectorTree v)) = _
    rw [pair_eq,number_eq,ih,vector]

def pointTree (e : ℕ) : Coordinates → Data
  | none =>
    let z := vectorTree (List.replicate e 0)
    .pair (.n 0) (.pair z z)
  | some (x,y) => .pair (.n 1) (.pair (vectorTree x) (vectorTree y))

theorem point_eq (e : ℕ) (P : Coordinates) :
    binaryWord (pointTree e P) = coordinates e P := by
  rcases P with _ | ⟨x,y⟩ <;> simp only [pointTree,coordinates,pair_eq,vector_eq,number_eq]

def tree (r : Record) : Data :=
  let field := Data.pair (.n r.p) (.pair (.n r.degree) (vectorTree r.relation))
  let equation := Data.pair (vectorTree r.a₁) (.pair (vectorTree r.a₂) (.pair (vectorTree r.a₃)
    (.pair (vectorTree r.a₄) (vectorTree r.a₆))))
  .pair field (.pair equation (.pair (pointTree r.degree r.P) (pointTree r.degree r.Q)))

theorem tree_eq (r : Record) : binaryWord (tree r) = input r := by
  simp only [tree,input,pair_eq,point_eq,vector_eq,number_eq]

theorem output_eq (a : GroupReduction.Answer) :
    binaryWord (answerData a) = output a.order a.log? := by
  rcases a with ⟨u,_ | k⟩ <;> simp only [answerData,pair_eq,number_eq,output,optionNat]

theorem binary_prefix {x y : Data} {s t : List Bool}
    (h : binaryWord x ++ s = binaryWord y ++ t) : x=y ∧ s=t := by
  have v := congrArg (List.map sym) h
  simp only [List.map_append,binary_wire] at v
  obtain ⟨a,b⟩ := wire_prefix v
  exact ⟨a,by simpa [List.map_map,Function.comp_def] using congrArg (List.map bit) b⟩

theorem vectorTree_injective : Function.Injective vectorTree := by
  intro x y h
  exact List.map_injective_iff.mpr (fun _ _ v => Data.n.inj v) (packed_injective h)

theorem pointTree_injective (e : ℕ) : Function.Injective (pointTree e) := by
  rintro (_ | ⟨x,y⟩) (_ | ⟨u,v⟩) h
  · rfl
  · exact (Nat.zero_ne_one (Data.n.inj (Data.pair.inj h).1)).elim
  · exact (Nat.one_ne_zero (Data.n.inj (Data.pair.inj h).1)).elim
  · obtain ⟨a,b⟩ := Data.pair.inj (Data.pair.inj h).2
    rw [vectorTree_injective a,vectorTree_injective b]

theorem tree_injective : Function.Injective tree := by
  rintro ⟨p,e,c,a,b,d,f,g,P,Q⟩ ⟨p',e',c',a',b',d',f',g',P',Q'⟩ h
  simp only [tree,Data.pair.injEq,Data.n.injEq,vectorTree_injective.eq_iff] at h
  rcases h with ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,u,v⟩
  rw [pointTree_injective _ u,pointTree_injective _ v]

theorem input_prefix {x y : Record} {s t : List Bool} (h : input x ++ s = input y ++ t) :
    x=y ∧ s=t := by
  rw [←tree_eq,←tree_eq] at h
  obtain ⟨e,v⟩ := binary_prefix h
  exact ⟨tree_injective e,v⟩

theorem input_injective : Function.Injective input :=
  fun _ _ h => (input_prefix (s:=[]) (t:=[]) (congrArg (· ++ []) h)).1

theorem output_prefix {a b : ℕ} {x y : Option ℕ} {s t : List Bool}
    (h : output a x ++ s = output b y ++ t) : a=b ∧ x=y ∧ s=t := by
  rw [←show binaryWord (answerData ⟨a,x⟩) = _ from output_eq _,
      ←show binaryWord (answerData ⟨b,y⟩) = _ from output_eq _] at h
  obtain ⟨e,v⟩ := binary_prefix h
  have d := Data.pair.inj e
  refine ⟨Data.n.inj d.1,?_,v⟩
  have z : optionNat x = optionNat y := Data.n.inj d.2
  cases x <;> cases y <;> simp_all [optionNat]

#print axioms input_prefix
#print axioms output_prefix

end ECDLP.Wire
