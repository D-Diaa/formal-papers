module

public import PaperLib.Algebra.Lie.TypeAQuiver
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Generating 1-Morphisms, Formal 2-Cell Expressions, and Relations for Kac--Moody 2-Categories

Over a commutative ring `R`, a Type-A shift quiver `Q : TypeAQuiver.ShiftQuiver I`, and an
abstract weight realization `W : TypeAQuiver.WeightRealization Q`, this module constructs the
syntactic presentation data for the Type-A Kac--Moody 2-category (Khovanov--Lauda, Rouquier, and
Brundan):

* **Preadditive and `R`-linear bicategories**: `BicategoryPreadditive` and `BicategoryLinear`,
  recording additivity and `R`-linearity of left and right whiskering, together with iterated
  endomorphism powers `dotPowOf` and strict target transport helpers `transportTarget`,
  `transportTwo`.
* **1-morphism words and paths**: `OneMorStep`, `stepTarget`, `wordTarget`, and `OneMor W a b`,
  representing oriented colored strands (`up i` for `E_i` and `down i` for `F_i`) with strict
  composition given by list concatenation.
* **2-cell generators, formal expressions, and defining relations**: `TwoGen W`,
  `TwoExpr R Q W`, composite diagrammatic expressions (`rightCrossingExpr`,
  `rightCrossingDiagExpr`, `braidLeftExpr`, `braidRightExpr`), and the
  defining congruence relation `TwoRel R Q W` encoding strict `R`-linear 2-category axioms, the
  KLR dot-slide `(KM1)`, five-case quadratic `(KM2)`, and four-case braid `(KM3)` relations,
  right adjunction zigzags, and weight-dependent inversion relations.

## Main declarations

* `CategoryTheory.KacMoody.BicategoryPreadditive`, `CategoryTheory.KacMoody.BicategoryLinear`:
  preadditive and `R`-linear whiskering axioms for bicategories.
* `CategoryTheory.KacMoody.dotPowOf`, `CategoryTheory.KacMoody.transportTarget`,
  `CategoryTheory.KacMoody.transportTwo`: endomorphism powers and strict target transport helpers.
* `CategoryTheory.KacMoody.OneMorStep`, `CategoryTheory.KacMoody.stepTarget`,
  `CategoryTheory.KacMoody.wordTarget`, `CategoryTheory.KacMoody.OneMor`: 1-morphism step
  alphabet, weight shifts, and strict 1-morphism paths.
* `CategoryTheory.KacMoody.TwoGen`, `CategoryTheory.KacMoody.TwoExpr`,
  `CategoryTheory.KacMoody.TwoRel`: generating 2-morphisms, formal `R`-linear 2-cell expressions,
  and the defining congruence relation.
-/

public section

namespace CategoryTheory.KacMoody

open CategoryTheory CategoryTheory.Bicategory TypeAQuiver

universe r u w uB vB wB

/-! ### 1. Preadditive and Linear Bicategories, Powers, and Strict Transport -/

/-- A bicategory with preadditive hom-categories is `BicategoryPreadditive` when both left and
right whiskering preserve zero and addition of 2-morphisms. -/
class BicategoryPreadditive (B : Type uB) [Bicategory.{wB, vB} B]
    [∀ a b : B, Preadditive (a ⟶ b)] : Prop where
  /-- Left whiskering preserves zero 2-morphisms. -/
  whiskerLeft_zero : ∀ {a b c : B} (f : a ⟶ b) (g h : b ⟶ c), f ◁ (0 : g ⟶ h) = 0
  /-- Right whiskering preserves zero 2-morphisms. -/
  zero_whiskerRight : ∀ {a b c : B} (f g : a ⟶ b) (h : b ⟶ c), (0 : f ⟶ g) ▷ h = 0
  /-- Left whiskering distributes over addition. -/
  whiskerLeft_add : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  /-- Right whiskering distributes over addition. -/
  add_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
    (η + θ) ▷ h = η ▷ h + θ ▷ h

/-- A bicategory with `R`-linear hom-categories is `BicategoryLinear R` when both left and right
whiskering commute with scalar multiplication by `R`. -/
class BicategoryLinear (R : Type r) [Semiring R] (B : Type uB) [Bicategory.{wB, vB} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, CategoryTheory.Linear R (a ⟶ b)] : Prop where
  /-- Left whiskering preserves scalar multiplication. -/
  whiskerLeft_smul : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (s : R) (η : g ⟶ h),
    f ◁ (s • η) = s • (f ◁ η)
  /-- Right whiskering preserves scalar multiplication. -/
  smul_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (s : R) (η : f ⟶ g) (h : b ⟶ c),
    (s • η) ▷ h = s • (η ▷ h)

section BicategoryPreadditiveLemmas

variable {B : Type uB} [Bicategory.{wB, vB} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [BicategoryPreadditive B]

/-- Left whiskering preserves negation of 2-morphisms. -/
@[simp]
theorem whiskerLeft_neg {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ (-η) = -(f ◁ η) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← BicategoryPreadditive.whiskerLeft_add, neg_add_cancel,
    BicategoryPreadditive.whiskerLeft_zero]

/-- Right whiskering preserves negation of 2-morphisms. -/
@[simp]
theorem neg_whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (-η) ▷ h = -(η ▷ h) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← BicategoryPreadditive.add_whiskerRight, neg_add_cancel,
    BicategoryPreadditive.zero_whiskerRight]

/-- Left whiskering distributes over subtraction of 2-morphisms. -/
theorem whiskerLeft_sub {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η - θ) = f ◁ η - f ◁ θ := by
  rw [sub_eq_add_neg, BicategoryPreadditive.whiskerLeft_add, whiskerLeft_neg, ← sub_eq_add_neg]

/-- Right whiskering distributes over subtraction of 2-morphisms. -/
theorem sub_whiskerRight {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η - θ) ▷ h = η ▷ h - θ ▷ h := by
  rw [sub_eq_add_neg, BicategoryPreadditive.add_whiskerRight, neg_whiskerRight, ← sub_eq_add_neg]

end BicategoryPreadditiveLemmas

/-- Iterated endomorphism power `x^n` in any category, defined recursively via composition. -/
def dotPowOf {D : Type uB} [Category.{vB} D] {X : D} (x : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => x ≫ dotPowOf x n

@[simp] theorem dotPowOf_zero {D : Type uB} [Category.{vB} D] {X : D} (x : X ⟶ X) :
    dotPowOf x 0 = 𝟙 X := by rfl

@[simp] theorem dotPowOf_succ {D : Type uB} [Category.{vB} D] {X : D} (x : X ⟶ X) (n : ℕ) :
    dotPowOf x (n + 1) = x ≫ dotPowOf x n := by rfl

theorem dotPowOf_one {D : Type uB} [Category.{vB} D] {X : D} (x : X ⟶ X) :
    dotPowOf x 1 = x := Category.comp_id x

/-- Additive exponent law for endomorphism powers: `x^{m + n} = x^m ≫ x^n`. -/
theorem dotPowOf_add {D : Type uB} [Category.{vB} D] {X : D} (x : X ⟶ X) (m n : ℕ) :
    dotPowOf x (m + n) = dotPowOf x m ≫ dotPowOf x n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, dotPowOf_succ, dotPowOf_succ, ih, Category.assoc]

/-- Transport a 1-morphism along an equality of target objects in a bicategory. -/
@[expose] def transportTarget {B : Type uB} [Bicategory.{wB, vB} B] {a b b' : B} :
    b = b' → (a ⟶ b) → (a ⟶ b')
  | rfl, f => f

@[simp] theorem transportTarget_rfl {B : Type uB} [Bicategory.{wB, vB} B] {a b : B} (f : a ⟶ b) :
    transportTarget rfl f = f := rfl

/-- Transporting a composite 1-morphism commutes with precomposition on the left. -/
theorem transportTarget_comp {B : Type uB} [Bicategory.{wB, vB} B] {a b c c' : B}
    (hc : c = c') (f : a ⟶ b) (g : b ⟶ c) :
    transportTarget hc (f ≫ g) = f ≫ transportTarget hc g := by subst hc; rfl

/-- Transport a 2-morphism along an equality of target 0-cells in a bicategory. -/
@[expose] def transportTwo {B : Type uB} [Bicategory.{wB, vB} B] {a b b' : B} :
    (hb : b = b') → {f g : a ⟶ b} → (f ⟶ g) → (transportTarget hb f ⟶ transportTarget hb g)
  | rfl, _, _, η => η

@[simp] theorem transportTwo_rfl {B : Type uB} [Bicategory.{wB, vB} B] {a b : B}
    {f g : a ⟶ b} (η : f ⟶ g) : transportTwo rfl η = η := rfl

@[simp] theorem transportTwo_id {B : Type uB} [Bicategory.{wB, vB} B] {a b b' : B}
    (hb : b = b') (f : a ⟶ b) :
    transportTwo hb (𝟙 f) = 𝟙 (transportTarget hb f) := by subst hb; rfl

@[simp] theorem transportTwo_comp {B : Type uB} [Bicategory.{wB, vB} B] {a b b' : B}
    (hb : b = b') {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    transportTwo hb (η ≫ θ) = transportTwo hb η ≫ transportTwo hb θ := by subst hb; rfl

@[simp] theorem transportTwo_dotPowOf {B : Type uB} [Bicategory.{wB, vB} B] {a b b' : B}
    (hb : b = b') {f : a ⟶ b} (x : f ⟶ f) (n : ℕ) :
    transportTwo hb (dotPowOf x n) = dotPowOf (transportTwo hb x) n := by subst hb; rfl

/-! ### 2. Generating 1-Morphism Steps and Paths -/

/-- A generating 1-morphism step colored by `i : I`: `up i` represents `E_i` (`+α_i`) and
`down i` represents `F_i` (`-α_i`). -/
inductive OneMorStep (I : Type u) : Type u where
  /-- Upward generating strand `E_i : μ ⟶ μ + α_i`. -/
  | up (i : I) : OneMorStep I
  /-- Downward generating strand `F_i : μ ⟶ μ - α_i`. -/
  | down (i : I) : OneMorStep I
  deriving DecidableEq

/-- Effect of a single 1-morphism step on a weight in `W`. -/
@[expose] def stepTarget {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) : OneMorStep I → W.Weight
  | .up i => W.addRoot μ i
  | .down i => W.subRoot μ i

@[simp] theorem stepTarget_up {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) (i : I) : stepTarget W μ (.up i) = W.addRoot μ i := rfl

@[simp] theorem stepTarget_down {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) (i : I) : stepTarget W μ (.down i) = W.subRoot μ i := rfl

/-- Target weight obtained by successively applying a list of generating 1-morphism steps starting
at `μ`. -/
@[expose] def wordTarget {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q) :
    W.Weight → List (OneMorStep I) → W.Weight
  | μ, [] => μ
  | μ, s :: rest => wordTarget W (stepTarget W μ s) rest

@[simp] theorem wordTarget_nil {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) : wordTarget W μ [] = μ := rfl

@[simp] theorem wordTarget_cons {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) (s : OneMorStep I) (rest : List (OneMorStep I)) :
    wordTarget W μ (s :: rest) = wordTarget W (stepTarget W μ s) rest := rfl

/-- `wordTarget` is functorial under list concatenation. -/
@[simp]
theorem wordTarget_append {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) (xs ys : List (OneMorStep I)) :
    wordTarget W μ (xs ++ ys) = wordTarget W (wordTarget W μ xs) ys := by
  induction xs generalizing μ with
  | nil => rfl
  | cons s rest ih => exact ih (stepTarget W μ s)

/-- Three-step root-addition commutativity helper for braid target weights. -/
theorem addRoot_comm3 {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (μ : W.Weight) (i j k : I) :
    W.addRoot (W.addRoot (W.addRoot μ k) j) i =
      W.addRoot (W.addRoot (W.addRoot μ i) j) k := by
  rw [W.addRoot_comm μ k j, W.addRoot_comm (W.addRoot μ j) k i, W.addRoot_comm μ j i]

/-- A 1-morphism from weight `a` to weight `b` in the Type-A Kac--Moody 2-category: a finite word
of oriented colored strands whose cumulative weight shift maps `a` to `b`. -/
@[ext]
structure OneMor {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q)
    (a b : W.Weight) : Type u where
  /-- The underlying sequence of generating 1-morphism steps, read from source to target. -/
  word : List (OneMorStep I)
  /-- Proof that applying `word` to `a` arrives at `b`. -/
  target_eq : wordTarget W a word = b

namespace OneMor

variable {I : Type u} {Q : ShiftQuiver I} {W : WeightRealization.{u, w} Q}

/-- Identity 1-morphism `1_a : a ⟶ a`. -/
@[expose] def id (a : W.Weight) : OneMor W a a := ⟨[], rfl⟩

@[simp] theorem id_word (a : W.Weight) : (OneMor.id (W := W) a).word = [] := rfl

/-- Strict composition of 1-morphisms by list concatenation. -/
@[expose] def comp {a b c : W.Weight} (f : OneMor W a b) (g : OneMor W b c) : OneMor W a c :=
  ⟨f.word ++ g.word, by rw [wordTarget_append, f.target_eq, g.target_eq]⟩

@[simp] theorem comp_word {a b c : W.Weight} (f : OneMor W a b) (g : OneMor W b c) :
    (f.comp g).word = f.word ++ g.word := rfl

/-- Strict left identity for `OneMor.comp`. -/
theorem id_comp {a b : W.Weight} (f : OneMor W a b) : (OneMor.id a).comp f = f :=
  OneMor.ext (List.nil_append f.word)

/-- Strict right identity for `OneMor.comp`. -/
theorem comp_id {a b : W.Weight} (f : OneMor W a b) : f.comp (OneMor.id b) = f :=
  OneMor.ext (List.append_nil f.word)

/-- Strict associativity for `OneMor.comp`. -/
theorem assoc {a b c d : W.Weight} (f : OneMor W a b) (g : OneMor W b c) (h : OneMor W c d) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  OneMor.ext (List.append_assoc f.word g.word h.word)

/-- Transport a 1-morphism along a codomain weight equality. -/
@[expose] def castCod {a b b' : W.Weight} (hb : b = b') (f : OneMor W a b) : OneMor W a b' :=
  ⟨f.word, f.target_eq.trans hb⟩

@[simp] theorem castCod_word {a b b' : W.Weight} (hb : b = b') (f : OneMor W a b) :
    (f.castCod hb).word = f.word := rfl

@[simp] theorem castCod_rfl {a b : W.Weight} (f : OneMor W a b) : f.castCod rfl = f := rfl

/-- Generating upward 1-morphism `E_i 1_μ : μ ⟶ μ + α_i`. -/
@[expose] def up (i : I) (μ : W.Weight) : OneMor W μ (W.addRoot μ i) := ⟨[.up i], rfl⟩

@[simp] theorem up_word (i : I) (μ : W.Weight) :
    (OneMor.up (W := W) i μ).word = [.up i] := rfl

/-- Generating downward 1-morphism `F_i 1_μ : μ ⟶ μ - α_i`. -/
@[expose] def down (i : I) (μ : W.Weight) : OneMor W μ (W.subRoot μ i) := ⟨[.down i], rfl⟩

@[simp] theorem down_word (i : I) (μ : W.Weight) :
    (OneMor.down (W := W) i μ).word = [.down i] := rfl

/-- Upward 1-morphism `E_i 1_{μ - α_i} : μ - α_i ⟶ μ`. -/
@[expose] def upTo (i : I) (μ : W.Weight) : OneMor W (W.subRoot μ i) μ :=
  ⟨[.up i], W.addRoot_subRoot μ i⟩

@[simp] theorem upTo_word (i : I) (μ : W.Weight) :
    (OneMor.upTo (W := W) i μ).word = [.up i] := rfl

/-- Downward 1-morphism `F_i 1_{μ + α_i} : μ + α_i ⟶ μ`. -/
@[expose] def downTo (i : I) (μ : W.Weight) : OneMor W (W.addRoot μ i) μ :=
  ⟨[.down i], W.subRoot_addRoot μ i⟩

@[simp] theorem downTo_word (i : I) (μ : W.Weight) :
    (OneMor.downTo (W := W) i μ).word = [.down i] := rfl

/-- Upward step `E_i` from `μ + α_j` to `(μ + α_i) + α_j`. -/
@[expose] def upSwap (i j : I) (μ : W.Weight) :
    OneMor W (W.addRoot μ j) (W.addRoot (W.addRoot μ i) j) :=
  ⟨[.up i], (W.addRoot_comm μ i j).symm⟩

@[simp] theorem upSwap_word (i j : I) (μ : W.Weight) :
    (OneMor.upSwap (W := W) i j μ).word = [.up i] := rfl

/-- Composite 1-morphism `E_j E_i 1_μ` (word `[up i, up j]`). -/
@[expose] def upUp (j i : I) (μ : W.Weight) : OneMor W μ (W.addRoot (W.addRoot μ i) j) :=
  ⟨[.up i, .up j], rfl⟩

@[simp] theorem upUp_word (j i : I) (μ : W.Weight) :
    (OneMor.upUp (W := W) j i μ).word = [.up i, .up j] := rfl

/-- Swapped composite 1-morphism `E_i E_j 1_μ` (word `[up j, up i]`). -/
@[expose] def upUpSwap (j i : I) (μ : W.Weight) : OneMor W μ (W.addRoot (W.addRoot μ i) j) :=
  ⟨[.up j, .up i], (W.addRoot_comm μ i j).symm⟩

@[simp] theorem upUpSwap_word (j i : I) (μ : W.Weight) :
    (OneMor.upUpSwap (W := W) j i μ).word = [.up j, .up i] := rfl

/-- Composite 1-morphism `E_i F_i 1_μ : μ ⟶ μ` (word `[down i, up i]`). -/
@[expose] def EF (i : I) (μ : W.Weight) : OneMor W μ μ :=
  ⟨[.down i, .up i], W.addRoot_subRoot μ i⟩

@[simp] theorem EF_word (i : I) (μ : W.Weight) :
    (OneMor.EF (W := W) i μ).word = [.down i, .up i] := rfl

/-- Composite 1-morphism `F_i E_i 1_μ : μ ⟶ μ` (word `[up i, down i]`). -/
@[expose] def FE (i : I) (μ : W.Weight) : OneMor W μ μ :=
  ⟨[.up i, .down i], W.subRoot_addRoot μ i⟩

@[simp] theorem FE_word (i : I) (μ : W.Weight) :
    (OneMor.FE (W := W) i μ).word = [.up i, .down i] := rfl

/-- Composite 1-morphism `E_i F_j 1_μ` (word `[down j, up i]`). -/
@[expose] def downUp (i j : I) (μ : W.Weight) : OneMor W μ (W.addRoot (W.subRoot μ j) i) :=
  ⟨[.down j, .up i], rfl⟩

@[simp] theorem downUp_word (i j : I) (μ : W.Weight) :
    (OneMor.downUp (W := W) i j μ).word = [.down j, .up i] := rfl

/-- Composite 1-morphism `F_j E_i 1_μ` (word `[up i, down j]`). -/
@[expose] def upDown (j i : I) (μ : W.Weight) : OneMor W μ (W.addRoot (W.subRoot μ j) i) :=
  ⟨[.up i, .down j], (W.addRoot_subRoot_comm μ j i).symm⟩

@[simp] theorem upDown_word (j i : I) (μ : W.Weight) :
    (OneMor.upDown (W := W) j i μ).word = [.up i, .down j] := rfl

/-- Triple upward 1-morphism `E_k E_j E_i 1_μ` (word `[up i, up j, up k]`). -/
@[expose] def up3 (k j i : I) (μ : W.Weight) :
    OneMor W μ (W.addRoot (W.addRoot (W.addRoot μ i) j) k) :=
  ⟨[.up i, .up j, .up k], rfl⟩

@[simp] theorem up3_word (k j i : I) (μ : W.Weight) :
    (OneMor.up3 (W := W) k j i μ).word = [.up i, .up j, .up k] := rfl

/-- Reversed triple upward 1-morphism `E_i E_j E_k 1_μ` (word `[up k, up j, up i]`). -/
@[expose] def up3Rev (k j i : I) (μ : W.Weight) :
    OneMor W μ (W.addRoot (W.addRoot (W.addRoot μ i) j) k) :=
  ⟨[.up k, .up j, .up i], addRoot_comm3 W μ i j k⟩

@[simp] theorem up3Rev_word (k j i : I) (μ : W.Weight) :
    (OneMor.up3Rev (W := W) k j i μ).word = [.up k, .up j, .up i] := rfl

/-- Downward `i`-step returning `((μ - α_i) + α_i) + α_i` to `μ`. -/
@[expose] def downToDiag (i : I) (μ : W.Weight) :
    OneMor W (W.addRoot (W.addRoot (W.subRoot μ i) i) i) μ :=
  ⟨[.down i], by rw [wordTarget_cons, stepTarget_down, wordTarget_nil,
    W.subRoot_addRoot, W.addRoot_subRoot]⟩

@[simp] theorem downToDiag_word (i : I) (μ : W.Weight) :
    (OneMor.downToDiag (W := W) i μ).word = [.down i] := rfl

end OneMor

/-! ### 3. Generating 2-Morphisms, Formal Expressions, and Defining Relations -/

/-- Generating 2-morphisms of the Type-A Kac--Moody 2-category for a weight realization `W`. -/
inductive TwoGen {I : Type u} {Q : ShiftQuiver I} (W : WeightRealization.{u, w} Q) :
    ∀ {a b : W.Weight}, OneMor W a b → OneMor W a b → Type (max u w) where
  /-- Upward dot `dot i μ : E_i 1_μ ⟶ E_i 1_μ`. -/
  | dot (i : I) (μ : W.Weight) : TwoGen W (OneMor.up i μ) (OneMor.up i μ)
  /-- Upward crossing `crossing j i μ : E_j E_i 1_μ ⟶ E_i E_j 1_μ`. -/
  | crossing (j i : I) (μ : W.Weight) : TwoGen W (OneMor.upUp j i μ) (OneMor.upUpSwap j i μ)
  /-- Rightward cup `rightCup i μ : 1_μ ⟶ F_i E_i 1_μ` (unit of `E_i ⊣ F_i`). -/
  | rightCup (i : I) (μ : W.Weight) : TwoGen W (OneMor.id μ) (OneMor.FE i μ)
  /-- Rightward cap `rightCap i μ : E_i F_i 1_μ ⟶ 1_μ` (counit of `E_i ⊣ F_i`). -/
  | rightCap (i : I) (μ : W.Weight) : TwoGen W (OneMor.EF i μ) (OneMor.id μ)
  /-- Inverse leftward crossing `leftCrossing i j hne μ : F_j E_i 1_μ ⟶ E_i F_j 1_μ` (`j ≠ i`). -/
  | leftCrossing (i j : I) (hne : j ≠ i) (μ : W.Weight) :
      TwoGen W (OneMor.upDown j i μ) (OneMor.downUp i j μ)
  /-- Diagonal inverse leftward crossing `leftCrossingDiag i μ : F_i E_i 1_μ ⟶ E_i F_i 1_μ`. -/
  | leftCrossingDiag (i : I) (μ : W.Weight) : TwoGen W (OneMor.FE i μ) (OneMor.EF i μ)
  /-- The `r`-th inversion-matrix cup `1_μ ⟶ E_i F_i 1_μ` when `0 ≤ W.pairing i μ`. -/
  | invCup (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ) (r : Fin (W.pairing i μ).toNat) :
      TwoGen W (OneMor.id μ) (OneMor.EF i μ)
  /-- The `r`-th inversion-matrix cap `F_i E_i 1_μ ⟶ 1_μ` when `W.pairing i μ ≤ 0`. -/
  | invCap (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0) (r : Fin (-W.pairing i μ).toNat) :
      TwoGen W (OneMor.FE i μ) (OneMor.id μ)

/-- Formal `R`-linear 2-cell expressions built from `TwoGen W` via vertical composition,
left/right whiskering, and `R`-linear combinations. -/
inductive TwoExpr (R : Type r) [CommRing R] {I : Type u} (Q : ShiftQuiver I)
    (W : WeightRealization.{u, w} Q) :
    ∀ {a b : W.Weight}, OneMor W a b → OneMor W a b → Type (max r u w) where
  | gen {a b : W.Weight} {f g : OneMor W a b} (t : TwoGen W f g) : TwoExpr R Q W f g
  | id {a b : W.Weight} (f : OneMor W a b) : TwoExpr R Q W f f
  | comp {a b : W.Weight} {f g h : OneMor W a b}
      (η : TwoExpr R Q W f g) (θ : TwoExpr R Q W g h) : TwoExpr R Q W f h
  | whiskerLeft {a b c : W.Weight} (f : OneMor W a b) {g h : OneMor W b c}
      (η : TwoExpr R Q W g h) : TwoExpr R Q W (f.comp g) (f.comp h)
  | whiskerRight {a b c : W.Weight} {f g : OneMor W a b}
      (η : TwoExpr R Q W f g) (h : OneMor W b c) : TwoExpr R Q W (f.comp h) (g.comp h)
  | zero {a b : W.Weight} (f g : OneMor W a b) : TwoExpr R Q W f g
  | add {a b : W.Weight} {f g : OneMor W a b}
      (η θ : TwoExpr R Q W f g) : TwoExpr R Q W f g
  | neg {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) : TwoExpr R Q W f g
  | smul {a b : W.Weight} {f g : OneMor W a b} (s : R) (η : TwoExpr R Q W f g) :
      TwoExpr R Q W f g

namespace TwoExpr

variable {R : Type r} [CommRing R] {I : Type u} {Q : ShiftQuiver I}
  {W : WeightRealization.{u, w} Q}

/-- Transport a formal 2-cell expression along equalities of source and target 1-morphisms. -/
@[expose] def cast {a b : W.Weight} {f g f' g' : OneMor W a b} :
    f = f' → g = g' → TwoExpr R Q W f g → TwoExpr R Q W f' g'
  | rfl, rfl, η => η

@[simp] theorem cast_rfl {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
    η.cast rfl rfl = η := rfl

/-- Transport a formal 2-cell expression along a codomain weight equality. -/
@[expose] def castCod {a b b' : W.Weight} :
    (hb : b = b') → {f g : OneMor W a b} → TwoExpr R Q W f g →
    TwoExpr R Q W (f.castCod hb) (g.castCod hb)
  | rfl, _, _, η => η

@[simp] theorem castCod_rfl {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
    η.castCod rfl = η := rfl

/-- Finite sum of formal 2-cell expressions indexed by `Fin n`. -/
def finSum {a b : W.Weight} {f g : OneMor W a b} :
    (n : ℕ) → (Fin n → TwoExpr R Q W f g) → TwoExpr R Q W f g
  | 0, _ => .zero f g
  | n + 1, F => .add (finSum n fun i ↦ F i.castSucc) (F (Fin.last n))

@[simp] theorem finSum_zero {a b : W.Weight} {f g : OneMor W a b}
    (F : Fin 0 → TwoExpr R Q W f g) : finSum 0 F = .zero f g := by rfl

@[simp] theorem finSum_succ {a b : W.Weight} {f g : OneMor W a b} (n : ℕ)
    (F : Fin (n + 1) → TwoExpr R Q W f g) :
    finSum (n + 1) F = .add (finSum n fun i ↦ F i.castSucc) (F (Fin.last n)) := by rfl

/-- The `n`-th power of the upward dot generator `dot i μ` as a formal expression. -/
def dotPow (i : I) (μ : W.Weight) : ℕ → TwoExpr R Q W (OneMor.up i μ) (OneMor.up i μ)
  | 0 => .id (OneMor.up i μ)
  | n + 1 => .comp (.gen (.dot i μ)) (dotPow i μ n)

@[simp] theorem dotPow_zero (i : I) (μ : W.Weight) :
    (dotPow i μ 0 : TwoExpr R Q W (OneMor.up i μ) (OneMor.up i μ)) = .id (OneMor.up i μ) := by rfl

@[simp] theorem dotPow_succ (i : I) (μ : W.Weight) (n : ℕ) :
    (dotPow i μ (n + 1) : TwoExpr R Q W (OneMor.up i μ) (OneMor.up i μ)) =
      .comp (.gen (.dot i μ)) (dotPow i μ n) := by rfl

/-- Upward dot on `OneMor.upTo i μ : μ - α_i ⟶ μ`. -/
def dotTo (i : I) (μ : W.Weight) : TwoExpr R Q W (OneMor.upTo i μ) (OneMor.upTo i μ) :=
  (TwoExpr.gen (.dot i (W.subRoot μ i))).castCod (W.addRoot_subRoot μ i)

/-- Unfolding lemma for `dotTo`. -/
theorem dotTo_def (i : I) (μ : W.Weight) :
    (dotTo i μ : TwoExpr R Q W (OneMor.upTo i μ) (OneMor.upTo i μ)) =
      (TwoExpr.gen (.dot i (W.subRoot μ i))).castCod (W.addRoot_subRoot μ i) := by rfl

/-- The `n`-th power of `dotTo i μ` as a formal expression. -/
def dotPowTo (i : I) (μ : W.Weight) : ℕ → TwoExpr R Q W (OneMor.upTo i μ) (OneMor.upTo i μ)
  | 0 => .id (OneMor.upTo i μ)
  | n + 1 => .comp (dotTo i μ) (dotPowTo i μ n)

@[simp] theorem dotPowTo_zero (i : I) (μ : W.Weight) :
    (dotPowTo i μ 0 : TwoExpr R Q W (OneMor.upTo i μ) (OneMor.upTo i μ)) =
      .id (OneMor.upTo i μ) := by rfl

@[simp] theorem dotPowTo_succ (i : I) (μ : W.Weight) (n : ℕ) :
    (dotPowTo i μ (n + 1) : TwoExpr R Q W (OneMor.upTo i μ) (OneMor.upTo i μ)) =
      .comp (dotTo i μ) (dotPowTo i μ n) := by rfl

/-- Rightward sideways crossing expression `E_i F_j 1_μ ⟶ F_j E_i 1_μ` built from `rightCup`,
`crossing`, and `rightCap`. -/
def rightCrossingExpr (i j : I) (μ : W.Weight) :
    TwoExpr R Q W (OneMor.downUp i j μ) (OneMor.upDown j i μ) :=
  let s1 : TwoExpr R Q W (OneMor.downUp i j μ)
      ((OneMor.downUp i j μ).comp (OneMor.FE j (W.addRoot (W.subRoot μ j) i))) :=
    (TwoExpr.whiskerLeft (OneMor.downUp i j μ)
      (.gen (.rightCup j (W.addRoot (W.subRoot μ j) i)))).cast (OneMor.comp_id _) rfl
  let s2 : TwoExpr R Q W
      ((OneMor.downUp i j μ).comp (OneMor.FE j (W.addRoot (W.subRoot μ j) i)))
      ((OneMor.EF j μ).comp (OneMor.upDown j i μ)) :=
    (TwoExpr.whiskerLeft (OneMor.down j μ)
      (.whiskerRight (.gen (.crossing j i (W.subRoot μ j)))
        (OneMor.downTo j (W.addRoot (W.subRoot μ j) i)))).cast (OneMor.ext rfl) (OneMor.ext rfl)
  let s3 : TwoExpr R Q W ((OneMor.EF j μ).comp (OneMor.upDown j i μ)) (OneMor.upDown j i μ) :=
    (TwoExpr.whiskerRight (.gen (.rightCap j μ)) (OneMor.upDown j i μ)).cast rfl (OneMor.id_comp _)
  .comp (.comp s1 s2) s3

/-- Unfolding lemma for `rightCrossingExpr`. -/
theorem rightCrossingExpr_def (i j : I) (μ : W.Weight) :
    (rightCrossingExpr i j μ : TwoExpr R Q W (OneMor.downUp i j μ) (OneMor.upDown j i μ)) =
      .comp (.comp
        ((TwoExpr.whiskerLeft (OneMor.downUp i j μ)
          (.gen (.rightCup j (W.addRoot (W.subRoot μ j) i)))).cast (OneMor.comp_id _) rfl)
        ((TwoExpr.whiskerLeft (OneMor.down j μ)
          (.whiskerRight (.gen (.crossing j i (W.subRoot μ j)))
            (OneMor.downTo j (W.addRoot (W.subRoot μ j) i)))).cast
          (OneMor.ext rfl) (OneMor.ext rfl)))
        ((TwoExpr.whiskerRight (.gen (.rightCap j μ)) (OneMor.upDown j i μ)).cast
          rfl (OneMor.id_comp _)) := by rfl

/-- Diagonal rightward sideways crossing expression `E_i F_i 1_μ ⟶ F_i E_i 1_μ` in
`OneMor W μ μ`. -/
def rightCrossingDiagExpr (i : I) (μ : W.Weight) :
    TwoExpr R Q W (OneMor.EF i μ) (OneMor.FE i μ) :=
  .comp (.comp
    ((TwoExpr.whiskerLeft (OneMor.EF i μ) (.gen (.rightCup i μ))).cast (OneMor.comp_id _) rfl)
    ((TwoExpr.whiskerLeft (OneMor.down i μ)
      (.whiskerRight (.gen (.crossing i i (W.subRoot μ i)))
        (OneMor.downToDiag i μ))).cast (OneMor.ext rfl) (OneMor.ext rfl)))
    ((TwoExpr.whiskerRight (.gen (.rightCap i μ)) (OneMor.FE i μ)).cast rfl (OneMor.id_comp _))

/-- Unfolding lemma for `rightCrossingDiagExpr`. -/
theorem rightCrossingDiagExpr_def (i : I) (μ : W.Weight) :
    (rightCrossingDiagExpr i μ : TwoExpr R Q W (OneMor.EF i μ) (OneMor.FE i μ)) =
      .comp (.comp
        ((TwoExpr.whiskerLeft (OneMor.EF i μ) (.gen (.rightCup i μ))).cast (OneMor.comp_id _) rfl)
        ((TwoExpr.whiskerLeft (OneMor.down i μ)
          (.whiskerRight (.gen (.crossing i i (W.subRoot μ i)))
            (OneMor.downToDiag i μ))).cast (OneMor.ext rfl) (OneMor.ext rfl)))
        ((TwoExpr.whiskerRight (.gen (.rightCap i μ)) (OneMor.FE i μ)).cast
          rfl (OneMor.id_comp _)) := by rfl

/-- First braid composition (`s_1 s_2 s_1`) on `E_k E_j E_i 1_μ ⟶ E_i E_j E_k 1_μ`. -/
def braidLeftExpr (k j i : I) (μ : W.Weight) :
    TwoExpr R Q W (OneMor.up3 k j i μ) (OneMor.up3Rev k j i μ) :=
  .comp (.comp
    ((TwoExpr.whiskerLeft (OneMor.up i μ) (.gen (.crossing k j (W.addRoot μ i)))).cast
      (OneMor.ext rfl) (OneMor.ext rfl))
    (.whiskerRight (.gen (.crossing k i μ)) (OneMor.upSwap j k (W.addRoot μ i))))
    ((TwoExpr.whiskerLeft (OneMor.up k μ)
      ((TwoExpr.gen (.crossing j i (W.addRoot μ k))).castCod
        (by rw [W.addRoot_comm μ k i, W.addRoot_comm (W.addRoot μ i) k j]))).cast
      (OneMor.ext rfl) (OneMor.ext rfl))

/-- Unfolding lemma for `braidLeftExpr`. -/
theorem braidLeftExpr_def (k j i : I) (μ : W.Weight) :
    (braidLeftExpr k j i μ : TwoExpr R Q W (OneMor.up3 k j i μ) (OneMor.up3Rev k j i μ)) =
      .comp (.comp
        ((TwoExpr.whiskerLeft (OneMor.up i μ) (.gen (.crossing k j (W.addRoot μ i)))).cast
          (OneMor.ext rfl) (OneMor.ext rfl))
        (.whiskerRight (.gen (.crossing k i μ)) (OneMor.upSwap j k (W.addRoot μ i))))
        ((TwoExpr.whiskerLeft (OneMor.up k μ)
          ((TwoExpr.gen (.crossing j i (W.addRoot μ k))).castCod
            (by rw [W.addRoot_comm μ k i, W.addRoot_comm (W.addRoot μ i) k j]))).cast
          (OneMor.ext rfl) (OneMor.ext rfl)) := by rfl

/-- Second braid composition (`s_2 s_1 s_2`) on `E_k E_j E_i 1_μ ⟶ E_i E_j E_k 1_μ`. -/
def braidRightExpr (k j i : I) (μ : W.Weight) :
    TwoExpr R Q W (OneMor.up3 k j i μ) (OneMor.up3Rev k j i μ) :=
  .comp (.comp
    ((TwoExpr.whiskerRight (.gen (.crossing j i μ))
      (OneMor.up k (W.addRoot (W.addRoot μ i) j))).cast (OneMor.ext rfl) (OneMor.ext rfl))
    ((TwoExpr.whiskerLeft (OneMor.up j μ)
      ((TwoExpr.gen (.crossing k i (W.addRoot μ j))).castCod (by rw [W.addRoot_comm μ j i]))).cast
      (OneMor.ext rfl) (OneMor.ext rfl)))
    ((TwoExpr.whiskerRight (.gen (.crossing k j μ))
      ⟨[.up i], by rw [wordTarget_cons, stepTarget_up, wordTarget_nil,
        W.addRoot_comm μ j k, addRoot_comm3 W μ i j k]⟩).cast (OneMor.ext rfl) (OneMor.ext rfl))

/-- Unfolding lemma for `braidRightExpr`. -/
theorem braidRightExpr_def (k j i : I) (μ : W.Weight) :
    (braidRightExpr k j i μ : TwoExpr R Q W (OneMor.up3 k j i μ) (OneMor.up3Rev k j i μ)) =
      .comp (.comp
        ((TwoExpr.whiskerRight (.gen (.crossing j i μ))
          (OneMor.up k (W.addRoot (W.addRoot μ i) j))).cast (OneMor.ext rfl) (OneMor.ext rfl))
        ((TwoExpr.whiskerLeft (OneMor.up j μ)
          ((TwoExpr.gen (.crossing k i (W.addRoot μ j))).castCod
            (by rw [W.addRoot_comm μ j i]))).cast
          (OneMor.ext rfl) (OneMor.ext rfl)))
        ((TwoExpr.whiskerRight (.gen (.crossing k j μ))
          ⟨[.up i], by rw [wordTarget_cons, stepTarget_up, wordTarget_nil,
            W.addRoot_comm μ j k, addRoot_comm3 W μ i j k]⟩).cast
          (OneMor.ext rfl) (OneMor.ext rfl)) := by rfl

end TwoExpr

/-- Defining relation on `TwoExpr R Q W` imposing strict `R`-linear 2-category axioms, KLR
dot-slide `(KM1)`, five-case quadratic `(KM2)`, four-case braid `(KM3)`, right adjunction zigzags
`(KMrightadj)`, and weight-dependent inversion relations `(KMinverse1)`–`(KMinverse3)`. -/
inductive TwoRel (R : Type r) [CommRing R] {I : Type u} (Q : ShiftQuiver I)
    (W : WeightRealization.{u, w} Q) :
    ∀ {a b : W.Weight} {f g : OneMor W a b},
      TwoExpr R Q W f g → TwoExpr R Q W f g → Prop where
  | comp_left {a b : W.Weight} {f g h : OneMor W a b} {η₁ η₂ : TwoExpr R Q W f g}
      (θ : TwoExpr R Q W g h) : TwoRel R Q W η₁ η₂ → TwoRel R Q W (.comp η₁ θ) (.comp η₂ θ)
  | comp_right {a b : W.Weight} {f g h : OneMor W a b} (η : TwoExpr R Q W f g)
      {θ₁ θ₂ : TwoExpr R Q W g h} : TwoRel R Q W θ₁ θ₂ → TwoRel R Q W (.comp η θ₁) (.comp η θ₂)
  | whiskerLeft_congr {a b c : W.Weight} (f : OneMor W a b) {g h : OneMor W b c}
      {η₁ η₂ : TwoExpr R Q W g h} :
      TwoRel R Q W η₁ η₂ → TwoRel R Q W (.whiskerLeft f η₁) (.whiskerLeft f η₂)
  | whiskerRight_congr {a b c : W.Weight} {f g : OneMor W a b} {η₁ η₂ : TwoExpr R Q W f g}
      (h : OneMor W b c) :
      TwoRel R Q W η₁ η₂ → TwoRel R Q W (.whiskerRight η₁ h) (.whiskerRight η₂ h)
  | add_left {a b : W.Weight} {f g : OneMor W a b} {η₁ η₂ : TwoExpr R Q W f g}
      (θ : TwoExpr R Q W f g) : TwoRel R Q W η₁ η₂ → TwoRel R Q W (.add η₁ θ) (.add η₂ θ)
  | add_right {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g)
      {θ₁ θ₂ : TwoExpr R Q W f g} : TwoRel R Q W θ₁ θ₂ → TwoRel R Q W (.add η θ₁) (.add η θ₂)
  | neg_congr {a b : W.Weight} {f g : OneMor W a b} {η₁ η₂ : TwoExpr R Q W f g} :
      TwoRel R Q W η₁ η₂ → TwoRel R Q W (.neg η₁) (.neg η₂)
  | smul_congr {a b : W.Weight} {f g : OneMor W a b} (s : R) {η₁ η₂ : TwoExpr R Q W f g} :
      TwoRel R Q W η₁ η₂ → TwoRel R Q W (.smul s η₁) (.smul s η₂)
  | add_assoc {a b : W.Weight} {f g : OneMor W a b} (η θ ι : TwoExpr R Q W f g) :
      TwoRel R Q W (.add (.add η θ) ι) (.add η (.add θ ι))
  | zero_add {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.add (.zero f g) η) η
  | add_comm {a b : W.Weight} {f g : OneMor W a b} (η θ : TwoExpr R Q W f g) :
      TwoRel R Q W (.add η θ) (.add θ η)
  | neg_add_cancel {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.add (.neg η) η) (.zero f g)
  | one_smul {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.smul 1 η) η
  | mul_smul {a b : W.Weight} {f g : OneMor W a b} (s t : R) (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.smul (s * t) η) (.smul s (.smul t η))
  | smul_zero {a b : W.Weight} {f g : OneMor W a b} (s : R) :
      TwoRel R Q W (.smul s (.zero f g)) (.zero f g)
  | smul_add {a b : W.Weight} {f g : OneMor W a b} (s : R) (η θ : TwoExpr R Q W f g) :
      TwoRel R Q W (.smul s (.add η θ)) (.add (.smul s η) (.smul s θ))
  | add_smul {a b : W.Weight} {f g : OneMor W a b} (s t : R) (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.smul (s + t) η) (.add (.smul s η) (.smul t η))
  | zero_smul {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.smul 0 η) (.zero f g)
  | id_comp {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.comp (.id f) η) η
  | comp_id {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.comp η (.id g)) η
  | comp_assoc {a b : W.Weight} {f g h k : OneMor W a b}
      (η : TwoExpr R Q W f g) (θ : TwoExpr R Q W g h) (ι : TwoExpr R Q W h k) :
      TwoRel R Q W (.comp (.comp η θ) ι) (.comp η (.comp θ ι))
  | add_comp {a b : W.Weight} {f g h : OneMor W a b}
      (η θ : TwoExpr R Q W f g) (ι : TwoExpr R Q W g h) :
      TwoRel R Q W (.comp (.add η θ) ι) (.add (.comp η ι) (.comp θ ι))
  | comp_add {a b : W.Weight} {f g h : OneMor W a b}
      (η : TwoExpr R Q W f g) (θ ι : TwoExpr R Q W g h) :
      TwoRel R Q W (.comp η (.add θ ι)) (.add (.comp η θ) (.comp η ι))
  | smul_comp {a b : W.Weight} {f g h : OneMor W a b}
      (s : R) (η : TwoExpr R Q W f g) (θ : TwoExpr R Q W g h) :
      TwoRel R Q W (.comp (.smul s η) θ) (.smul s (.comp η θ))
  | comp_smul {a b : W.Weight} {f g h : OneMor W a b}
      (η : TwoExpr R Q W f g) (s : R) (θ : TwoExpr R Q W g h) :
      TwoRel R Q W (.comp η (.smul s θ)) (.smul s (.comp η θ))
  | whiskerLeft_id {a b c : W.Weight} (f : OneMor W a b) (g : OneMor W b c) :
      TwoRel R Q W (.whiskerLeft f (.id g)) (.id (f.comp g))
  | whiskerLeft_comp {a b c : W.Weight} (f : OneMor W a b) {g h k : OneMor W b c}
      (η : TwoExpr R Q W g h) (θ : TwoExpr R Q W h k) :
      TwoRel R Q W (.whiskerLeft f (.comp η θ)) (.comp (.whiskerLeft f η) (.whiskerLeft f θ))
  | id_whiskerLeft {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.whiskerLeft (OneMor.id a) η)
        (η.cast (OneMor.id_comp f).symm (OneMor.id_comp g).symm)
  | comp_whiskerLeft {a b c d : W.Weight} (f : OneMor W a b) (g : OneMor W b c)
      {h h' : OneMor W c d} (η : TwoExpr R Q W h h') :
      TwoRel R Q W (.whiskerLeft (f.comp g) η)
        ((TwoExpr.whiskerLeft f (.whiskerLeft g η)).cast
          (OneMor.assoc f g h).symm (OneMor.assoc f g h').symm)
  | id_whiskerRight {a b c : W.Weight} (f : OneMor W a b) (g : OneMor W b c) :
      TwoRel R Q W (.whiskerRight (.id f) g) (.id (f.comp g))
  | comp_whiskerRight {a b c : W.Weight} {f g h : OneMor W a b}
      (η : TwoExpr R Q W f g) (θ : TwoExpr R Q W g h) (k : OneMor W b c) :
      TwoRel R Q W (.whiskerRight (.comp η θ) k) (.comp (.whiskerRight η k) (.whiskerRight θ k))
  | whiskerRight_id {a b : W.Weight} {f g : OneMor W a b} (η : TwoExpr R Q W f g) :
      TwoRel R Q W (.whiskerRight η (OneMor.id b))
        (η.cast (OneMor.comp_id f).symm (OneMor.comp_id g).symm)
  | whiskerRight_comp {a b c d : W.Weight} {f f' : OneMor W a b}
      (η : TwoExpr R Q W f f') (g : OneMor W b c) (h : OneMor W c d) :
      TwoRel R Q W (.whiskerRight η (g.comp h))
        ((TwoExpr.whiskerRight (.whiskerRight η g) h).cast
          (OneMor.assoc f g h) (OneMor.assoc f' g h))
  | whisker_assoc {a b c d : W.Weight} (f : OneMor W a b) {g g' : OneMor W b c}
      (η : TwoExpr R Q W g g') (h : OneMor W c d) :
      TwoRel R Q W (.whiskerRight (.whiskerLeft f η) h)
        ((TwoExpr.whiskerLeft f (.whiskerRight η h)).cast
          (OneMor.assoc f g h).symm (OneMor.assoc f g' h).symm)
  | whisker_exchange {a b c : W.Weight} {f g : OneMor W a b} {h k : OneMor W b c}
      (η : TwoExpr R Q W f g) (θ : TwoExpr R Q W h k) :
      TwoRel R Q W (.comp (.whiskerLeft f θ) (.whiskerRight η k))
        (.comp (.whiskerRight η h) (.whiskerLeft g θ))
  | whiskerLeft_add {a b c : W.Weight} (f : OneMor W a b) {g h : OneMor W b c}
      (η θ : TwoExpr R Q W g h) :
      TwoRel R Q W (.whiskerLeft f (.add η θ)) (.add (.whiskerLeft f η) (.whiskerLeft f θ))
  | add_whiskerRight {a b c : W.Weight} {f g : OneMor W a b}
      (η θ : TwoExpr R Q W f g) (h : OneMor W b c) :
      TwoRel R Q W (.whiskerRight (.add η θ) h) (.add (.whiskerRight η h) (.whiskerRight θ h))
  | whiskerLeft_smul {a b c : W.Weight} (f : OneMor W a b) {g h : OneMor W b c}
      (s : R) (η : TwoExpr R Q W g h) :
      TwoRel R Q W (.whiskerLeft f (.smul s η)) (.smul s (.whiskerLeft f η))
  | smul_whiskerRight {a b c : W.Weight} {f g : OneMor W a b}
      (s : R) (η : TwoExpr R Q W f g) (h : OneMor W b c) :
      TwoRel R Q W (.whiskerRight (.smul s η) h) (.smul s (.whiskerRight η h))
  | km1_left_eq (i : I) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.whiskerLeft (OneMor.up i μ) (.gen (.dot i (W.addRoot μ i))))
          (.gen (.crossing i i μ)))
        (.add (.comp (.gen (.crossing i i μ))
            (.whiskerRight (.gen (.dot i μ)) (OneMor.up i (W.addRoot μ i))))
          (.id (OneMor.upUp i i μ)))
  | km1_right_eq (i : I) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing i i μ))
          (.whiskerLeft (OneMor.up i μ) (.gen (.dot i (W.addRoot μ i)))))
        (.add (.comp (.whiskerRight (.gen (.dot i μ)) (OneMor.up i (W.addRoot μ i)))
            (.gen (.crossing i i μ)))
          (.id (OneMor.upUp i i μ)))
  | km1_left_ne {i j : I} (hne : i ≠ j) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.whiskerLeft (OneMor.up i μ) (.gen (.dot j (W.addRoot μ i))))
          (.gen (.crossing j i μ)))
        (.comp (.gen (.crossing j i μ))
          (.whiskerRight (.gen (.dot j μ)) (OneMor.upSwap i j μ)))
  | km1_right_ne {i j : I} (hne : i ≠ j) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing j i μ))
          (.whiskerLeft (OneMor.up j μ)
            ((TwoExpr.gen (.dot i (W.addRoot μ j))).castCod (W.addRoot_comm μ i j).symm)))
        (.comp (.whiskerRight (.gen (.dot i μ)) (OneMor.up j (W.addRoot μ i)))
          (.gen (.crossing j i μ)))
  | km2_eq (i : I) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing i i μ)) (.gen (.crossing i i μ)))
        (.zero (OneMor.upUp i i μ) (OneMor.upUp i i μ))
  | km2_prev {j i : I} (hprev : Q.prev j = i) (hnext : i ≠ Q.next j) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing j i μ))
          ((TwoExpr.gen (.crossing i j μ)).castCod (W.addRoot_comm μ i j).symm))
        (.add (.whiskerRight (.gen (.dot i μ)) (OneMor.up j (W.addRoot μ i)))
          (.neg (.whiskerLeft (OneMor.up i μ) (.gen (.dot j (W.addRoot μ i))))))
  | km2_next {j i : I} (hprev : Q.prev j ≠ i) (hnext : i = Q.next j) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing j i μ))
          ((TwoExpr.gen (.crossing i j μ)).castCod (W.addRoot_comm μ i j).symm))
        (.add (.whiskerLeft (OneMor.up i μ) (.gen (.dot j (W.addRoot μ i))))
          (.neg (.whiskerRight (.gen (.dot i μ)) (OneMor.up j (W.addRoot μ i)))))
  | km2_both {j i : I} (hprev : Q.prev j = i) (hnext : i = Q.next j) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing j i μ))
          ((TwoExpr.gen (.crossing i j μ)).castCod (W.addRoot_comm μ i j).symm))
        (let xL := TwoExpr.whiskerLeft (R := R) (Q := Q) (W := W)
            (OneMor.up i μ) (.gen (.dot j (W.addRoot μ i)))
         let xR := TwoExpr.whiskerRight (R := R) (Q := Q) (W := W)
            (.gen (.dot i μ)) (OneMor.up j (W.addRoot μ i))
         .add (.add (.smul (2 : R) (.comp xL xR)) (.neg (.comp xL xL))) (.neg (.comp xR xR)))
  | km2_other {j i : I} (hne : j ≠ i) (hprev : Q.prev j ≠ i) (hnext : i ≠ Q.next j)
      (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.crossing j i μ))
          ((TwoExpr.gen (.crossing i j μ)).castCod (W.addRoot_comm μ i j).symm))
        (.id (OneMor.upUp j i μ))
  | km3_prev {j i : I} (hprev : Q.prev j = i) (hnext : i ≠ Q.next j) (μ : W.Weight) :
      TwoRel R Q W
        (.add (TwoExpr.braidLeftExpr i j i μ) (.neg (TwoExpr.braidRightExpr i j i μ)))
        (.id (OneMor.up3 i j i μ))
  | km3_next {j i : I} (hprev : Q.prev j ≠ i) (hnext : i = Q.next j) (μ : W.Weight) :
      TwoRel R Q W
        (.add (TwoExpr.braidLeftExpr i j i μ) (.neg (TwoExpr.braidRightExpr i j i μ)))
        (.neg (.id (OneMor.up3 i j i μ)))
  | km3_both {j i : I} (hprev : Q.prev j = i) (hnext : i = Q.next j) (μ : W.Weight) :
      TwoRel R Q W
        (.add (TwoExpr.braidLeftExpr i j i μ) (.neg (TwoExpr.braidRightExpr i j i μ)))
        (let xR := (TwoExpr.whiskerRight (R := R) (Q := Q) (W := W)
            (.gen (.dot i μ)) (OneMor.upUp i j (W.addRoot μ i))).cast
            (OneMor.ext rfl) (OneMor.ext rfl)
         let xM := (TwoExpr.whiskerLeft (R := R) (Q := Q) (W := W)
            (OneMor.up i μ) (.whiskerRight (.gen (.dot j (W.addRoot μ i)))
              (OneMor.up i (W.addRoot (W.addRoot μ i) j)))).cast
            (OneMor.ext rfl) (OneMor.ext rfl)
         let xL := (TwoExpr.whiskerLeft (R := R) (Q := Q) (W := W)
            (OneMor.upUp j i μ) (.gen (.dot i (W.addRoot (W.addRoot μ i) j)))).cast
            (OneMor.ext rfl) (OneMor.ext rfl)
         .add (.add (.smul (2 : R) xM) (.neg xL)) (.neg xR))
  | km3_other {k j i : I} (h : i ≠ k ∨ (Q.prev j ≠ i ∧ i ≠ Q.next j)) (μ : W.Weight) :
      TwoRel R Q W (TwoExpr.braidLeftExpr k j i μ) (TwoExpr.braidRightExpr k j i μ)
  | right_zigzag_E (i : I) (μ : W.Weight) :
      TwoRel R Q W
        (.comp
          ((TwoExpr.whiskerRight (.gen (.rightCup i μ)) (OneMor.up i μ)).cast
            (OneMor.id_comp _) (OneMor.ext rfl))
          ((TwoExpr.whiskerLeft (OneMor.up i μ) (.gen (.rightCap i (W.addRoot μ i)))).cast
            rfl (OneMor.comp_id _)))
        (.id (OneMor.up i μ))
  | right_zigzag_F (i : I) (μ : W.Weight) :
      TwoRel R Q W
        (.comp
          ((TwoExpr.whiskerLeft (OneMor.down i μ) (.gen (.rightCup i (W.subRoot μ i)))).cast
            (OneMor.comp_id _) (OneMor.ext rfl))
          ((TwoExpr.whiskerRight (.gen (.rightCap i μ)) (OneMor.down i μ)).cast
            rfl (OneMor.id_comp _)))
        (.id (OneMor.down i μ))
  | inv_ne_right_left {i j : I} (hne : j ≠ i) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (TwoExpr.rightCrossingExpr i j μ) (.gen (.leftCrossing i j hne μ)))
        (.id (OneMor.downUp i j μ))
  | inv_ne_left_right {i j : I} (hne : j ≠ i) (μ : W.Weight) :
      TwoRel R Q W
        (.comp (.gen (.leftCrossing i j hne μ)) (TwoExpr.rightCrossingExpr i j μ))
        (.id (OneMor.upDown j i μ))
  | inv_neg_FE (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0) :
      TwoRel R Q W
        (.add (.comp (.gen (.leftCrossingDiag i μ)) (TwoExpr.rightCrossingDiagExpr i μ))
          (TwoExpr.finSum (-W.pairing i μ).toNat fun r ↦
            .comp (.gen (.invCap i μ h r))
              (.comp (.gen (.rightCup i μ))
                (.whiskerRight (TwoExpr.dotPow i μ r.val) (OneMor.downTo i μ)))))
        (.id (OneMor.FE i μ))
  | inv_neg_EF (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0) :
      TwoRel R Q W
        (.comp (TwoExpr.rightCrossingDiagExpr i μ) (.gen (.leftCrossingDiag i μ)))
        (.id (OneMor.EF i μ))
  | inv_neg_cross_cap (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
      (r : Fin (-W.pairing i μ).toNat) :
      TwoRel R Q W
        (.comp (TwoExpr.rightCrossingDiagExpr i μ) (.gen (.invCap i μ h r)))
        (.zero (OneMor.EF i μ) (OneMor.id μ))
  | inv_neg_cup_cross (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
      (r : Fin (-W.pairing i μ).toNat) :
      TwoRel R Q W
        (.comp (.comp (.gen (.rightCup i μ))
            (.whiskerRight (TwoExpr.dotPow i μ r.val) (OneMor.downTo i μ)))
          (.gen (.leftCrossingDiag i μ)))
        (.zero (OneMor.id μ) (OneMor.EF i μ))
  | inv_neg_cup_cap (i : I) (μ : W.Weight) (h : W.pairing i μ ≤ 0)
      (r s : Fin (-W.pairing i μ).toNat) :
      TwoRel R Q W
        (.comp (.comp (.gen (.rightCup i μ))
            (.whiskerRight (TwoExpr.dotPow i μ r.val) (OneMor.downTo i μ)))
          (.gen (.invCap i μ h s)))
        (if r = s then .id (OneMor.id μ) else .zero (OneMor.id μ) (OneMor.id μ))
  | inv_pos_EF (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ) :
      TwoRel R Q W
        (.add (.comp (TwoExpr.rightCrossingDiagExpr i μ) (.gen (.leftCrossingDiag i μ)))
          (TwoExpr.finSum (W.pairing i μ).toNat fun r ↦
            .comp (.comp (.whiskerLeft (OneMor.down i μ) (TwoExpr.dotPowTo i μ r.val))
                (.gen (.rightCap i μ)))
              (.gen (.invCup i μ h r))))
        (.id (OneMor.EF i μ))
  | inv_pos_FE (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ) :
      TwoRel R Q W
        (.comp (.gen (.leftCrossingDiag i μ)) (TwoExpr.rightCrossingDiagExpr i μ))
        (.id (OneMor.FE i μ))
  | inv_pos_cross_cap (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
      (r : Fin (W.pairing i μ).toNat) :
      TwoRel R Q W
        (.comp (.gen (.leftCrossingDiag i μ))
          (.comp (.whiskerLeft (OneMor.down i μ) (TwoExpr.dotPowTo i μ r.val))
            (.gen (.rightCap i μ))))
        (.zero (OneMor.FE i μ) (OneMor.id μ))
  | inv_pos_cup_cross (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
      (r : Fin (W.pairing i μ).toNat) :
      TwoRel R Q W
        (.comp (.gen (.invCup i μ h r)) (TwoExpr.rightCrossingDiagExpr i μ))
        (.zero (OneMor.id μ) (OneMor.FE i μ))
  | inv_pos_cup_cap (i : I) (μ : W.Weight) (h : 0 ≤ W.pairing i μ)
      (r s : Fin (W.pairing i μ).toNat) :
      TwoRel R Q W
        (.comp (.gen (.invCup i μ h r))
          (.comp (.whiskerLeft (OneMor.down i μ) (TwoExpr.dotPowTo i μ s.val))
            (.gen (.rightCap i μ))))
        (if r = s then .id (OneMor.id μ) else .zero (OneMor.id μ) (OneMor.id μ))

end CategoryTheory.KacMoody
