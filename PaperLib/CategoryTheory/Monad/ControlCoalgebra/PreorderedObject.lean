module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Preordered Objects, Posetal Objects, and Lax Equalizers

This module develops preordered and posetal objects in an arbitrary category $\mathcal{C}$ and the
universal property of lax equalizers of parallel pairs into preordered objects.

An object $R \in \mathcal{C}$ is *preordered* (`PaperLib.CategoryTheory.PreorderedObject R`) if
every incoming hom-set $\mathrm{Hom}_{\mathcal{C}}(X, R)$ carries a preorder preserved by
precomposition: $g_1 \le g_2$ implies $f \gg g_1 \le f \gg g_2$. It is *posetal*
(`PaperLib.CategoryTheory.PosetalObject R`) if each hom-set preorder is antisymmetric. Both
structures are explicit data structures rather than typeclasses so that a single object $R$ can
simultaneously carry distinct orderings such as opposite or projection-induced preorders.

Given $a, b : X \longrightarrow R$ into a preordered object $(R, O)$, a morphism
$e : E \longrightarrow X$ is a *lax equalizer*
(`PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer`) if $e \gg a \le e \gg b$ and every
$q : Q \longrightarrow X$ satisfies $q \gg a \le q \gg b$ if and only if $q$ factors uniquely
through $e$. Lax equalizers are automatically monomorphisms, unique up to unique isomorphism over
$X$, realized in `Type u` by subtype inclusions $\{x : X \mid a(x) \le b(x)\} \hookrightarrow X$,
stable under pullbacks along arbitrary morphisms $\chi : B \longrightarrow Y$, and closed under
pullbacks of component lax equalizers for projection-induced preorders.

## Main declarations
- `PaperLib.CategoryTheory.PreorderedObject`, `PaperLib.CategoryTheory.PreorderedObject.Le`,
  `PaperLib.CategoryTheory.PosetalObject`,
  `PaperLib.CategoryTheory.PosetalObject.homPartialOrder`: preordered and posetal structures on an
  object `R : C` and their hom-set order API.
- `PaperLib.CategoryTheory.PreorderedObject.dual`, `PaperLib.CategoryTheory.PreorderedObject.comap`,
  `PaperLib.CategoryTheory.PreorderedObject.induced`,
  `PaperLib.CategoryTheory.PreorderedObject.inducedFamily`,
  `PaperLib.CategoryTheory.PreorderedObject.ofTypes`,
  `PaperLib.CategoryTheory.PosetalObject.ofTypes`: order-dual, pullback, binary and indexed
  projection-induced, and `Type u` constructions.
- `PaperLib.CategoryTheory.PreorderedObject.IsMonotone`: postcomposition-monotone morphisms between
  preordered objects, with identity, composition, and induced-projection monotonicity.
- `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.mono`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.lift`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.isoUnique`: universal property,
  monomorphicity, lifting API, and uniqueness up to isomorphism of lax equalizers.
- `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.pullback_comp_iff`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.isPullback_comp`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.of_isPullback_comp`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.pullback_iff`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.isPullback`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.of_isPullback`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.of_induced_pullback`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.typesSubtype`,
  `PaperLib.CategoryTheory.PreorderedObject.IsLaxEqualizer.id_of_le`: general and pointed pullback
  characterizations, projection-induced pullback composition, `Type u` subtype realization, and
  trivial lax equalizers.
- `PaperLib.CategoryTheory.PosetalObject.intNonneg_isLaxEqualizer`,
  `PaperLib.CategoryTheory.PreorderedObject.indiscreteBool`,
  `PaperLib.CategoryTheory.PreorderedObject.not_antisymm_indiscreteBool`,
  `PaperLib.CategoryTheory.PosetalObject.not_isLaxEqualizer_id_zero_int`: `[Nontrivial]` positive
  and negative witnesses.

## References

- Francis Borceux, *Handbook of Categorical Algebra*, Vol. 1, Basic Category Theory, Encyclopedia
  of Mathematics and its Applications 50, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
- Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Oxford
  University Press, 2002, doi:10.1093/oso/9780198515982.001.0001.
- G. M. Kelly, "Elementary observations on 2-categorical limits", *Bulletin of the Australian
  Mathematical Society*, 1989, doi:10.1017/s0004972700002781.
-/

public section

universe w v u

namespace PaperLib

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

namespace CategoryTheory

section PreorderedAndPosetal

variable {C : Type u} [Category.{v} C]

/-- A *preordered object* structure on `R : C` equips each incoming hom-set `X ⟶ R` with a
`Preorder` such that precomposition on the left preserves `≤`. Declared as an explicit `structure`
rather than a typeclass so that an object `R` can carry multiple preorders without diamonds. -/
@[ext]
structure PreorderedObject (R : C) where
  /-- The preorder on morphisms `X ⟶ R` for each object `X : C`. -/
  homPreorder : ∀ (X : C), Preorder (X ⟶ R)
  /-- Precomposition on the left preserves the hom-set preorder. -/
  comp_le_comp_left : ∀ {X Y : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ R},
    (homPreorder Y).le g₁ g₂ → (homPreorder X).le (f ≫ g₁) (f ≫ g₂)

namespace PreorderedObject

section Basic

variable {R : C} (O : PreorderedObject R)

/-- The order relation `(O.homPreorder X).le g₁ g₂` on incoming morphisms `g₁ g₂ : X ⟶ R`. -/
@[expose]
def Le {X : C} (g₁ g₂ : X ⟶ R) : Prop :=
  (O.homPreorder X).le g₁ g₂

lemma le_def {X : C} (g₁ g₂ : X ⟶ R) :
    O.Le g₁ g₂ = (O.homPreorder X).le g₁ g₂ :=
  rfl

@[simp]
lemma homPreorder_le {X : C} (g₁ g₂ : X ⟶ R) :
    (O.homPreorder X).le g₁ g₂ ↔ O.Le g₁ g₂ :=
  Iff.rfl

/-- Reflexivity of `PreorderedObject.Le`. -/
@[simp]
lemma le_refl {X : C} (g : X ⟶ R) : O.Le g g :=
  (O.homPreorder X).le_refl g

/-- Transitivity of `PreorderedObject.Le`. -/
lemma le_trans {X : C} {g₁ g₂ g₃ : X ⟶ R} (h₁₂ : O.Le g₁ g₂) (h₂₃ : O.Le g₂ g₃) :
    O.Le g₁ g₃ :=
  (O.homPreorder X).le_trans g₁ g₂ g₃ h₁₂ h₂₃

/-- Precomposition monotonicity for `PreorderedObject.Le`. -/
lemma le_comp_left {X Y : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ R} (h : O.Le g₁ g₂) :
    O.Le (f ≫ g₁) (f ≫ g₂) :=
  O.comp_le_comp_left f h

/-- Two `PreorderedObject` structures on `R` are equal iff they induce the same `Le` relation on
all incoming morphisms. -/
lemma eq_iff_le_iff {O₁ O₂ : PreorderedObject R} :
    O₁ = O₂ ↔ ∀ {X : C} (g₁ g₂ : X ⟶ R), O₁.Le g₁ g₂ ↔ O₂.Le g₁ g₂ :=
  ⟨fun h _ _ _ ↦ h ▸ Iff.rfl,
   fun h ↦ PreorderedObject.ext (funext fun _ ↦ Preorder.ext fun g₁ g₂ ↦ h g₁ g₂)⟩

end Basic

end PreorderedObject

/-- A *posetal object* structure on `R : C` is a `PreorderedObject R` whose preorder on every
incoming hom-set `X ⟶ R` is antisymmetric, hence a `PartialOrder`. -/
@[ext]
structure PosetalObject (R : C) extends PreorderedObject R where
  /-- Antisymmetry of the hom-set preorder on `X ⟶ R`. -/
  le_antisymm : ∀ {X : C} {g₁ g₂ : X ⟶ R},
    (homPreorder X).le g₁ g₂ → (homPreorder X).le g₂ g₁ → g₁ = g₂

namespace PosetalObject

variable {R : C} (O : PosetalObject R)

/-- The `PartialOrder` on incoming morphisms `X ⟶ R` induced by `O : PosetalObject R`. -/
@[expose, instance_reducible]
def homPartialOrder (X : C) : PartialOrder (X ⟶ R) where
  __ := O.homPreorder X
  le_antisymm _ _ h₁₂ h₂₁ := O.le_antisymm h₁₂ h₂₁

lemma homPartialOrder_def (X : C) :
    O.homPartialOrder X =
      { __ := O.homPreorder X
        le_antisymm := fun _ _ h₁₂ h₂₁ ↦ O.le_antisymm h₁₂ h₂₁ } :=
  rfl

lemma homPartialOrder_le (X : C) (g₁ g₂ : X ⟶ R) :
    (O.homPartialOrder X).le g₁ g₂ ↔ O.Le g₁ g₂ :=
  Iff.rfl

@[simp]
lemma toPreorderedObject_homPartialOrder (X : C) :
    (O.homPartialOrder X).toPreorder = O.homPreorder X :=
  rfl

/-- Antisymmetry phrased in terms of `PreorderedObject.Le`. -/
lemma eq_of_le_of_le {X : C} {g₁ g₂ : X ⟶ R} (h₁₂ : O.Le g₁ g₂) (h₂₁ : O.Le g₂ g₁) :
    g₁ = g₂ :=
  O.le_antisymm h₁₂ h₂₁

end PosetalObject

namespace PreorderedObject

section Constructions

/-- The order-dual `PreorderedObject R`, reversing the inequality on each incoming hom-set. -/
@[expose]
def dual {R : C} (O : PreorderedObject R) : PreorderedObject R where
  homPreorder X :=
    { le g₁ g₂ := O.Le g₂ g₁
      le_refl g := O.le_refl g
      le_trans _ _ _ h₁₂ h₂₃ := O.le_trans h₂₃ h₁₂ }
  comp_le_comp_left {_ _} f {_ _} h := O.comp_le_comp_left f h

lemma dual_def {R : C} (O : PreorderedObject R) :
    O.dual =
      { homPreorder := fun X ↦
          { le := fun g₁ g₂ ↦ O.Le g₂ g₁
            le_refl := fun g ↦ O.le_refl g
            le_trans := fun _ _ _ h₁₂ h₂₃ ↦ O.le_trans h₂₃ h₁₂ }
        comp_le_comp_left := fun {_ _} f {_ _} h ↦ O.comp_le_comp_left f h } :=
  rfl

@[simp, grind =]
lemma dual_le_iff {R : C} (O : PreorderedObject R) {X : C} (g₁ g₂ : X ⟶ R) :
    O.dual.Le g₁ g₂ ↔ O.Le g₂ g₁ :=
  Iff.rfl

/-- Taking the order-dual of a `PreorderedObject` twice recovers the original structure. -/
@[simp]
lemma dual_dual {R : C} (O : PreorderedObject R) : O.dual.dual = O :=
  eq_iff_le_iff.mpr fun _ _ ↦ Iff.rfl

/-- Pull back a `PreorderedObject` structure along a morphism `f : R ⟶ R'`, ordering `ξ, η : X ⟶ R`
by `O.Le (ξ ≫ f) (η ≫ f)`. -/
@[expose]
def comap {R R' : C} (O : PreorderedObject R') (f : R ⟶ R') : PreorderedObject R where
  homPreorder X := @Preorder.lift (X ⟶ R) (X ⟶ R') (O.homPreorder X) (· ≫ f)
  comp_le_comp_left {_ _} g {h₁ h₂} h := by
    change O.Le ((g ≫ h₁) ≫ f) ((g ≫ h₂) ≫ f)
    rw [assoc, assoc]
    exact O.le_comp_left g h

lemma comap_def {R R' : C} (O : PreorderedObject R') (f : R ⟶ R') :
    O.comap f =
      { homPreorder := fun X ↦ @Preorder.lift (X ⟶ R) (X ⟶ R') (O.homPreorder X) (· ≫ f)
        comp_le_comp_left := fun {_ _} g {h₁ h₂} h ↦ by
          change O.Le ((g ≫ h₁) ≫ f) ((g ≫ h₂) ≫ f)
          rw [assoc, assoc]
          exact O.le_comp_left g h } :=
  rfl

@[simp, grind =]
lemma comap_le_iff {R R' : C} (O : PreorderedObject R') (f : R ⟶ R') {X : C} (ξ η : X ⟶ R) :
    (O.comap f).Le ξ η ↔ O.Le (ξ ≫ f) (η ≫ f) :=
  Iff.rfl

@[simp]
lemma comap_id {R : C} (O : PreorderedObject R) : O.comap (𝟙 R) = O :=
  eq_iff_le_iff.mpr fun _ _ ↦ by simp only [comap_le_iff, comp_id]

lemma comap_comp {R₁ R₂ R₃ : C} (O : PreorderedObject R₃) (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
    O.comap (f ≫ g) = (O.comap g).comap f :=
  eq_iff_le_iff.mpr fun _ _ ↦ by simp only [comap_le_iff, assoc]

/-- The *projection-induced preorder* on `R` induced by morphisms `p₁ : R ⟶ R₁` and `p₂ : R ⟶ R₂`
into preordered objects `(R₁, O₁)` and `(R₂, O₂)`: `ξ ≤ η` iff `ξ ≫ p₁ ≤₁ η ≫ p₁` and
`ξ ≫ p₂ ≤₂ η ≫ p₂`. -/
@[expose]
def induced {R R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (p₁ : R ⟶ R₁) (p₂ : R ⟶ R₂) : PreorderedObject R where
  homPreorder X :=
    { le ξ η := O₁.Le (ξ ≫ p₁) (η ≫ p₁) ∧ O₂.Le (ξ ≫ p₂) (η ≫ p₂)
      le_refl ξ := ⟨O₁.le_refl (ξ ≫ p₁), O₂.le_refl (ξ ≫ p₂)⟩
      le_trans _ _ _ h₁₂ h₂₃ := ⟨O₁.le_trans h₁₂.1 h₂₃.1, O₂.le_trans h₁₂.2 h₂₃.2⟩ }
  comp_le_comp_left {_ _} f {_ _} h := by
    refine ⟨?_, ?_⟩
    · rw [assoc, assoc]
      exact O₁.le_comp_left f h.1
    · rw [assoc, assoc]
      exact O₂.le_comp_left f h.2

lemma induced_def {R R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (p₁ : R ⟶ R₁) (p₂ : R ⟶ R₂) :
    O₁.induced O₂ p₁ p₂ =
      { homPreorder := fun X ↦
          { le := fun ξ η ↦ O₁.Le (ξ ≫ p₁) (η ≫ p₁) ∧ O₂.Le (ξ ≫ p₂) (η ≫ p₂)
            le_refl := fun ξ ↦ ⟨O₁.le_refl (ξ ≫ p₁), O₂.le_refl (ξ ≫ p₂)⟩
            le_trans := fun _ _ _ h₁₂ h₂₃ ↦ ⟨O₁.le_trans h₁₂.1 h₂₃.1, O₂.le_trans h₁₂.2 h₂₃.2⟩ }
        comp_le_comp_left := fun {_ _} f {_ _} h ↦
          ⟨by rw [assoc, assoc]; exact O₁.le_comp_left f h.1,
           by rw [assoc, assoc]; exact O₂.le_comp_left f h.2⟩ } :=
  rfl

@[grind =]
lemma induced_le_iff {R R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (p₁ : R ⟶ R₁) (p₂ : R ⟶ R₂) {X : C} (ξ η : X ⟶ R) :
    (O₁.induced O₂ p₁ p₂).Le ξ η ↔ O₁.Le (ξ ≫ p₁) (η ≫ p₁) ∧ O₂.Le (ξ ≫ p₂) (η ≫ p₂) :=
  Iff.rfl

/-- The *indexed projection-induced preorder* on `R` induced by a family of morphisms
`p i : R ⟶ R_i i` into preordered objects `(R_i i, O i)`. -/
@[expose]
def inducedFamily {ι : Type w} {R : C} {R_i : ι → C} (O : ∀ i, PreorderedObject (R_i i))
    (p : ∀ i, R ⟶ R_i i) : PreorderedObject R where
  homPreorder X :=
    { le ξ η := ∀ i, (O i).Le (ξ ≫ p i) (η ≫ p i)
      le_refl ξ i := (O i).le_refl (ξ ≫ p i)
      le_trans _ _ _ h₁₂ h₂₃ i := (O i).le_trans (h₁₂ i) (h₂₃ i) }
  comp_le_comp_left {_ _} f {_ _} h i := by
    rw [assoc, assoc]
    exact (O i).le_comp_left f (h i)

lemma inducedFamily_def {ι : Type w} {R : C} {R_i : ι → C} (O : ∀ i, PreorderedObject (R_i i))
    (p : ∀ i, R ⟶ R_i i) :
    inducedFamily O p =
      { homPreorder := fun X ↦
          { le := fun ξ η ↦ ∀ i, (O i).Le (ξ ≫ p i) (η ≫ p i)
            le_refl := fun ξ i ↦ (O i).le_refl (ξ ≫ p i)
            le_trans := fun _ _ _ h₁₂ h₂₃ i ↦ (O i).le_trans (h₁₂ i) (h₂₃ i) }
        comp_le_comp_left := fun {_ _} f {_ _} h i ↦ by
          rw [assoc, assoc]
          exact (O i).le_comp_left f (h i) } :=
  rfl

lemma inducedFamily_le_iff {ι : Type w} {R : C} {R_i : ι → C} (O : ∀ i, PreorderedObject (R_i i))
    (p : ∀ i, R ⟶ R_i i) {X : C} (ξ η : X ⟶ R) :
    (inducedFamily O p).Le ξ η ↔ ∀ i, (O i).Le (ξ ≫ p i) (η ≫ p i) :=
  Iff.rfl

/-- A morphism `m : R₁ ⟶ R₂` between preordered objects is *monotone* if postcomposition with `m`
preserves `Le` on every incoming hom-set. -/
@[expose]
def IsMonotone {R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (m : R₁ ⟶ R₂) : Prop :=
  ∀ {X : C} {g₁ g₂ : X ⟶ R₁}, O₁.Le g₁ g₂ → O₂.Le (g₁ ≫ m) (g₂ ≫ m)

lemma isMonotone_def {R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (m : R₁ ⟶ R₂) :
    IsMonotone O₁ O₂ m =
      (∀ {X : C} {g₁ g₂ : X ⟶ R₁}, O₁.Le g₁ g₂ → O₂.Le (g₁ ≫ m) (g₂ ≫ m)) :=
  rfl

lemma isMonotone_iff {R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (m : R₁ ⟶ R₂) :
    IsMonotone O₁ O₂ m ↔ ∀ {X : C} {g₁ g₂ : X ⟶ R₁}, O₁.Le g₁ g₂ → O₂.Le (g₁ ≫ m) (g₂ ≫ m) :=
  Iff.rfl

/-- The identity morphism on a preordered object is monotone. -/
lemma isMonotone_id {R : C} (O : PreorderedObject R) : IsMonotone O O (𝟙 R) := by
  intro X g₁ g₂ h
  simpa only [comp_id] using h

/-- Composition of monotone morphisms between preordered objects is monotone. -/
lemma IsMonotone.comp {R₁ R₂ R₃ : C} {O₁ : PreorderedObject R₁} {O₂ : PreorderedObject R₂}
    {O₃ : PreorderedObject R₃} {m₁ : R₁ ⟶ R₂} {m₂ : R₂ ⟶ R₃}
    (hm₁ : IsMonotone O₁ O₂ m₁) (hm₂ : IsMonotone O₂ O₃ m₂) :
    IsMonotone O₁ O₃ (m₁ ≫ m₂) := by
  intro X g₁ g₂ h
  rw [← assoc, ← assoc]
  exact hm₂ (hm₁ h)

/-- A morphism `f : R ⟶ R'` is monotone from `O.comap f` to `O`. -/
lemma isMonotone_comap {R R' : C} (O : PreorderedObject R') (f : R ⟶ R') :
    IsMonotone (O.comap f) O f :=
  fun {_} {_ _} h ↦ h

/-- The first projection `p₁ : R ⟶ R₁` is monotone with respect to `O₁.induced O₂ p₁ p₂`. -/
lemma isMonotone_induced_fst {R R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (p₁ : R ⟶ R₁) (p₂ : R ⟶ R₂) :
    IsMonotone (O₁.induced O₂ p₁ p₂) O₁ p₁ :=
  fun {_} {_ _} h ↦ h.1

/-- The second projection `p₂ : R ⟶ R₂` is monotone with respect to `O₁.induced O₂ p₁ p₂`. -/
lemma isMonotone_induced_snd {R R₁ R₂ : C} (O₁ : PreorderedObject R₁) (O₂ : PreorderedObject R₂)
    (p₁ : R ⟶ R₁) (p₂ : R ⟶ R₂) :
    IsMonotone (O₁.induced O₂ p₁ p₂) O₂ p₂ :=
  fun {_} {_ _} h ↦ h.2

/-- Every projection `p i : R ⟶ R_i i` is monotone with respect to `inducedFamily O p`. -/
lemma isMonotone_inducedFamily {ι : Type w} {R : C} {R_i : ι → C}
    (O : ∀ i, PreorderedObject (R_i i)) (p : ∀ i, R ⟶ R_i i) (i : ι) :
    IsMonotone (inducedFamily O p) (O i) (p i) :=
  fun {_} {_ _} h ↦ h i

end Constructions

end PreorderedObject

end PreorderedAndPosetal

section OfTypes

/-- Pointwise `PreorderedObject` structure on a preordered type `α` in the category `Type u`. -/
@[expose]
def PreorderedObject.ofTypes (α : Type u) [Preorder α] : PreorderedObject (C := Type u) α where
  homPreorder X :=
    { le g₁ g₂ := ∀ x : X, g₁ x ≤ g₂ x
      le_refl g x := _root_.le_refl (g x)
      le_trans _ _ _ h₁₂ h₂₃ x := _root_.le_trans (h₁₂ x) (h₂₃ x) }
  comp_le_comp_left {_ _} f {_ _} h x := h (f x)

lemma PreorderedObject.ofTypes_def (α : Type u) [Preorder α] :
    PreorderedObject.ofTypes α =
      { homPreorder := fun X ↦
          { le := fun g₁ g₂ ↦ ∀ x : X, g₁ x ≤ g₂ x
            le_refl := fun g x ↦ _root_.le_refl (g x)
            le_trans := fun _ _ _ h₁₂ h₂₃ x ↦ _root_.le_trans (h₁₂ x) (h₂₃ x) }
        comp_le_comp_left := fun {_ _} f {_ _} h x ↦ h (f x) } :=
  rfl

lemma PreorderedObject.ofTypes_le_iff (α : Type u) [Preorder α] {X : Type u} (g₁ g₂ : X ⟶ α) :
    (PreorderedObject.ofTypes α).Le g₁ g₂ ↔ ∀ x : X, g₁ x ≤ g₂ x :=
  Iff.rfl

/-- Pointwise `PosetalObject` structure on a partially ordered type `α` in the category `Type u`. -/
@[expose]
def PosetalObject.ofTypes (α : Type u) [PartialOrder α] : PosetalObject (C := Type u) α :=
  { toPreorderedObject := PreorderedObject.ofTypes α
    le_antisymm := fun {_} {_ _} h₁₂ h₂₁ ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ _root_.le_antisymm (h₁₂ x) (h₂₁ x) }

lemma PosetalObject.ofTypes_def (α : Type u) [PartialOrder α] :
    PosetalObject.ofTypes α =
      { toPreorderedObject := PreorderedObject.ofTypes α
        le_antisymm := fun {_} {_ _} h₁₂ h₂₁ ↦
          ConcreteCategory.hom_ext _ _ fun x ↦ _root_.le_antisymm (h₁₂ x) (h₂₁ x) } :=
  rfl

@[simp]
lemma PosetalObject.toPreorderedObject_ofTypes (α : Type u) [PartialOrder α] :
    (PosetalObject.ofTypes α).toPreorderedObject = PreorderedObject.ofTypes α :=
  rfl

lemma PosetalObject.ofTypes_le_iff (α : Type u) [PartialOrder α] {X : Type u} (g₁ g₂ : X ⟶ α) :
    (PosetalObject.ofTypes α).Le g₁ g₂ ↔ ∀ x : X, g₁ x ≤ g₂ x :=
  Iff.rfl

end OfTypes

section LaxEqualizer

namespace PreorderedObject

variable {C : Type u} [Category.{v} C]

/-- Given a preordered object `(R, O)` and parallel morphisms `a b : X ⟶ R`, a morphism `e : E ⟶ X`
is a *lax equalizer* of `(a, b)` if `e ≫ a ≤ e ≫ b` and every `q : Q ⟶ X` satisfies `q ≫ a ≤ q ≫ b`
if and only if `q` factors uniquely through `e`. -/
@[expose]
def IsLaxEqualizer {R X E : C} (O : PreorderedObject R) (a b : X ⟶ R) (e : E ⟶ X) : Prop :=
  O.Le (e ≫ a) (e ≫ b) ∧ ∀ {Q : C} (q : Q ⟶ X), O.Le (q ≫ a) (q ≫ b) ↔ ∃! u : Q ⟶ E, u ≫ e = q

lemma isLaxEqualizer_def {R X E : C} (O : PreorderedObject R) (a b : X ⟶ R) (e : E ⟶ X) :
    O.IsLaxEqualizer a b e =
      (O.Le (e ≫ a) (e ≫ b) ∧
        ∀ {Q : C} (q : Q ⟶ X), O.Le (q ≫ a) (q ≫ b) ↔ ∃! u : Q ⟶ E, u ≫ e = q) :=
  rfl

lemma isLaxEqualizer_iff {R X E : C} (O : PreorderedObject R) (a b : X ⟶ R) (e : E ⟶ X) :
    O.IsLaxEqualizer a b e ↔
      O.Le (e ≫ a) (e ≫ b) ∧
        ∀ {Q : C} (q : Q ⟶ X), O.Le (q ≫ a) (q ≫ b) ↔ ∃! u : Q ⟶ E, u ≫ e = q :=
  Iff.rfl

namespace IsLaxEqualizer

section General

variable {R X E : C} {O : PreorderedObject R} {a b : X ⟶ R} {e : E ⟶ X}

/-- A lax equalizer `e : E ⟶ X` satisfies the defining inequality `e ≫ a ≤ e ≫ b`. -/
lemma le (he : O.IsLaxEqualizer a b e) : O.Le (e ≫ a) (e ≫ b) :=
  he.1

/-- Equivalence characterization of morphisms factoring through a lax equalizer. -/
lemma factor_iff (he : O.IsLaxEqualizer a b e) {Q : C} (q : Q ⟶ X) :
    O.Le (q ≫ a) (q ≫ b) ↔ ∃! u : Q ⟶ E, u ≫ e = q :=
  he.2 q

/-- Unique existence of a lift through a lax equalizer for any `q : Q ⟶ X` with `q ≫ a ≤ q ≫ b`. -/
lemma existsUnique_lift (he : O.IsLaxEqualizer a b e) {Q : C} (q : Q ⟶ X)
    (hq : O.Le (q ≫ a) (q ≫ b)) :
    ∃! u : Q ⟶ E, u ≫ e = q :=
  (he.2 q).mp hq

/-- Any morphism factoring through a lax equalizer `e` satisfies `q ≫ a ≤ q ≫ b`. -/
lemma le_of_fac (he : O.IsLaxEqualizer a b e) {Q : C} {u : Q ⟶ E} {q : Q ⟶ X} (hu : u ≫ e = q) :
    O.Le (q ≫ a) (q ≫ b) := by
  subst hu
  rw [assoc, assoc]
  exact O.le_comp_left u he.le

/-- Every lax equalizer morphism `e : E ⟶ X` is automatically a monomorphism. -/
lemma mono (he : O.IsLaxEqualizer a b e) : Mono e where
  right_cancellation {Q} u₁ u₂ hu := by
    have hq : O.Le ((u₂ ≫ e) ≫ a) ((u₂ ≫ e) ≫ b) := he.le_of_fac rfl
    obtain ⟨u, _, huniq⟩ := he.existsUnique_lift (u₂ ≫ e) hq
    exact (huniq u₁ hu).trans (huniq u₂ rfl).symm

/-- Morphisms into the domain `E` of a lax equalizer `e : E ⟶ X` are determined by postcomposition
with `e`. -/
lemma hom_ext (he : O.IsLaxEqualizer a b e) {Q : C} {u₁ u₂ : Q ⟶ E} (h : u₁ ≫ e = u₂ ≫ e) :
    u₁ = u₂ :=
  let _ := he.mono
  (cancel_mono e).mp h

/-- The canonical lift `Q ⟶ E` of a morphism `q : Q ⟶ X` satisfying `q ≫ a ≤ q ≫ b` into a lax
equalizer `e : E ⟶ X`. -/
noncomputable def lift (he : O.IsLaxEqualizer a b e) {Q : C} (q : Q ⟶ X)
    (hq : O.Le (q ≫ a) (q ≫ b)) : Q ⟶ E :=
  (he.existsUnique_lift q hq).exists.choose

@[reassoc (attr := simp)]
lemma fac (he : O.IsLaxEqualizer a b e) {Q : C} (q : Q ⟶ X) (hq : O.Le (q ≫ a) (q ≫ b)) :
    he.lift q hq ≫ e = q :=
  (he.existsUnique_lift q hq).exists.choose_spec

/-- Uniqueness of the lift into a lax equalizer. -/
lemma lift_unique (he : O.IsLaxEqualizer a b e) {Q : C} (q : Q ⟶ X)
    (hq : O.Le (q ≫ a) (q ≫ b)) (u : Q ⟶ E) (hu : u ≫ e = q) :
    u = he.lift q hq :=
  he.hom_ext (hu.trans (he.fac q hq).symm)

/-- Transport a lax equalizer along an isomorphism `i : E' ≅ E` compatible with the maps to `X`. -/
lemma ofIso (he : O.IsLaxEqualizer a b e) {E' : C} {e' : E' ⟶ X} (i : E' ≅ E)
    (hi : i.hom ≫ e = e') : O.IsLaxEqualizer a b e' := by
  subst hi
  refine ⟨?_, fun {Q} q ↦ ?_⟩
  · rw [assoc, assoc]
    exact O.le_comp_left i.hom he.le
  · rw [he.factor_iff]
    constructor
    · rintro ⟨u, rfl, huniq⟩
      refine ⟨u ≫ i.inv, by simp only [assoc, Iso.inv_hom_id_assoc], fun v hv ↦ ?_⟩
      have hvi : (v ≫ i.hom) ≫ e = u ≫ e := by simpa only [assoc] using hv
      rw [← huniq (v ≫ i.hom) hvi, assoc, i.hom_inv_id, comp_id]
    · rintro ⟨v, rfl, _⟩
      have hve : O.Le (((v ≫ i.hom) ≫ e) ≫ a) (((v ≫ i.hom) ≫ e) ≫ b) := he.le_of_fac rfl
      simpa only [assoc] using he.existsUnique_lift ((v ≫ i.hom) ≫ e) hve

/-- Any two lax equalizers `e₁ : E₁ ⟶ X` and `e₂ : E₂ ⟶ X` of the same pair `(a, b)` are canonically
isomorphic over `X`. -/
noncomputable def isoUnique {E₁ E₂ : C} {e₁ : E₁ ⟶ X} {e₂ : E₂ ⟶ X}
    (he₁ : O.IsLaxEqualizer a b e₁) (he₂ : O.IsLaxEqualizer a b e₂) : E₁ ≅ E₂ where
  hom := he₂.lift e₁ he₁.le
  inv := he₁.lift e₂ he₂.le
  hom_inv_id := he₁.hom_ext (by simp only [assoc, fac, id_comp])
  inv_hom_id := he₂.hom_ext (by simp only [assoc, fac, id_comp])

@[reassoc (attr := simp)]
lemma isoUnique_hom_comp {E₁ E₂ : C} {e₁ : E₁ ⟶ X} {e₂ : E₂ ⟶ X}
    (he₁ : O.IsLaxEqualizer a b e₁) (he₂ : O.IsLaxEqualizer a b e₂) :
    (he₁.isoUnique he₂).hom ≫ e₂ = e₁ :=
  he₂.fac e₁ he₁.le

@[reassoc (attr := simp)]
lemma isoUnique_inv_comp {E₁ E₂ : C} {e₁ : E₁ ⟶ X} {e₂ : E₂ ⟶ X}
    (he₁ : O.IsLaxEqualizer a b e₁) (he₂ : O.IsLaxEqualizer a b e₂) :
    (he₁.isoUnique he₂).inv ≫ e₁ = e₂ :=
  he₁.fac e₂ he₂.le

/-- Any isomorphism `i : E₁ ≅ E₂` over `X` (`i.hom ≫ e₂ = e₁`) between two lax equalizers of
`(a, b)` equals `he₁.isoUnique he₂`. -/
lemma isoUnique_unique {E₁ E₂ : C} {e₁ : E₁ ⟶ X} {e₂ : E₂ ⟶ X}
    (he₁ : O.IsLaxEqualizer a b e₁) (he₂ : O.IsLaxEqualizer a b e₂)
    (i : E₁ ≅ E₂) (hi : i.hom ≫ e₂ = e₁) :
    i = he₁.isoUnique he₂ :=
  Iso.ext (he₂.lift_unique e₁ he₁.le i.hom hi)

/-- If `a ≤ b` globally on `X`, then the identity morphism `𝟙 X` is a lax equalizer of `(a, b)`. -/
lemma id_of_le (hab : O.Le a b) : O.IsLaxEqualizer a b (𝟙 X) := by
  refine ⟨by simpa only [id_comp] using hab, fun {Q} q ↦ ?_⟩
  refine ⟨fun _ ↦ ⟨q, comp_id q, fun u hu ↦ by simpa only [comp_id] using hu⟩, ?_⟩
  rintro ⟨_, rfl, _⟩
  simpa only [comp_id] using O.le_comp_left _ hab

end General

section Pullbacks

variable {R : C} {O : PreorderedObject R}

/-- If `rpos : Rpos ⟶ R` is the target positivity lax equalizer of `(terminal.from R ≫ zeroR, 𝟙 R)`
and `s : S ⟶ B` is a lax equalizer of `(terminal.from B ≫ zeroR, χ)`, then `s` fits into a pullback
square `IsPullback s g χ rpos`. -/
lemma isPullback [HasTerminal C] {zeroR : ⊤_ C ⟶ R} {Rpos : C} {rpos : Rpos ⟶ R}
    (hrpos : O.IsLaxEqualizer (terminal.from R ≫ zeroR) (𝟙 R) rpos)
    {B S : C} {χ : B ⟶ R} {s : S ⟶ B}
    (hs : O.IsLaxEqualizer (terminal.from B ≫ zeroR) χ s) :
    ∃ g : S ⟶ Rpos, IsPullback s g χ rpos := by
  have hs_le : O.Le ((s ≫ χ) ≫ (terminal.from R ≫ zeroR)) ((s ≫ χ) ≫ 𝟙 R) := by
    simpa only [assoc, terminal.comp_from_assoc, comp_id] using hs.le
  refine ⟨hrpos.lift (s ≫ χ) hs_le, ?_⟩
  have hw : CommSq s (hrpos.lift (s ≫ χ) hs_le) χ rpos := ⟨(hrpos.fac (s ≫ χ) hs_le).symm⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk hw.w ?_ ?_ ?_ ?_)
  · intro c
    have hc_rpos : O.Le ((c.fst ≫ χ) ≫ (terminal.from R ≫ zeroR)) ((c.fst ≫ χ) ≫ 𝟙 R) :=
      hrpos.le_of_fac c.condition.symm
    have hc_B : O.Le (c.fst ≫ (terminal.from B ≫ zeroR)) (c.fst ≫ χ) := by
      simpa only [assoc, terminal.comp_from_assoc, comp_id] using hc_rpos
    exact hs.lift c.fst hc_B
  · intro c
    exact hs.fac c.fst _
  · intro c
    apply hrpos.hom_ext
    rw [assoc, hrpos.fac, hs.fac_assoc, c.condition]
  · intro c m hm₁ _
    exact hs.lift_unique c.fst _ m hm₁

/-- Conversely, if `rpos : Rpos ⟶ R` is the target positivity lax equalizer of
`(terminal.from R ≫ zeroR, 𝟙 R)` and `IsPullback s g χ rpos`, then `s : S ⟶ B` is a lax equalizer of
`(terminal.from B ≫ zeroR, χ)`. -/
lemma of_isPullback [HasTerminal C] {zeroR : ⊤_ C ⟶ R} {Rpos : C} {rpos : Rpos ⟶ R}
    (hrpos : O.IsLaxEqualizer (terminal.from R ≫ zeroR) (𝟙 R) rpos)
    {B S : C} {χ : B ⟶ R} {s : S ⟶ B} {g : S ⟶ Rpos}
    (hpb : IsPullback s g χ rpos) :
    O.IsLaxEqualizer (terminal.from B ≫ zeroR) χ s := by
  have hs_rpos : O.Le ((s ≫ χ) ≫ (terminal.from R ≫ zeroR)) ((s ≫ χ) ≫ 𝟙 R) :=
    hrpos.le_of_fac hpb.w.symm
  refine ⟨by simpa only [assoc, terminal.comp_from_assoc, comp_id] using hs_rpos, fun {Q} q ↦ ?_⟩
  constructor
  · intro hq
    have hq_rpos : O.Le ((q ≫ χ) ≫ (terminal.from R ≫ zeroR)) ((q ≫ χ) ≫ 𝟙 R) := by
      simpa only [assoc, terminal.comp_from_assoc, comp_id] using hq
    let v : Q ⟶ Rpos := hrpos.lift (q ≫ χ) hq_rpos
    have hv : q ≫ χ = v ≫ rpos := (hrpos.fac (q ≫ χ) hq_rpos).symm
    refine ⟨hpb.lift q v hv, hpb.lift_fst q v hv, fun u hu ↦ hpb.hom_ext ?_ ?_⟩
    · exact hu.trans (hpb.lift_fst q v hv).symm
    · apply hrpos.hom_ext
      have hu' : u ≫ s = q := hu
      rw [hpb.lift_snd, ← hv, ← hu', assoc, ← hpb.w, assoc]
  · rintro ⟨u, rfl, _⟩
    have hfac : (u ≫ g) ≫ rpos = (u ≫ s) ≫ χ := by rw [assoc, ← hpb.w, assoc]
    have hu_rpos : O.Le (((u ≫ s) ≫ χ) ≫ (terminal.from R ≫ zeroR)) (((u ≫ s) ≫ χ) ≫ 𝟙 R) :=
      hrpos.le_of_fac hfac
    simpa only [assoc, terminal.comp_from_assoc, comp_id] using hu_rpos

/-- Pullback characterization of the safe subobject: when `rpos : Rpos ⟶ R` is the lax equalizer of
`(terminal.from R ≫ zeroR, 𝟙 R)`, a morphism `s : S ⟶ B` is a lax equalizer of
`(terminal.from B ≫ zeroR, χ)` if and only if `s` is a pullback of `rpos` along `χ`. -/
theorem pullback_iff [HasTerminal C] {zeroR : ⊤_ C ⟶ R} {Rpos : C} {rpos : Rpos ⟶ R}
    (hrpos : O.IsLaxEqualizer (terminal.from R ≫ zeroR) (𝟙 R) rpos)
    {B S : C} (χ : B ⟶ R) (s : S ⟶ B) :
    O.IsLaxEqualizer (terminal.from B ≫ zeroR) χ s ↔ ∃ g : S ⟶ Rpos, IsPullback s g χ rpos :=
  ⟨isPullback hrpos, fun ⟨_, hpb⟩ ↦ of_isPullback hrpos hpb⟩

/-- Given a projection-induced preorder `O₁.induced O₂ p₁ p₂` on `R`, if `e₁ : A₁ ⟶ E` is a lax
equalizer of `(a ≫ p₁, b ≫ p₁)` and `e₂ : A₂ ⟶ E` is a lax equalizer of `(a ≫ p₂, b ≫ p₂)`, then
the diagonal `q₁ ≫ e₁` of any pullback square `IsPullback q₁ q₂ e₁ e₂` is a lax equalizer of
`(a, b)`. -/
theorem of_induced_pullback {R₁ R₂ E A A₁ A₂ : C}
    {O₁ : PreorderedObject R₁} {O₂ : PreorderedObject R₂} {p₁ : R ⟶ R₁} {p₂ : R ⟶ R₂}
    {a b : E ⟶ R} {e₁ : A₁ ⟶ E} {e₂ : A₂ ⟶ E} {q₁ : A ⟶ A₁} {q₂ : A ⟶ A₂}
    (he₁ : O₁.IsLaxEqualizer (a ≫ p₁) (b ≫ p₁) e₁)
    (he₂ : O₂.IsLaxEqualizer (a ≫ p₂) (b ≫ p₂) e₂)
    (hpb : IsPullback q₁ q₂ e₁ e₂) :
    (O₁.induced O₂ p₁ p₂).IsLaxEqualizer a b (q₁ ≫ e₁) := by
  refine ⟨?_, fun {Q} q ↦ ?_⟩
  · rw [induced_le_iff]
    refine ⟨?_, ?_⟩
    · simpa only [assoc] using O₁.le_comp_left q₁ he₁.le
    · rw [hpb.w]
      simpa only [assoc] using O₂.le_comp_left q₂ he₂.le
  · rw [induced_le_iff]
    constructor
    · rintro ⟨hq₁, hq₂⟩
      have hq₁' : O₁.Le (q ≫ (a ≫ p₁)) (q ≫ (b ≫ p₁)) := by simpa only [assoc] using hq₁
      have hq₂' : O₂.Le (q ≫ (a ≫ p₂)) (q ≫ (b ≫ p₂)) := by simpa only [assoc] using hq₂
      let u₁ : Q ⟶ A₁ := he₁.lift q hq₁'
      let u₂ : Q ⟶ A₂ := he₂.lift q hq₂'
      have hu : u₁ ≫ e₁ = u₂ ≫ e₂ := (he₁.fac q hq₁').trans (he₂.fac q hq₂').symm
      refine ⟨hpb.lift u₁ u₂ hu, ?_, fun w hw ↦ hpb.hom_ext ?_ ?_⟩
      · dsimp only
        rw [hpb.lift_fst_assoc, he₁.fac]
      · apply he₁.hom_ext
        have hw' : w ≫ q₁ ≫ e₁ = q := hw
        rw [assoc, hw', hpb.lift_fst, he₁.fac]
      · apply he₂.hom_ext
        have hw' : w ≫ q₁ ≫ e₁ = q := hw
        rw [assoc, ← hpb.w, hw', hpb.lift_snd, he₂.fac]
    · rintro ⟨w, rfl, _⟩
      refine ⟨?_, ?_⟩
      · simpa only [assoc] using O₁.le_comp_left (w ≫ q₁) he₁.le
      · rw [hpb.w]
        simpa only [assoc] using O₂.le_comp_left (w ≫ q₂) he₂.le

end Pullbacks

section Types

/-- In `Type u`, for morphisms `a b : X ⟶ α` into a preordered type `α`, the subtype inclusion
`↾Subtype.val : {x : X // a x ≤ b x} ⟶ X` is a lax equalizer of `(a, b)`. -/
theorem typesSubtype {α X : Type u} [Preorder α] (a b : X ⟶ α) :
    (PreorderedObject.ofTypes α).IsLaxEqualizer a b
      (↾(Subtype.val : {x : X // a x ≤ b x} → X)) := by
  refine ⟨fun x ↦ x.2, fun {Q} q ↦ ?_⟩
  rw [ofTypes_le_iff]
  constructor
  · intro hq
    refine ⟨↾fun y ↦ ⟨q y, hq y⟩, rfl, fun u hu ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_⟩
    exact Subtype.ext (types_congr_hom hu y)
  · rintro ⟨u, rfl, _⟩ y
    exact (u y).2

end Types

end IsLaxEqualizer

end PreorderedObject

end LaxEqualizer

section Witnesses

/-- Positive `[Nontrivial]` witness: in `Type 0`, the non-negative integers `{n : ℤ // 0 ≤ n}` form
the lax equalizer of `0` and `𝟙 ℤ` with respect to `PosetalObject.ofTypes ℤ`. -/
theorem PosetalObject.intNonneg_isLaxEqualizer :
    Nontrivial ℤ ∧ Nontrivial {n : ℤ // 0 ≤ n} ∧
      (PosetalObject.ofTypes ℤ).toPreorderedObject.IsLaxEqualizer
        (↾Function.const ℤ (0 : ℤ)) (𝟙 ℤ) (↾(Subtype.val : {n : ℤ // 0 ≤ n} → ℤ)) :=
  ⟨inferInstance, ⟨⟨0, le_rfl⟩, ⟨1, by decide⟩, by decide⟩,
   PreorderedObject.IsLaxEqualizer.typesSubtype (↾Function.const ℤ (0 : ℤ)) (𝟙 ℤ)⟩

/-- The indiscrete `PreorderedObject` structure on `Bool` in `Type 0`, relating every pair of
morphisms `X ⟶ Bool`. -/
@[expose]
def PreorderedObject.indiscreteBool : PreorderedObject (C := Type 0) Bool where
  homPreorder X :=
    { le _ _ := True
      le_refl _ := trivial
      le_trans _ _ _ _ _ := trivial }
  comp_le_comp_left {_ _} _ {_ _} _ := trivial

lemma PreorderedObject.indiscreteBool_def :
    PreorderedObject.indiscreteBool =
      { homPreorder := fun X ↦
          { le := fun _ _ ↦ True
            le_refl := fun _ ↦ trivial
            le_trans := fun _ _ _ _ _ ↦ trivial }
        comp_le_comp_left := fun {_ _} _ {_ _} _ ↦ trivial } :=
  rfl

@[simp, grind =]
lemma PreorderedObject.indiscreteBool_le_iff {X : Type 0} (g₁ g₂ : X ⟶ Bool) :
    PreorderedObject.indiscreteBool.Le g₁ g₂ ↔ True :=
  Iff.rfl

/-- Negative `[Nontrivial]` witness: `PreorderedObject.indiscreteBool` on `Bool` is not
antisymmetric, so it cannot be extended to a `PosetalObject` with the same `homPreorder`. -/
theorem PreorderedObject.not_antisymm_indiscreteBool :
    Nontrivial Bool ∧
      ¬ ∃ P : PosetalObject (C := Type 0) Bool,
          P.toPreorderedObject = PreorderedObject.indiscreteBool := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨P, hP⟩
  have hle₁ : P.Le (↾fun _ : Bool ↦ false) (↾fun _ : Bool ↦ true) := by
    rw [hP]
    trivial
  have hle₂ : P.Le (↾fun _ : Bool ↦ true) (↾fun _ : Bool ↦ false) := by
    rw [hP]
    trivial
  have heq := P.eq_of_le_of_le hle₁ hle₂
  exact Bool.false_ne_true (types_congr_hom heq true)

/-- Negative `[Nontrivial]` witness: the identity `𝟙 ℤ` is not a lax equalizer of `0` and `𝟙 ℤ`
with respect to `PosetalObject.ofTypes ℤ` because `-1 < 0`. -/
theorem PosetalObject.not_isLaxEqualizer_id_zero_int :
    Nontrivial ℤ ∧
      ¬ (PosetalObject.ofTypes ℤ).toPreorderedObject.IsLaxEqualizer
          (↾Function.const ℤ (0 : ℤ)) (𝟙 ℤ) (𝟙 ℤ) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hle := h.le
  rw [id_comp, id_comp, PosetalObject.toPreorderedObject_ofTypes,
    PreorderedObject.ofTypes_le_iff] at hle
  have hneg := hle (-1)
  change (0 : ℤ) ≤ -1 at hneg
  exact absurd hneg (by decide)

end Witnesses

end CategoryTheory

end PaperLib
