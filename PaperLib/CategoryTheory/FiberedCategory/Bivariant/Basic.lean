module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Fulton–MacPherson Bivariant Theories

This module develops the categorical foundation for Fulton–MacPherson bivariant theories on an
arbitrary category `C` equipped with a class of independent squares
(`PaperLib.CategoryTheory.IndependentSquares`) and a class of confined morphisms
(`PaperLib.CategoryTheory.IsConfinedClass`). Both ungraded set-valued bivariant theories
(`PaperLib.CategoryTheory.BivariantSetTheory`) and `ℤ`-graded abelian-group-valued bivariant
theories (`PaperLib.CategoryTheory.BivariantTheory`) are formulated with explicit composition and
degree-addition witnesses so that all compatibility and unit axioms hold with strictly identical
types and zero dependent-type casts.

## Main definitions
- `PaperLib.CategoryTheory.IndependentSquares`,
  `PaperLib.CategoryTheory.IndependentSquares.allPullbacks`,
  `PaperLib.CategoryTheory.IndependentSquares.allCommSq`,
  `PaperLib.CategoryTheory.IndependentSquares.pullbacksTopIsoOrRightMono`: classes of independent
  squares.
- `PaperLib.CategoryTheory.IsConfinedClass`: morphism properties containing identities and closed
  under composition and base change across independent squares.
- `PaperLib.CategoryTheory.BivariantSetTheory`, `PaperLib.CategoryTheory.BivariantTheory`,
  `PaperLib.CategoryTheory.BivariantTheory.degreeZero`,
  `PaperLib.CategoryTheory.BivariantTheory.toSigmaSetTheory`: ungraded set-valued and `ℤ`-graded
  abelian-group-valued Fulton–MacPherson bivariant theories.
- `PaperLib.CategoryTheory.BivariantSetTheory.cohomologyFunctor`,
  `PaperLib.CategoryTheory.BivariantTheory.cohomologyFunctor`,
  `PaperLib.CategoryTheory.BivariantSetTheory.homologyMap`,
  `PaperLib.CategoryTheory.BivariantTheory.homologyMap`,
  `PaperLib.CategoryTheory.BivariantSetTheory.pushforwardImage`,
  `PaperLib.CategoryTheory.BivariantTheory.pushforwardImage`: associated contravariant cohomology
  functors, covariant homology maps over a terminal object, and pushforward images into `B(𝟙 Y)`.
- `PaperLib.CategoryTheory.GrothendieckSetTrans`, `PaperLib.CategoryTheory.GrothendieckTrans`,
  `PaperLib.CategoryTheory.GrothendieckSetTrans.toNatTrans`,
  `PaperLib.CategoryTheory.GrothendieckTrans.toCohomologyNatTrans`: Grothendieck transformations
  and induced natural transformations on associated cohomology and homology.
- `PaperLib.CategoryTheory.BivariantSetSubtheory`, `PaperLib.CategoryTheory.BivariantSubtheory`,
  `PaperLib.CategoryTheory.BivariantSetSubtheory.toBivariantSetTheory`,
  `PaperLib.CategoryTheory.BivariantSubtheory.toBivariantTheory`,
  `PaperLib.CategoryTheory.BivariantTheory.constantCommRing`,
  `PaperLib.CategoryTheory.BivariantTheory.constantInt`: bivariant subtheories, induced bivariant
  theories, injective Grothendieck inclusions, and concrete nontrivial constant degree-zero
  bivariant theories.

## Main results
- `PaperLib.CategoryTheory.IndependentSquares.exists_indep_not_transpose`: concrete witness on
  `Type` of an independent pullback square whose transpose is not independent.
- `PaperLib.CategoryTheory.isConfinedClass_iff`,
  `PaperLib.CategoryTheory.isConfinedClass_allPullbacks_isomorphisms`,
  `PaperLib.CategoryTheory.isConfinedClass_allPullbacks_monomorphisms`: characterizations and
  canonical examples of confined morphism classes.

## References
- W. Fulton and R. MacPherson, *Categorical framework for the study of singular spaces*, Memoirs
  of the American Mathematical Society **31** (1981), no. 243, DOI: `10.1090/memo/0243`.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, New York, 1998,
  DOI: `10.1007/978-1-4612-1700-8`.
-/

public section

universe w w' w'' v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Opposite

/-! ### Independent squares and confined morphisms -/

section IndependentAndConfined

/-- A class of independent commutative squares in a category `C`, following Fulton–MacPherson:
squares `(g', f', f, g)` with top `g' : X' ⟶ X`, left `f' : X' ⟶ Y'`, right `f : X ⟶ Y`, and
bottom `g : Y' ⟶ Y` (matching `CommSq` and `IsPullback`), closed under horizontal and vertical
pasting and containing all horizontal and vertical identity squares. -/
structure IndependentSquares (C : Type u) [Category.{v} C] where
  /-- Set of bottom morphisms `g : Y' ⟶ Y` completing `(g', f', f)` to an independent square. -/
  mem : ∀ ⦃X' X Y' Y : C⦄, (X' ⟶ X) → (X' ⟶ Y') → (X ⟶ Y) → Set (Y' ⟶ Y)
  /-- Every independent square commutes (`g' ≫ f = f' ≫ g`). -/
  comm : ∀ {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
    g ∈ mem g' f' f → CommSq g' f' f g
  /-- Horizontal pasting of two independent squares is independent. -/
  horiz_paste : ∀ {X'' X' X Y'' Y' Y : C} {h' : X'' ⟶ X'} {g' : X' ⟶ X}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} {h : Y'' ⟶ Y'} {g : Y' ⟶ Y},
    h ∈ mem h' f'' f' → g ∈ mem g' f' f → (h ≫ g) ∈ mem (h' ≫ g') f'' f
  /-- Vertical pasting of two independent squares is independent. -/
  vert_paste : ∀ {X' X Y' Y Z' Z : C} {h'' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {h' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} {h : Z' ⟶ Z},
    h' ∈ mem h'' f' f → h ∈ mem h' g' g → h ∈ mem h'' (f' ≫ g') (f ≫ g)
  /-- Every square with horizontal identities `(𝟙 X, f, f, 𝟙 Y)` is independent. -/
  id_horiz : ∀ {X Y : C} (f : X ⟶ Y), (𝟙 Y) ∈ mem (𝟙 X) f f
  /-- Every square with vertical identities `(f, 𝟙 X, 𝟙 Y, f)` is independent. -/
  id_vert : ∀ {X Y : C} (f : X ⟶ Y), f ∈ mem f (𝟙 X) (𝟙 Y)

namespace IndependentSquares

section

variable {C : Type u} [Category.{v} C]

/-- Predicate selecting independent squares `(top, left, right, bottom)`. -/
@[expose] def prop (indep : IndependentSquares C) {X' X Y' Y : C}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop :=
  g ∈ indep.mem g' f' f

/-- Two classes of independent squares coincide if and only if they select the same squares. -/
@[ext] theorem ext {I₁ I₂ : IndependentSquares C}
    (h : ∀ {X' X Y' Y : C} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y),
      I₁.prop g' f' f g ↔ I₂.prop g' f' f g) : I₁ = I₂ := by
  cases I₁; cases I₂; congr; funext X' X Y' Y g' f' f; exact Set.ext (fun g ↦ h g' f' f g)

/-- Underlying commutativity identity `g' ≫ f = f' ≫ g` of an independent square. -/
@[reassoc] theorem w {indep : IndependentSquares C} {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) : g' ≫ f = f' ≫ g := (indep.comm sq).w

variable (C) in
/-- The class of independent squares consisting of all pullback (Cartesian) squares in `C`. -/
@[expose] def allPullbacks : IndependentSquares C where
  mem _ _ _ _ g' f' f := { g | IsPullback g' f' f g }
  comm sq := sq.toCommSq
  horiz_paste sq₁ sq₂ := sq₁.paste_horiz sq₂
  vert_paste sq₁ sq₂ := sq₁.paste_vert sq₂
  id_horiz f := IsPullback.id_horiz f
  id_vert f := IsPullback.id_vert f

theorem allPullbacks_prop_def {X' X Y' Y : C}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (allPullbacks C).prop g' f' f g = IsPullback g' f' f g := rfl

@[simp, grind =] theorem allPullbacks_prop {X' X Y' Y : C}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (allPullbacks C).prop g' f' f g ↔ IsPullback g' f' f g := Iff.rfl

variable (C) in
/-- The class of independent squares consisting of all commutative squares in `C`. -/
@[expose] def allCommSq : IndependentSquares C where
  mem _ _ _ _ g' f' f := { g | CommSq g' f' f g }
  comm sq := sq
  horiz_paste sq₁ sq₂ := sq₁.horiz_comp sq₂
  vert_paste sq₁ sq₂ := sq₁.vert_comp sq₂
  id_horiz _ := ⟨by simp⟩
  id_vert _ := ⟨by simp⟩

theorem allCommSq_prop_def {X' X Y' Y : C}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (allCommSq C).prop g' f' f g = CommSq g' f' f g := rfl

@[simp, grind =] theorem allCommSq_prop {X' X Y' Y : C}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (allCommSq C).prop g' f' f g ↔ CommSq g' f' f g := Iff.rfl

variable (C) in
/-- Asymmetric class of independent squares in `C` consisting of pullback squares `(g', f', f, g)`
whose top morphism `g'` is an isomorphism or whose right morphism `f` is a monomorphism. Unlike
`allPullbacks C`, this class need not be closed under transposition. -/
@[expose] def pullbacksTopIsoOrRightMono : IndependentSquares C where
  mem _ _ _ _ g' f' f := { g | IsPullback g' f' f g ∧ (IsIso g' ∨ Mono f) }
  comm sq := sq.1.toCommSq
  horiz_paste {_ _ _ _ _ _} {_ g' _ f' f _ g} sq₁ sq₂ := by
    refine ⟨sq₁.1.paste_horiz sq₂.1, ?_⟩
    rcases sq₂.2 with hg' | hmf
    · rcases sq₁.2 with hh' | hmf'
      · exact Or.inl inferInstance
      · refine Or.inr ⟨fun {T} a b hab ↦ ?_⟩
        let k : T ⟶ _ := (b ≫ inv g') ≫ f'
        have hw : a ≫ f = k ≫ g := by rw [hab]; simp [k, Category.assoc, ← sq₂.1.w]
        have hl : sq₂.1.lift a k hw = b ≫ inv g' := (cancel_mono f').mp (sq₂.1.lift_snd a k hw)
        calc
          a = sq₂.1.lift a k hw ≫ g' := (sq₂.1.lift_fst a k hw).symm
          _ = b ≫ inv g' ≫ g' := by rw [hl, Category.assoc]
          _ = b := by simp
    · exact Or.inr hmf
  vert_paste sq₁ sq₂ := by
    refine ⟨sq₁.1.paste_vert sq₂.1, ?_⟩
    rcases sq₁.2 with hh'' | hmf
    · exact Or.inl hh''
    · rcases sq₂.2 with hh' | hmg
      · exact Or.inl sq₁.1.isIso_fst_of_isIso
      · exact Or.inr (mono_comp _ _)
  id_horiz _ := ⟨IsPullback.id_horiz _, Or.inl inferInstance⟩
  id_vert _ := ⟨IsPullback.id_vert _, Or.inr inferInstance⟩

@[simp, grind =] theorem pullbacksTopIsoOrRightMono_prop {X' X Y' Y : C}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (pullbacksTopIsoOrRightMono C).prop g' f' f g ↔
      IsPullback g' f' f g ∧ (IsIso g' ∨ Mono f) := Iff.rfl

end

/-- Concrete witness on `Type` showing that the transpose of an independent pullback square need
not be independent: `(𝟙 PEmpty, f', f, g)` with `f' : PEmpty ⟶ Bool`, `f : PEmpty ⟶ PUnit`, and
`g : Bool ⟶ PUnit` is independent in `pullbacksTopIsoOrRightMono Type`, whereas its transpose
`(f', 𝟙 PEmpty, g, f)` is a pullback square that is not independent. -/
theorem exists_indep_not_transpose :
    ∃ (indep : IndependentSquares Type) (X' X Y' Y : Type)
      (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y),
      IsPullback g' f' f g ∧ indep.prop g' f' f g ∧ ¬ indep.prop f' g' g f := by
  let f' : PEmpty ⟶ Bool := TypeCat.ofHom PEmpty.elim
  let f : PEmpty ⟶ PUnit := TypeCat.ofHom PEmpty.elim
  let g : Bool ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit
  have hpb : IsPullback (𝟙 PEmpty) f' f g :=
    IsPullback.mk' (by ext ⟨⟩) (fun _ φ _ _ _ ↦ by ext x; exact (φ x).elim)
      (fun _ a _ _ ↦ ⟨a, Category.comp_id a, by ext x; exact (a x).elim⟩)
  refine ⟨pullbacksTopIsoOrRightMono Type, PEmpty, PEmpty, Bool, PUnit, 𝟙 PEmpty, f', f, g,
    hpb, ⟨hpb, Or.inl inferInstance⟩, ?_⟩
  rintro ⟨_, h_iso | h_mono⟩
  · exact ((inv f') true).elim
  · let t₁ : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ true
    let t₂ : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ false
    have ht : t₁ ≫ g = t₂ ≫ g := by ext ⟨⟩
    exact Bool.noConfusion (types_congr_hom ((cancel_mono g).mp ht) PUnit.unit)

end IndependentSquares

/-- Typeclass asserting that `W : MorphismProperty C` is a class of *confined morphisms* with
respect to `indep : IndependentSquares C`, meaning `W` contains identities, is closed under
composition (`W.IsMultiplicative`), and is stable under base change across squares in `indep`. -/
class IsConfinedClass {C : Type u} [Category.{v} C]
    (indep : IndependentSquares C) (W : MorphismProperty C) : Prop where
  /-- Confined morphisms contain all identities and are closed under composition. -/
  isMultiplicative : W.IsMultiplicative := by infer_instance
  /-- Confined morphisms are stable under base change across independent squares. -/
  baseChange : ∀ {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
    indep.prop g' f' f g → W f → W f'

section ConfinedAPI

variable {C : Type u} [Category.{v} C]

/-- Characterization of confined morphism classes by multiplicativity and base-change stability. -/
@[grind =] theorem isConfinedClass_iff (indep : IndependentSquares C)
    (W : MorphismProperty C) :
    IsConfinedClass indep W ↔
      W.IsMultiplicative ∧
        ∀ ⦃X' X Y' Y : C⦄ ⦃g' : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y' ⟶ Y⦄,
          indep.prop g' f' f g → W f → W f' :=
  ⟨fun h ↦ ⟨h.isMultiplicative, fun _ _ _ _ _ _ _ _ sq hf ↦ h.baseChange sq hf⟩,
    fun ⟨hm, hbc⟩ ↦ { isMultiplicative := hm, baseChange := fun sq hf ↦ hbc sq hf }⟩

namespace IsConfinedClass

/-- Every identity morphism belongs to a confined morphism class. -/
theorem id_mem (indep : IndependentSquares C) (W : MorphismProperty C)
    [h : IsConfinedClass indep W] (X : C) : W (𝟙 X) :=
  @MorphismProperty.id_mem _ _ W h.isMultiplicative.toContainsIdentities X

/-- Composition of two confined morphisms is confined. -/
theorem comp_mem (indep : IndependentSquares C) (W : MorphismProperty C)
    [h : IsConfinedClass indep W] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : W f) (hg : W g) : W (f ≫ g) :=
  @MorphismProperty.comp_mem _ _ W h.isMultiplicative.toIsStableUnderComposition _ _ _ f g hf hg

/-- Base change of a confined morphism across an independent square is confined. -/
theorem of_indep {indep : IndependentSquares C} {W : MorphismProperty C}
    [h : IsConfinedClass indep W] {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) (hf : W f) : W f' := h.baseChange sq hf

end IsConfinedClass

/-- The class `⊤` of all morphisms is confined with respect to any class of independent squares. -/
instance instIsConfinedClassTop (indep : IndependentSquares C) :
    IsConfinedClass indep (⊤ : MorphismProperty C) where
  baseChange _ _ := trivial

/-- Any multiplicative morphism property stable under pullback base change is confined with respect
to `IndependentSquares.allPullbacks C`. -/
instance instIsConfinedClassAllPullbacks (W : MorphismProperty C)
    [W.IsMultiplicative] [W.IsStableUnderBaseChange] :
    IsConfinedClass (IndependentSquares.allPullbacks C) W where
  baseChange sq hf := W.of_isPullback sq hf

/-- Isomorphisms form a confined morphism class with respect to `allPullbacks C`. -/
theorem isConfinedClass_allPullbacks_isomorphisms :
    IsConfinedClass (IndependentSquares.allPullbacks C) (MorphismProperty.isomorphisms C) :=
  inferInstance

/-- Monomorphisms form a confined morphism class with respect to `allPullbacks C`. -/
theorem isConfinedClass_allPullbacks_monomorphisms :
    IsConfinedClass (IndependentSquares.allPullbacks C) (MorphismProperty.monomorphisms C) :=
  inferInstance

end ConfinedAPI

end IndependentAndConfined

/-! ### Fulton–MacPherson bivariant theories -/

section BivariantTheories

/-- An ungraded set-valued Fulton–MacPherson bivariant theory on a category `C` with respect to
confined morphisms `W` and independent squares `indep`. Composition equalities are passed
explicitly as `Prop` witnesses so every axiom equates terms of identical types without casts. -/
structure BivariantSetTheory (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) where
  /-- Set `B(X ⟶ Y)` assigned to each morphism `f : X ⟶ Y`. -/
  val : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Type w
  /-- Bivariant product along `f ≫ g = fg`. -/
  prod : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z},
    f ≫ g = fg → val f → val g → val fg
  /-- Bivariant pushforward along a confined morphism `f` (`W f`) with `f ≫ g = fg`. -/
  pushforward : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z},
    W f → f ≫ g = fg → val fg → val g
  /-- Bivariant pullback along an independent square `(g', f', f, g)`. -/
  pullback : ∀ {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
    indep.prop g' f' f g → val f → val f'
  /-- Multiplicative unit `1_X ∈ B(𝟙 X)` for each object `X`. -/
  unit : ∀ (X : C), val (𝟙 X)
  /-- Pushforward along an identity morphism is the identity map. -/
  pushforward_id : ∀ {X Y : C} (hX : W (𝟙 X)) {f : X ⟶ Y} (α : val f),
    pushforward hX (Category.id_comp f) α = α
  /-- Pullback along a horizontal identity square is the identity map. -/
  pullback_id : ∀ {X Y : C} {f : X ⟶ Y} (sq : indep.prop (𝟙 X) f f (𝟙 Y)) (α : val f),
    pullback sq α = α
  /-- Associativity of the bivariant product ($A_1$). -/
  prod_assoc : ∀ {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh)
    (α : val f) (β : val g) (γ : val h),
    prod hfgh₁ (prod hfg α β) γ = prod hfgh₂ α (prod hgh β γ)
  /-- Functoriality of pushforward under composition of confined morphisms ($A_2$). -/
  pushforward_comp : ∀ {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hf : W f) (hg : W g) (hfg : W (f ≫ g))
    (hgh : g ≫ h = gh) (hfgh₁ : (f ≫ g) ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) (α : val fgh),
    pushforward hfg hfgh₁ α = pushforward hg hgh (pushforward hf hfgh₂ α)
  /-- Contravariant functoriality of pullback under horizontal pasting ($A_3$). -/
  pullback_comp : ∀ {X'' X' X Y'' Y' Y : C} {h' : X'' ⟶ X'} {g' : X' ⟶ X}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} {h : Y'' ⟶ Y'} {g : Y' ⟶ Y}
    (sq₁ : indep.prop h' f'' f' h) (sq₂ : indep.prop g' f' f g)
    (sq₁₂ : indep.prop (h' ≫ g') f'' f (h ≫ g)) (α : val f),
    pullback sq₁₂ α = pullback sq₁ (pullback sq₂ α)
  /-- Compatibility of bivariant pushforward and product ($A_{12}$). -/
  pushforward_prod : ∀ {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hf : W f) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) (α : val fg) (β : val h),
    pushforward hf hfgh₂ (prod hfgh₁ α β) = prod hgh (pushforward hf hfg α) β
  /-- Compatibility of bivariant pullback and product under vertical pasting ($A_{13}$). -/
  pullback_prod : ∀ {X' X Y' Y Z' Z : C} {h'' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {h' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} {h : Z' ⟶ Z} {fg : X ⟶ Z} {fg' : X' ⟶ Z'}
    (sq₁ : indep.prop h'' f' f h') (sq₂ : indep.prop h' g' g h)
    (sq₁₂ : indep.prop h'' fg' fg h) (hfg : f ≫ g = fg) (hfg' : f' ≫ g' = fg')
    (α : val f) (β : val g),
    pullback sq₁₂ (prod hfg α β) = prod hfg' (pullback sq₁ α) (pullback sq₂ β)
  /-- Commutativity of bivariant pushforward and pullback ($A_{23}$). -/
  pushforward_pullback : ∀ {X' X Y' Y Z' Z : C} {h'' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {h' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} {h : Z' ⟶ Z} {fg : X ⟶ Z} {fg' : X' ⟶ Z'},
    indep.prop h'' f' f h' → ∀ (sq₂ : indep.prop h' g' g h)
    (sq₁₂ : indep.prop h'' fg' fg h) (hf : W f) (hf' : W f')
    (hfg : f ≫ g = fg) (hfg' : f' ≫ g' = fg') (α : val fg),
    pushforward hf' hfg' (pullback sq₁₂ α) = pullback sq₂ (pushforward hf hfg α)
  /-- Bivariant projection formula ($A_{123}$). -/
  projection_formula : ∀ {X' X Y' Y Z : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {h : Y ⟶ Z} {gh : Y' ⟶ Z} {fh : X ⟶ Z} {f'gh : X' ⟶ Z}
    (sq : indep.prop g' f' f g) (hg : W g) (hg' : W g')
    (hgh : g ≫ h = gh) (hfh : f ≫ h = fh)
    (hf'gh : f' ≫ gh = f'gh) (hg'fh : g' ≫ fh = f'gh) (α : val f) (β : val gh),
    pushforward hg' hg'fh (prod hf'gh (pullback sq α) β) = prod hfh α (pushforward hg hgh β)
  /-- Right multiplicative unit law `α • 1_Y = α`. -/
  prod_unit_right : ∀ {X Y : C} {f : X ⟶ Y} (α : val f), prod (Category.comp_id f) α (unit Y) = α
  /-- Left multiplicative unit law `1_X • β = β`. -/
  prod_unit_left : ∀ {X Y : C} {f : X ⟶ Y} (β : val f), prod (Category.id_comp f) (unit X) β = β
  /-- Pullback of the multiplicative unit along a vertical identity square is the unit. -/
  pullback_unit : ∀ {X' X : C} {g : X' ⟶ X} (sq : indep.prop g (𝟙 X') (𝟙 X) g),
    pullback sq (unit X) = unit X'

namespace BivariantSetTheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  (B : BivariantSetTheory.{w} C W indep)

/-- Direct bivariant product into `B.val (f ≫ g)` specialized to `rfl`. -/
def mul {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (α : B.val f) (β : B.val g) : B.val (f ≫ g) :=
  B.prod rfl α β

theorem mul_def {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (α : B.val f) (β : B.val g) :
    B.mul α β = B.prod rfl α β := by rfl

@[simp, grind =] theorem mul_eq_prod {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (α : B.val f) (β : B.val g) : B.mul α β = B.prod rfl α β := by rfl

/-- Direct bivariant pushforward from `B.val (f ≫ g)` to `B.val g` specialized to `rfl`. -/
def push {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : W f) (α : B.val (f ≫ g)) : B.val g :=
  B.pushforward hf rfl α

theorem push_def {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : W f) (α : B.val (f ≫ g)) :
    B.push hf α = B.pushforward hf rfl α := by rfl

@[simp, grind =] theorem push_eq_pushforward {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : W f) (α : B.val (f ≫ g)) : B.push hf α = B.pushforward hf rfl α := by rfl

@[simp, grind =] theorem pushforward_id_eq {X Y : C} (hX : W (𝟙 X)) {f : X ⟶ Y}
    (h : 𝟙 X ≫ f = f) (α : B.val f) : B.pushforward hX h α = α := B.pushforward_id hX α

@[simp, grind =] theorem pullback_id_eq {X Y : C} {f : X ⟶ Y}
    (sq : indep.prop (𝟙 X) f f (𝟙 Y)) (α : B.val f) : B.pullback sq α = α := B.pullback_id sq α

@[simp, grind =] theorem prod_unit_right_eq {X Y : C} {f : X ⟶ Y} (h : f ≫ 𝟙 Y = f) (α : B.val f) :
    B.prod h α (B.unit Y) = α := B.prod_unit_right α

@[simp, grind =] theorem prod_unit_left_eq {X Y : C} {f : X ⟶ Y} (h : 𝟙 X ≫ f = f) (β : B.val f) :
    B.prod h (B.unit X) β = β := B.prod_unit_left β

@[simp, grind =] theorem pullback_unit_eq {X' X : C} {g : X' ⟶ X}
    (sq : indep.prop g (𝟙 X') (𝟙 X) g) : B.pullback sq (B.unit X) = B.unit X' := B.pullback_unit sq

/-- Generalized pushforward composition law allowing an arbitrary witness `f ≫ g = fg`. -/
theorem pushforward_comp' {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hf : W f) (hg : W g) (hfg_eq : f ≫ g = fg) (hfg : W fg)
    (hgh : g ≫ h = gh) (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) (α : B.val fgh) :
    B.pushforward hfg hfgh₁ α = B.pushforward hg hgh (B.pushforward hf hfgh₂ α) := by
  subst hfg_eq; exact B.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α

end BivariantSetTheory

/-- A `ℤ`-graded abelian-group-valued Fulton–MacPherson bivariant theory on a category `C` with
respect to confined morphisms `W` and independent squares `indep`. Both degree-addition and
morphism-composition equalities are passed explicitly so every axiom is cast-free. -/
structure BivariantTheory (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) where
  /-- Graded abelian group fiber `B^i(X ⟶ Y)` assigned to `i : ℤ` and `f : X ⟶ Y`. -/
  val : ℤ → ∀ ⦃X Y : C⦄, (X ⟶ Y) → Type w
  /-- Abelian group structure on each bivariant group `B^i(X ⟶ Y)`. -/
  [addCommGroup : ∀ (i : ℤ) {X Y : C} (f : X ⟶ Y), AddCommGroup (val i f)]
  /-- Bilinear product `B^i(f) →+ B^j(g) →+ B^k(fg)` along `i + j = k` and `f ≫ g = fg`. -/
  prod : ∀ {i j k : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z},
    i + j = k → f ≫ g = fg → val i f →+ val j g →+ val k fg
  /-- Additive pushforward homomorphism `B^i(fg) →+ B^i(g)` along confined `f` (`W f`). -/
  pushforward : ∀ {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z},
    W f → f ≫ g = fg → val i fg →+ val i g
  /-- Additive pullback homomorphism `B^i(f) →+ B^i(f')` along an independent square. -/
  pullback : ∀ {i : ℤ} {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
    indep.prop g' f' f g → val i f →+ val i f'
  /-- Degree-zero multiplicative unit `1_X ∈ B^0(𝟙 X)` for each object `X`. -/
  unit : ∀ (X : C), val 0 (𝟙 X)
  /-- Pushforward along an identity morphism is the identity homomorphism. -/
  pushforward_id : ∀ {i : ℤ} {X Y : C} (hX : W (𝟙 X)) {f : X ⟶ Y} (α : val i f),
    pushforward hX (Category.id_comp f) α = α
  /-- Pullback along a horizontal identity square is the identity homomorphism. -/
  pullback_id : ∀ {i : ℤ} {X Y : C} {f : X ⟶ Y} (sq : indep.prop (𝟙 X) f f (𝟙 Y)) (α : val i f),
    pullback sq α = α
  /-- Associativity of the graded bivariant product ($A_1$). -/
  prod_assoc : ∀ {i j k ij jk ijk : ℤ} {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hij : i + j = ij) (hjk : j + k = jk) (hijk₁ : ij + k = ijk) (hijk₂ : i + jk = ijk)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh)
    (α : val i f) (β : val j g) (γ : val k h),
    prod hijk₁ hfgh₁ (prod hij hfg α β) γ = prod hijk₂ hfgh₂ α (prod hjk hgh β γ)
  /-- Functoriality of pushforward under composition of confined morphisms ($A_2$). -/
  pushforward_comp : ∀ {i : ℤ} {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {gh : Y ⟶ D} {fgh : X ⟶ D} (hf : W f) (hg : W g) (hfg : W (f ≫ g))
    (hgh : g ≫ h = gh) (hfgh₁ : (f ≫ g) ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) (α : val i fgh),
    pushforward hfg hfgh₁ α = pushforward hg hgh (pushforward hf hfgh₂ α)
  /-- Contravariant functoriality of pullback under horizontal pasting ($A_3$). -/
  pullback_comp : ∀ {i : ℤ} {X'' X' X Y'' Y' Y : C} {h' : X'' ⟶ X'} {g' : X' ⟶ X}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} {h : Y'' ⟶ Y'} {g : Y' ⟶ Y}
    (sq₁ : indep.prop h' f'' f' h) (sq₂ : indep.prop g' f' f g)
    (sq₁₂ : indep.prop (h' ≫ g') f'' f (h ≫ g)) (α : val i f),
    pullback sq₁₂ α = pullback sq₁ (pullback sq₂ α)
  /-- Compatibility of graded pushforward and product ($A_{12}$). -/
  pushforward_prod : ∀ {i j k : ℤ} {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hij : i + j = k) (hf : W f) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) (α : val i fg) (β : val j h),
    pushforward hf hfgh₂ (prod hij hfgh₁ α β) = prod hij hgh (pushforward hf hfg α) β
  /-- Compatibility of graded pullback and product under vertical pasting ($A_{13}$). -/
  pullback_prod : ∀ {i j k : ℤ} {X' X Y' Y Z' Z : C} {h'' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {h' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} {h : Z' ⟶ Z} {fg : X ⟶ Z} {fg' : X' ⟶ Z'}
    (hij : i + j = k) (sq₁ : indep.prop h'' f' f h') (sq₂ : indep.prop h' g' g h)
    (sq₁₂ : indep.prop h'' fg' fg h) (hfg : f ≫ g = fg) (hfg' : f' ≫ g' = fg')
    (α : val i f) (β : val j g),
    pullback sq₁₂ (prod hij hfg α β) = prod hij hfg' (pullback sq₁ α) (pullback sq₂ β)
  /-- Commutativity of graded pushforward and pullback ($A_{23}$). -/
  pushforward_pullback : ∀ {i : ℤ} {X' X Y' Y Z' Z : C} {h'' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {h' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z} {h : Z' ⟶ Z} {fg : X ⟶ Z} {fg' : X' ⟶ Z'},
    indep.prop h'' f' f h' → ∀ (sq₂ : indep.prop h' g' g h)
    (sq₁₂ : indep.prop h'' fg' fg h) (hf : W f) (hf' : W f')
    (hfg : f ≫ g = fg) (hfg' : f' ≫ g' = fg') (α : val i fg),
    pushforward hf' hfg' (pullback sq₁₂ α) = pullback sq₂ (pushforward hf hfg α)
  /-- Graded bivariant projection formula ($A_{123}$). -/
  projection_formula : ∀ {i j k : ℤ} {X' X Y' Y Z : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {h : Y ⟶ Z} {gh : Y' ⟶ Z} {fh : X ⟶ Z} {f'gh : X' ⟶ Z}
    (hij : i + j = k) (sq : indep.prop g' f' f g) (hg : W g) (hg' : W g')
    (hgh : g ≫ h = gh) (hfh : f ≫ h = fh)
    (hf'gh : f' ≫ gh = f'gh) (hg'fh : g' ≫ fh = f'gh) (α : val i f) (β : val j gh),
    pushforward hg' hg'fh (prod hij hf'gh (pullback sq α) β) =
      prod hij hfh α (pushforward hg hgh β)
  /-- Right multiplicative unit law `α • 1_Y = α`. -/
  prod_unit_right : ∀ {i : ℤ} {X Y : C} {f : X ⟶ Y} (α : val i f),
    prod (Int.add_zero i) (Category.comp_id f) α (unit Y) = α
  /-- Left multiplicative unit law `1_X • β = β`. -/
  prod_unit_left : ∀ {i : ℤ} {X Y : C} {f : X ⟶ Y} (β : val i f),
    prod (Int.zero_add i) (Category.id_comp f) (unit X) β = β
  /-- Pullback of the degree-zero unit along a vertical identity square is the unit. -/
  pullback_unit : ∀ {X' X : C} {g : X' ⟶ X} (sq : indep.prop g (𝟙 X') (𝟙 X) g),
    pullback sq (unit X) = unit X'

attribute [instance] BivariantTheory.addCommGroup

namespace BivariantTheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  (B : BivariantTheory.{w} C W indep)

/-- Direct bilinear bivariant product into `B.val (i + j) (f ≫ g)` specialized to `rfl`. -/
def mul {i j : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    B.val i f →+ B.val j g →+ B.val (i + j) (f ≫ g) := B.prod rfl rfl

theorem mul_def {i j : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    B.mul (i := i) (j := j) (f := f) (g := g) = B.prod rfl rfl := by rfl

@[simp, grind =] theorem mul_apply {i j : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (α : B.val i f) (β : B.val j g) : B.mul α β = B.prod rfl rfl α β := by rfl

/-- Direct bivariant pushforward from `B.val i (f ≫ g)` to `B.val i g` specialized to `rfl`. -/
def push {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : W f) : B.val i (f ≫ g) →+ B.val i g :=
  B.pushforward hf rfl

theorem push_def {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : W f) :
    B.push (i := i) (g := g) hf = B.pushforward hf rfl := by rfl

@[simp, grind =] theorem push_apply {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : W f) (α : B.val i (f ≫ g)) : B.push hf α = B.pushforward hf rfl α := by rfl

@[simp, grind =] theorem pushforward_id_eq {i : ℤ} {X Y : C} (hX : W (𝟙 X)) {f : X ⟶ Y}
    (h : 𝟙 X ≫ f = f) (α : B.val i f) : B.pushforward hX h α = α := B.pushforward_id hX α

@[simp, grind =] theorem pullback_id_eq {i : ℤ} {X Y : C} {f : X ⟶ Y}
    (sq : indep.prop (𝟙 X) f f (𝟙 Y)) (α : B.val i f) : B.pullback sq α = α := B.pullback_id sq α

@[simp, grind =] theorem prod_unit_right_eq {i : ℤ} {X Y : C} {f : X ⟶ Y}
    (hi : i + 0 = i) (hf : f ≫ 𝟙 Y = f) (α : B.val i f) :
    B.prod hi hf α (B.unit Y) = α := B.prod_unit_right α

@[simp, grind =] theorem prod_unit_left_eq {i : ℤ} {X Y : C} {f : X ⟶ Y}
    (hi : 0 + i = i) (hf : 𝟙 X ≫ f = f) (β : B.val i f) :
    B.prod hi hf (B.unit X) β = β := B.prod_unit_left β

@[simp, grind =] theorem pullback_unit_eq {X' X : C} {g : X' ⟶ X}
    (sq : indep.prop g (𝟙 X') (𝟙 X) g) : B.pullback sq (B.unit X) = B.unit X' := B.pullback_unit sq

/-- Generalized graded pushforward composition law allowing an arbitrary witness `f ≫ g = fg`. -/
theorem pushforward_comp' {i : ℤ} {X Y Z D : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hf : W f) (hg : W g) (hfg_eq : f ≫ g = fg) (hfg : W fg)
    (hgh : g ≫ h = gh) (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) (α : B.val i fgh) :
    B.pushforward hfg hfgh₁ α = B.pushforward hg hgh (B.pushforward hf hfgh₂ α) := by
  subst hfg_eq; exact B.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α

/-- Degree-zero projection of a `ℤ`-graded bivariant theory as an ungraded set-valued bivariant
theory (`f ↦ B.val 0 f`). -/
@[expose] def degreeZero : BivariantSetTheory.{w} C W indep where
  val _ _ f := B.val 0 f
  prod hfg α β := B.prod (Int.add_zero 0) hfg α β
  pushforward hf hfg α := B.pushforward hf hfg α
  pullback sq α := B.pullback sq α
  unit X := B.unit X
  pushforward_id := by intro _ _ hX _ α; exact B.pushforward_id hX α
  pullback_id sq α := B.pullback_id sq α
  prod_assoc hfg hgh hfgh₁ hfgh₂ α β γ :=
    B.prod_assoc (Int.add_zero 0) (Int.add_zero 0) (Int.add_zero 0) (Int.add_zero 0)
      hfg hgh hfgh₁ hfgh₂ α β γ
  pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α := B.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α
  pullback_comp sq₁ sq₂ sq₁₂ α := B.pullback_comp sq₁ sq₂ sq₁₂ α
  pushforward_prod hf hfg hgh hfgh₁ hfgh₂ α β :=
    B.pushforward_prod (Int.add_zero 0) hf hfg hgh hfgh₁ hfgh₂ α β
  pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' α β :=
    B.pullback_prod (Int.add_zero 0) sq₁ sq₂ sq₁₂ hfg hfg' α β
  pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α :=
    B.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α
  projection_formula sq hg hg' hgh hfh hf'gh hg'fh α β :=
    B.projection_formula (Int.add_zero 0) sq hg hg' hgh hfh hf'gh hg'fh α β
  prod_unit_right α := B.prod_unit_right α
  prod_unit_left β := B.prod_unit_left β
  pullback_unit sq := B.pullback_unit sq

/-- Definitional equality for fibers of `B.degreeZero`. -/
theorem degreeZero_val {X Y : C} (f : X ⟶ Y) : B.degreeZero.val f = B.val 0 f := rfl

@[simp, grind =] theorem degreeZero_prod {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (α : B.val 0 f) (β : B.val 0 g) :
    B.degreeZero.prod hfg α β = B.prod (Int.add_zero 0) hfg α β := rfl

@[simp, grind =] theorem degreeZero_pushforward {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) (α : B.val 0 fg) :
    B.degreeZero.pushforward hf hfg α = B.pushforward hf hfg α := rfl

@[simp, grind =] theorem degreeZero_pullback {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) (α : B.val 0 f) :
    B.degreeZero.pullback sq α = B.pullback sq α := rfl

@[simp, grind =] theorem degreeZero_unit (X : C) : B.degreeZero.unit X = B.unit X := rfl

/-- Total homogeneous-element bivariant set theory `f ↦ Σ i : ℤ, B.val i f` associated to a
`ℤ`-graded bivariant theory `B`. -/
@[expose] def toSigmaSetTheory : BivariantSetTheory.{w} C W indep where
  val _ _ f := Σ i : ℤ, B.val i f
  prod hfg x y := ⟨x.1 + y.1, B.prod rfl hfg x.2 y.2⟩
  pushforward hf hfg x := ⟨x.1, B.pushforward hf hfg x.2⟩
  pullback sq x := ⟨x.1, B.pullback sq x.2⟩
  unit X := ⟨0, B.unit X⟩
  pushforward_id := by intro _ _ hX _ x; exact congrArg (Sigma.mk x.1) (B.pushforward_id hX x.2)
  pullback_id sq x := congrArg (Sigma.mk x.1) (B.pullback_id sq x.2)
  prod_assoc {_ _ _ _ _ _ _ _ _ fgh} hfg hgh hfgh₁ hfgh₂ x y z := by
    suffices ∀ m (hm : x.1 + y.1 + z.1 = m),
        (⟨x.1 + y.1 + z.1, B.prod rfl hfgh₁ (B.prod rfl hfg x.2 y.2) z.2⟩ : Σ n, B.val n fgh) =
          ⟨m, B.prod hm hfgh₁ (B.prod rfl hfg x.2 y.2) z.2⟩ from
      (this _ (Int.add_assoc x.1 y.1 z.1)).trans
        (congrArg (Sigma.mk _)
          (B.prod_assoc rfl rfl (Int.add_assoc x.1 y.1 z.1) rfl hfg hgh hfgh₁ hfgh₂ x.2 y.2 z.2))
    rintro _ rfl; rfl
  pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ x :=
    congrArg (Sigma.mk x.1) (B.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ x.2)
  pullback_comp sq₁ sq₂ sq₁₂ x := congrArg (Sigma.mk x.1) (B.pullback_comp sq₁ sq₂ sq₁₂ x.2)
  pushforward_prod hf hfg hgh hfgh₁ hfgh₂ x y :=
    congrArg (Sigma.mk (x.1 + y.1)) (B.pushforward_prod rfl hf hfg hgh hfgh₁ hfgh₂ x.2 y.2)
  pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' x y :=
    congrArg (Sigma.mk (x.1 + y.1)) (B.pullback_prod rfl sq₁ sq₂ sq₁₂ hfg hfg' x.2 y.2)
  pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' x :=
    congrArg (Sigma.mk x.1) (B.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' x.2)
  projection_formula sq hg hg' hgh hfh hf'gh hg'fh x y :=
    congrArg (Sigma.mk (x.1 + y.1))
      (B.projection_formula rfl sq hg hg' hgh hfh hf'gh hg'fh x.2 y.2)
  prod_unit_right {_ Y f} x := by
    suffices ∀ m (hm : x.1 + 0 = m),
        (⟨x.1 + 0, B.prod rfl (Category.comp_id f) x.2 (B.unit Y)⟩ : Σ n : ℤ, B.val n f) =
          ⟨m, B.prod hm (Category.comp_id f) x.2 (B.unit Y)⟩ from
      (this _ (Int.add_zero x.1)).trans (congrArg (Sigma.mk x.1) (B.prod_unit_right x.2))
    rintro _ rfl; rfl
  prod_unit_left {X _ f} x := by
    suffices ∀ m (hm : 0 + x.1 = m),
        (⟨0 + x.1, B.prod rfl (Category.id_comp f) (B.unit X) x.2⟩ : Σ n : ℤ, B.val n f) =
          ⟨m, B.prod hm (Category.id_comp f) (B.unit X) x.2⟩ from
      (this _ (Int.zero_add x.1)).trans (congrArg (Sigma.mk x.1) (B.prod_unit_left x.2))
    rintro _ rfl; rfl
  pullback_unit sq := congrArg (Sigma.mk 0) (B.pullback_unit sq)

/-- Definitional equality for fibers of `B.toSigmaSetTheory`. -/
theorem toSigmaSetTheory_val {X Y : C} (f : X ⟶ Y) :
    B.toSigmaSetTheory.val f = (Σ i : ℤ, B.val i f) := rfl

@[simp, grind =] theorem toSigmaSetTheory_prod {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (x : Σ i : ℤ, B.val i f) (y : Σ j : ℤ, B.val j g) :
    B.toSigmaSetTheory.prod hfg x y = ⟨x.1 + y.1, B.prod rfl hfg x.2 y.2⟩ := rfl

@[simp, grind =] theorem toSigmaSetTheory_pushforward {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {fg : X ⟶ Z} (hf : W f) (hfg : f ≫ g = fg) (x : Σ i : ℤ, B.val i fg) :
    B.toSigmaSetTheory.pushforward hf hfg x = ⟨x.1, B.pushforward hf hfg x.2⟩ := rfl

@[simp, grind =] theorem toSigmaSetTheory_pullback {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) (x : Σ i : ℤ, B.val i f) :
    B.toSigmaSetTheory.pullback sq x = ⟨x.1, B.pullback sq x.2⟩ := rfl

@[simp, grind =] theorem toSigmaSetTheory_unit (X : C) :
    B.toSigmaSetTheory.unit X = ⟨0, B.unit X⟩ := rfl

end BivariantTheory

end BivariantTheories

/-! ### Associated contravariant cohomology, covariant homology, and pushforward images -/

section AssociatedFunctors

namespace BivariantSetTheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  (B : BivariantSetTheory.{w} C W indep)

/-- Contravariant pullback map `B(𝟙 Y) → B(𝟙 X)` induced by `g : X ⟶ Y` via `indep.id_vert g`. -/
def cohomologyMap {X Y : C} (g : X ⟶ Y) : B.val (𝟙 Y) → B.val (𝟙 X) :=
  B.pullback (indep.id_vert g)

theorem cohomologyMap_def {X Y : C} (g : X ⟶ Y) :
    B.cohomologyMap g = B.pullback (indep.id_vert g) := by rfl

@[simp, grind =] theorem cohomologyMap_id (X : C) : B.cohomologyMap (𝟙 X) = _root_.id := by
  funext α; exact B.pullback_id (indep.id_vert (𝟙 X)) α

@[simp, grind =] theorem cohomologyMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    B.cohomologyMap (f ≫ g) = B.cohomologyMap f ∘ B.cohomologyMap g := by
  funext α; exact B.pullback_comp (indep.id_vert f) (indep.id_vert g) (indep.id_vert (f ≫ g)) α

@[simp, grind =] theorem cohomologyMap_unit {X Y : C} (g : X ⟶ Y) :
    B.cohomologyMap g (B.unit Y) = B.unit X := B.pullback_unit (indep.id_vert g)

/-- Associated contravariant cohomology functor `Cᵒᵖ ⥤ Type w` sending `op X` to `B(𝟙 X)`. -/
@[expose] def cohomologyFunctor : Cᵒᵖ ⥤ Type w where
  obj X := B.val (𝟙 X.unop)
  map g := TypeCat.ofHom (B.cohomologyMap g.unop)
  map_id X := by ext α; exact congrFun (B.cohomologyMap_id X.unop) α
  map_comp f g := by ext α; exact congrFun (B.cohomologyMap_comp g.unop f.unop) α

theorem cohomologyFunctor_obj (X : Cᵒᵖ) : B.cohomologyFunctor.obj X = B.val (𝟙 X.unop) :=
  rfl

@[simp, grind =] theorem cohomologyFunctor_map {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    B.cohomologyFunctor.map g = TypeCat.ofHom (B.cohomologyMap g.unop) := rfl

theorem cohomologyFunctor_map_apply {X Y : Cᵒᵖ} (g : X ⟶ Y) (α : B.val (𝟙 X.unop)) :
    B.cohomologyFunctor.map g α = B.cohomologyMap g.unop α := rfl

/-- Associated homology set `B_*(X) := B(X ⟶ pt)` relative to a terminal object `pt`. -/
@[expose] def homologyVal {pt : C} (hpt : Limits.IsTerminal pt) (X : C) : Type w :=
  B.val (hpt.from X)

theorem homologyVal_def {pt : C} (hpt : Limits.IsTerminal pt) (X : C) :
    B.homologyVal hpt X = B.val (hpt.from X) := rfl

/-- Covariant pushforward map `B_*(X) → B_*(Y)` induced by a confined morphism `f : X ⟶ Y`. -/
def homologyMap {pt : C} (hpt : Limits.IsTerminal pt) {X Y : C}
    (f : X ⟶ Y) (hf : W f) : B.homologyVal hpt X → B.homologyVal hpt Y :=
  B.pushforward hf (hpt.comp_from f)

theorem homologyMap_def {pt : C} (hpt : Limits.IsTerminal pt) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    B.homologyMap hpt f hf = B.pushforward hf (hpt.comp_from f) := by rfl

@[simp, grind =] theorem homologyMap_id {pt : C} (hpt : Limits.IsTerminal pt) (X : C)
    (hX : W (𝟙 X)) : B.homologyMap hpt (𝟙 X) hX = _root_.id := by
  funext α; exact B.pushforward_id_eq hX (hpt.comp_from (𝟙 X)) α

@[simp, grind =] theorem homologyMap_comp {pt : C} (hpt : Limits.IsTerminal pt) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : W f) (hg : W g) (hfg : W (f ≫ g)) :
    B.homologyMap hpt (f ≫ g) hfg = B.homologyMap hpt g hg ∘ B.homologyMap hpt f hf := by
  funext α
  exact B.pushforward_comp hf hg hfg (hpt.comp_from g) (hpt.comp_from (f ≫ g)) (hpt.comp_from f) α

/-- Pushforward map `f_* : B(X ⟶ Y) → B(𝟙 Y)` along `f ≫ 𝟙 Y = f` for a confined morphism `f`. -/
def pushforwardToId {X Y : C} (f : X ⟶ Y) (hf : W f) : B.val f → B.val (𝟙 Y) :=
  B.pushforward hf (Category.comp_id f)

theorem pushforwardToId_def {X Y : C} (f : X ⟶ Y) (hf : W f) :
    B.pushforwardToId f hf = B.pushforward hf (Category.comp_id f) := by rfl

@[simp, grind =] theorem pushforwardToId_id (X : C) (hX : W (𝟙 X)) :
    B.pushforwardToId (𝟙 X) hX = _root_.id := by
  funext α; exact B.pushforward_id_eq hX (Category.comp_id (𝟙 X)) α

/-- Image `f_*(B(X ⟶ Y)) ⊆ B(𝟙 Y)` of `pushforwardToId` for a confined morphism `f : X ⟶ Y`. -/
def pushforwardImage {X Y : C} (f : X ⟶ Y) (hf : W f) : Set (B.val (𝟙 Y)) :=
  Set.range (B.pushforwardToId f hf)

theorem pushforwardImage_def {X Y : C} (f : X ⟶ Y) (hf : W f) :
    B.pushforwardImage f hf = Set.range (B.pushforwardToId f hf) := by rfl

@[grind =] theorem mem_pushforwardImage_iff {X Y : C} (f : X ⟶ Y) (hf : W f)
    (β : B.val (𝟙 Y)) :
    β ∈ B.pushforwardImage f hf ↔ ∃ α : B.val f, B.pushforwardToId f hf α = β := Iff.rfl

@[simp, grind =] theorem pushforwardImage_id (X : C) (hX : W (𝟙 X)) :
    B.pushforwardImage (𝟙 X) hX = Set.univ := by simp [pushforwardImage]

end BivariantSetTheory

namespace BivariantTheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  (B : BivariantTheory.{w} C W indep)

/-- Contravariant cohomology homomorphism `B^j(𝟙 Y) →+ B^j(𝟙 X)` induced by `g : X ⟶ Y`. -/
def cohomologyMap (j : ℤ) {X Y : C} (g : X ⟶ Y) : B.val j (𝟙 Y) →+ B.val j (𝟙 X) :=
  B.pullback (indep.id_vert g)

theorem cohomologyMap_def (j : ℤ) {X Y : C} (g : X ⟶ Y) :
    B.cohomologyMap j g = B.pullback (indep.id_vert g) := by rfl

@[simp, grind =] theorem cohomologyMap_id (j : ℤ) (X : C) :
    B.cohomologyMap j (𝟙 X) = AddMonoidHom.id (B.val j (𝟙 X)) := by
  ext α; exact B.pullback_id (indep.id_vert (𝟙 X)) α

@[simp, grind =] theorem cohomologyMap_comp (j : ℤ) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    B.cohomologyMap j (f ≫ g) = (B.cohomologyMap j f).comp (B.cohomologyMap j g) := by
  ext α; exact B.pullback_comp (indep.id_vert f) (indep.id_vert g) (indep.id_vert (f ≫ g)) α

@[simp, grind =] theorem cohomologyMap_unit {X Y : C} (g : X ⟶ Y) :
    B.cohomologyMap 0 g (B.unit Y) = B.unit X := B.pullback_unit (indep.id_vert g)

/-- Associated contravariant cohomology functor `Cᵒᵖ ⥤ AddCommGrpCat.{w}` in degree `j`. -/
@[expose] def cohomologyFunctor (j : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj X := AddCommGrpCat.of (B.val j (𝟙 X.unop))
  map g := AddCommGrpCat.ofHom (B.cohomologyMap j g.unop)
  map_id X := by ext α; exact DFunLike.congr_fun (B.cohomologyMap_id j X.unop) α
  map_comp f g := by ext α; exact DFunLike.congr_fun (B.cohomologyMap_comp j g.unop f.unop) α

@[simp] theorem cohomologyFunctor_obj (j : ℤ) (X : Cᵒᵖ) :
    (B.cohomologyFunctor j).obj X = AddCommGrpCat.of (B.val j (𝟙 X.unop)) := rfl

@[simp] theorem cohomologyFunctor_map (j : ℤ) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    (B.cohomologyFunctor j).map g = AddCommGrpCat.ofHom (B.cohomologyMap j g.unop) := rfl

/-- Associated homology group `B_i(X) := B^{-i}(X ⟶ pt)` relative to a terminal object `pt`. -/
@[expose] def homologyVal {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) (X : C) : Type w :=
  B.val (-i) (hpt.from X)

theorem homologyVal_def {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) (X : C) :
    B.homologyVal hpt i X = B.val (-i) (hpt.from X) := rfl

/-- Abelian group structure on `B.homologyVal hpt i X`. -/
instance instAddCommGroupHomologyVal {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) (X : C) :
    AddCommGroup (B.homologyVal hpt i X) := B.addCommGroup (-i) (hpt.from X)

/-- Covariant homology homomorphism `B_i(X) →+ B_i(Y)` induced by a confined map `f : X ⟶ Y`. -/
def homologyMap {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) {X Y : C}
    (f : X ⟶ Y) (hf : W f) : B.homologyVal hpt i X →+ B.homologyVal hpt i Y :=
  B.pushforward hf (hpt.comp_from f)

theorem homologyMap_def {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) {X Y : C}
    (f : X ⟶ Y) (hf : W f) : B.homologyMap hpt i f hf = B.pushforward hf (hpt.comp_from f) := by rfl

@[simp, grind =] theorem homologyMap_id {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) (X : C)
    (hX : W (𝟙 X)) : B.homologyMap hpt i (𝟙 X) hX = AddMonoidHom.id (B.homologyVal hpt i X) := by
  ext α; exact B.pushforward_id_eq hX (hpt.comp_from (𝟙 X)) α

@[simp, grind =] theorem homologyMap_comp {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : W f) (hg : W g) (hfg : W (f ≫ g)) :
    B.homologyMap hpt i (f ≫ g) hfg =
      (B.homologyMap hpt i g hg).comp (B.homologyMap hpt i f hf) := by
  ext α
  exact B.pushforward_comp hf hg hfg (hpt.comp_from g) (hpt.comp_from (f ≫ g)) (hpt.comp_from f) α

/-- Graded pushforward homomorphism `f_* : B^i(X ⟶ Y) →+ B^i(𝟙 Y)` for a confined morphism `f`. -/
def pushforwardToId (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) : B.val i f →+ B.val i (𝟙 Y) :=
  B.pushforward hf (Category.comp_id f)

theorem pushforwardToId_def (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    B.pushforwardToId i f hf = B.pushforward hf (Category.comp_id f) := by rfl

@[simp, grind =] theorem pushforwardToId_id (i : ℤ) (X : C) (hX : W (𝟙 X)) :
    B.pushforwardToId i (𝟙 X) hX = AddMonoidHom.id (B.val i (𝟙 X)) := by
  ext α; exact B.pushforward_id_eq hX (Category.comp_id (𝟙 X)) α

/-- Underlying set image `f_*(B^i(X ⟶ Y)) ⊆ B^i(𝟙 Y)` for a confined morphism `f : X ⟶ Y`. -/
def pushforwardImage (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) : Set (B.val i (𝟙 Y)) :=
  Set.range (B.pushforwardToId i f hf)

theorem pushforwardImage_def (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    B.pushforwardImage i f hf = Set.range (B.pushforwardToId i f hf) := by rfl

@[grind =] theorem mem_pushforwardImage_iff (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f)
    (β : B.val i (𝟙 Y)) :
    β ∈ B.pushforwardImage i f hf ↔ ∃ α : B.val i f, B.pushforwardToId i f hf α = β := Iff.rfl

@[simp, grind =] theorem pushforwardImage_id (i : ℤ) (X : C) (hX : W (𝟙 X)) :
    B.pushforwardImage i (𝟙 X) hX = Set.univ := by simp [pushforwardImage]

/-- Additive subgroup image `(B.pushforwardToId i f hf).range ≤ B^i(𝟙 Y)` for confined `f`. -/
def pushforwardRange (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) : AddSubgroup (B.val i (𝟙 Y)) :=
  (B.pushforwardToId i f hf).range

theorem pushforwardRange_def (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    B.pushforwardRange i f hf = (B.pushforwardToId i f hf).range := by rfl

@[simp, grind =] theorem coe_pushforwardRange (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (B.pushforwardRange i f hf : Set (B.val i (𝟙 Y))) = B.pushforwardImage i f hf := by rfl

@[grind =] theorem mem_pushforwardRange_iff (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f)
    (β : B.val i (𝟙 Y)) :
    β ∈ B.pushforwardRange i f hf ↔ ∃ α : B.val i f, B.pushforwardToId i f hf α = β := Iff.rfl

end BivariantTheory

end AssociatedFunctors

/-! ### Grothendieck transformations -/

section GrothendieckTransformations

/-- A Grothendieck transformation between two ungraded set-valued bivariant theories `B` and `B'`,
consisting of maps `B(X ⟶ Y) → B'(X ⟶ Y)` commuting with bivariant product, pushforward, and
pullback. -/
structure GrothendieckSetTrans {C : Type u} [Category.{v} C]
    {W : MorphismProperty C} {indep : IndependentSquares C}
    (B : BivariantSetTheory.{w} C W indep) (B' : BivariantSetTheory.{w'} C W indep) where
  /-- Component map `B(f) → B'(f)` on each morphism `f : X ⟶ Y`. -/
  app : ∀ {X Y : C} (f : X ⟶ Y), B.val f → B'.val f
  /-- Compatibility with bivariant product. -/
  map_prod : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (α : B.val f) (β : B.val g),
    app fg (B.prod hfg α β) = B'.prod hfg (app f α) (app g β)
  /-- Compatibility with bivariant pushforward along confined morphisms. -/
  map_pushforward : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) (α : B.val fg),
    app g (B.pushforward hf hfg α) = B'.pushforward hf hfg (app fg α)
  /-- Compatibility with bivariant pullback across independent squares. -/
  map_pullback : ∀ {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) (α : B.val f),
    app f' (B.pullback sq α) = B'.pullback sq (app f α)

namespace GrothendieckSetTrans

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}

/-- Two Grothendieck transformations of set-valued bivariant theories are equal if and only if
their component maps agree on every morphism and element. -/
@[ext] theorem ext {B : BivariantSetTheory.{w} C W indep} {B' : BivariantSetTheory.{w'} C W indep}
    {γ₁ γ₂ : GrothendieckSetTrans B B'}
    (h : ∀ {X Y : C} (f : X ⟶ Y) (α : B.val f), γ₁.app f α = γ₂.app f α) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr; funext X Y f α; exact h f α

/-- Predicate stating that a Grothendieck set transformation preserves multiplicative units. -/
@[expose] def PreservesUnits {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B') : Prop :=
  ∀ (X : C), γ.app (𝟙 X) (B.unit X) = B'.unit X

@[grind =] theorem preservesUnits_iff {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B') :
    γ.PreservesUnits ↔ ∀ (X : C), γ.app (𝟙 X) (B.unit X) = B'.unit X := Iff.rfl

/-- Identity Grothendieck transformation on a set-valued bivariant theory `B`. -/
def id (B : BivariantSetTheory.{w} C W indep) : GrothendieckSetTrans B B where
  app _ α := α
  map_prod _ _ _ := rfl
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

@[simp, grind =] theorem id_app (B : BivariantSetTheory.{w} C W indep) {X Y : C} (f : X ⟶ Y)
    (α : B.val f) : (id B).app f α = α := by rfl

/-- Composition of Grothendieck transformations `γ : B → B'` and `γ' : B' → B''`. -/
def comp {B : BivariantSetTheory.{w} C W indep} {B' : BivariantSetTheory.{w'} C W indep}
    {B'' : BivariantSetTheory.{w''} C W indep}
    (γ' : GrothendieckSetTrans B' B'') (γ : GrothendieckSetTrans B B') :
    GrothendieckSetTrans B B'' where
  app f α := γ'.app f (γ.app f α)
  map_prod hfg α β := by rw [γ.map_prod, γ'.map_prod]
  map_pushforward hf hfg α := by rw [γ.map_pushforward, γ'.map_pushforward]
  map_pullback sq α := by rw [γ.map_pullback, γ'.map_pullback]

@[simp, grind =] theorem comp_app {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} {B'' : BivariantSetTheory.{w''} C W indep}
    (γ' : GrothendieckSetTrans B' B'') (γ : GrothendieckSetTrans B B')
    {X Y : C} (f : X ⟶ Y) (α : B.val f) : (γ'.comp γ).app f α = γ'.app f (γ.app f α) := by rfl

@[simp, grind =] theorem id_comp {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B') :
    (id B').comp γ = γ := by rfl

@[simp, grind =] theorem comp_id {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B') :
    γ.comp (id B) = γ := by rfl

/-- Associativity of composition for Grothendieck set transformations. -/
theorem comp_assoc {B₁ : BivariantSetTheory.{w} C W indep}
    {B₂ : BivariantSetTheory.{w'} C W indep} {B₃ : BivariantSetTheory.{w''} C W indep}
    {B₄ : BivariantSetTheory.{w} C W indep}
    (γ₃ : GrothendieckSetTrans B₃ B₄) (γ₂ : GrothendieckSetTrans B₂ B₃)
    (γ₁ : GrothendieckSetTrans B₁ B₂) : (γ₃.comp γ₂).comp γ₁ = γ₃.comp (γ₂.comp γ₁) := by rfl

/-- Naturality of a Grothendieck set transformation with respect to `cohomologyMap`. -/
theorem map_cohomologyMap {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B')
    {X Y : C} (g : X ⟶ Y) (α : B.val (𝟙 Y)) :
    γ.app (𝟙 X) (B.cohomologyMap g α) = B'.cohomologyMap g (γ.app (𝟙 Y) α) :=
  γ.map_pullback (indep.id_vert g) α

/-- Natural transformation `B.cohomologyFunctor ⟶ B'.cohomologyFunctor` induced by `γ`. -/
def toNatTrans {B B' : BivariantSetTheory.{w} C W indep}
    (γ : GrothendieckSetTrans B B') : B.cohomologyFunctor ⟶ B'.cohomologyFunctor where
  app X := TypeCat.ofHom (γ.app (𝟙 X.unop))
  naturality _ _ g := by ext α; exact γ.map_cohomologyMap g.unop α

@[simp, grind =] theorem toNatTrans_app {B B' : BivariantSetTheory.{w} C W indep}
    (γ : GrothendieckSetTrans B B') (X : Cᵒᵖ) :
    γ.toNatTrans.app X = TypeCat.ofHom (γ.app (𝟙 X.unop)) := by rfl

theorem toNatTrans_app_apply {B B' : BivariantSetTheory.{w} C W indep}
    (γ : GrothendieckSetTrans B B') (X : Cᵒᵖ) (α : B.val (𝟙 X.unop)) :
    γ.toNatTrans.app X α = γ.app (𝟙 X.unop) α := by rfl

/-- Naturality of a Grothendieck set transformation with respect to `homologyMap`. -/
theorem map_homologyMap {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B')
    {pt : C} (hpt : Limits.IsTerminal pt) {X Y : C} (f : X ⟶ Y) (hf : W f)
    (α : B.homologyVal hpt X) :
    γ.app (hpt.from Y) (B.homologyMap hpt f hf α) =
      B'.homologyMap hpt f hf (γ.app (hpt.from X) α) :=
  γ.map_pushforward hf (hpt.comp_from f) α

/-- Compatibility of a Grothendieck set transformation with `pushforwardToId`. -/
theorem map_pushforwardToId {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B')
    {X Y : C} (f : X ⟶ Y) (hf : W f) (α : B.val f) :
    γ.app (𝟙 Y) (B.pushforwardToId f hf α) = B'.pushforwardToId f hf (γ.app f α) :=
  γ.map_pushforward hf (Category.comp_id f) α

/-- A Grothendieck set transformation maps `B.pushforwardImage f hf` into
`B'.pushforwardImage f hf`. -/
theorem image_pushforwardImage_subset {B : BivariantSetTheory.{w} C W indep}
    {B' : BivariantSetTheory.{w'} C W indep} (γ : GrothendieckSetTrans B B')
    {X Y : C} (f : X ⟶ Y) (hf : W f) :
    γ.app (𝟙 Y) '' B.pushforwardImage f hf ⊆ B'.pushforwardImage f hf := by
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩; exact ⟨γ.app f α, (γ.map_pushforwardToId f hf α).symm⟩

end GrothendieckSetTrans

/-- A Grothendieck transformation between two `ℤ`-graded abelian-group-valued bivariant theories
`B` and `B'`, consisting of additive group homomorphisms `B^i(X ⟶ Y) →+ B'^i(X ⟶ Y)` preserving
bivariant product, pushforward, and pullback. -/
structure GrothendieckTrans {C : Type u} [Category.{v} C]
    {W : MorphismProperty C} {indep : IndependentSquares C}
    (B : BivariantTheory.{w} C W indep) (B' : BivariantTheory.{w'} C W indep) where
  /-- Component group homomorphism `B^i(f) →+ B'^i(f)` in degree `i` on `f : X ⟶ Y`. -/
  app : ∀ (i : ℤ) {X Y : C} (f : X ⟶ Y), B.val i f →+ B'.val i f
  /-- Compatibility with the graded bivariant product. -/
  map_prod : ∀ {i j k : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hij : i + j = k) (hfg : f ≫ g = fg) (α : B.val i f) (β : B.val j g),
    app k fg (B.prod hij hfg α β) = B'.prod hij hfg (app i f α) (app j g β)
  /-- Compatibility with graded bivariant pushforward along confined morphisms. -/
  map_pushforward : ∀ {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) (α : B.val i fg),
    app i g (B.pushforward hf hfg α) = B'.pushforward hf hfg (app i fg α)
  /-- Compatibility with graded bivariant pullback across independent squares. -/
  map_pullback : ∀ {i : ℤ} {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) (α : B.val i f),
    app i f' (B.pullback sq α) = B'.pullback sq (app i f α)

namespace GrothendieckTrans

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}

/-- Two Grothendieck transformations of `ℤ`-graded bivariant theories are equal if and only if
their component homomorphisms agree in every degree and on every morphism and element. -/
@[ext] theorem ext {B : BivariantTheory.{w} C W indep} {B' : BivariantTheory.{w'} C W indep}
    {γ₁ γ₂ : GrothendieckTrans B B'}
    (h : ∀ (i : ℤ) {X Y : C} (f : X ⟶ Y) (α : B.val i f), γ₁.app i f α = γ₂.app i f α) :
    γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr; funext i X Y f; ext α; exact h i f α

/-- Predicate stating that a graded Grothendieck transformation preserves degree-zero units. -/
@[expose] def PreservesUnits {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B') : Prop :=
  ∀ (X : C), γ.app 0 (𝟙 X) (B.unit X) = B'.unit X

@[grind =] theorem preservesUnits_iff {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B') :
    γ.PreservesUnits ↔ ∀ (X : C), γ.app 0 (𝟙 X) (B.unit X) = B'.unit X := Iff.rfl

/-- Identity Grothendieck transformation on a `ℤ`-graded bivariant theory `B`. -/
def id (B : BivariantTheory.{w} C W indep) : GrothendieckTrans B B where
  app i {_ _} f := AddMonoidHom.id (B.val i f)
  map_prod _ _ _ _ := rfl
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

@[simp, grind =] theorem id_app (B : BivariantTheory.{w} C W indep) (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    (id B).app i f = AddMonoidHom.id (B.val i f) := by rfl

/-- Composition of graded Grothendieck transformations `γ : B → B'` and `γ' : B' → B''`. -/
def comp {B : BivariantTheory.{w} C W indep} {B' : BivariantTheory.{w'} C W indep}
    {B'' : BivariantTheory.{w''} C W indep}
    (γ' : GrothendieckTrans B' B'') (γ : GrothendieckTrans B B') :
    GrothendieckTrans B B'' where
  app i {_ _} f := (γ'.app i f).comp (γ.app i f)
  map_prod hij hfg α β := by simp only [AddMonoidHom.comp_apply]; rw [γ.map_prod, γ'.map_prod]
  map_pushforward hf hfg α := by
    simp only [AddMonoidHom.comp_apply]; rw [γ.map_pushforward, γ'.map_pushforward]
  map_pullback sq α := by
    simp only [AddMonoidHom.comp_apply]; rw [γ.map_pullback, γ'.map_pullback]

@[simp, grind =] theorem comp_app {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} {B'' : BivariantTheory.{w''} C W indep}
    (γ' : GrothendieckTrans B' B'') (γ : GrothendieckTrans B B') (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    (γ'.comp γ).app i f = (γ'.app i f).comp (γ.app i f) := by rfl

@[simp, grind =] theorem id_comp {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B') :
    (id B').comp γ = γ := by ext; rfl

@[simp, grind =] theorem comp_id {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B') :
    γ.comp (id B) = γ := by ext; rfl

/-- Associativity of composition for graded Grothendieck transformations. -/
theorem comp_assoc {B₁ : BivariantTheory.{w} C W indep}
    {B₂ : BivariantTheory.{w'} C W indep} {B₃ : BivariantTheory.{w''} C W indep}
    {B₄ : BivariantTheory.{w} C W indep}
    (γ₃ : GrothendieckTrans B₃ B₄) (γ₂ : GrothendieckTrans B₂ B₃)
    (γ₁ : GrothendieckTrans B₁ B₂) : (γ₃.comp γ₂).comp γ₁ = γ₃.comp (γ₂.comp γ₁) := by ext; rfl

/-- Degree-zero projection of a graded Grothendieck transformation as a `GrothendieckSetTrans`. -/
def degreeZero {B : BivariantTheory.{w} C W indep} {B' : BivariantTheory.{w'} C W indep}
    (γ : GrothendieckTrans B B') : GrothendieckSetTrans B.degreeZero B'.degreeZero where
  app f := γ.app 0 f
  map_prod hfg α β := γ.map_prod (Int.add_zero 0) hfg α β
  map_pushforward hf hfg α := γ.map_pushforward hf hfg α
  map_pullback sq α := γ.map_pullback sq α

@[simp, grind =] theorem degreeZero_app {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    {X Y : C} (f : X ⟶ Y) (α : B.val 0 f) : γ.degreeZero.app f α = γ.app 0 f α := by rfl

/-- Naturality of a graded Grothendieck transformation with respect to `cohomologyMap`. -/
theorem map_cohomologyMap {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    (j : ℤ) {X Y : C} (g : X ⟶ Y) (α : B.val j (𝟙 Y)) :
    γ.app j (𝟙 X) (B.cohomologyMap j g α) = B'.cohomologyMap j g (γ.app j (𝟙 Y) α) :=
  γ.map_pullback (indep.id_vert g) α

/-- Bundled homomorphism naturality of `γ` with respect to `cohomologyMap`. -/
theorem comp_cohomologyMap {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    (j : ℤ) {X Y : C} (g : X ⟶ Y) :
    (γ.app j (𝟙 X)).comp (B.cohomologyMap j g) =
      (B'.cohomologyMap j g).comp (γ.app j (𝟙 Y)) := by
  ext α; exact γ.map_cohomologyMap j g α

/-- Induced natural transformation `B.cohomologyFunctor j ⟶ B'.cohomologyFunctor j`. -/
def toCohomologyNatTrans {B B' : BivariantTheory.{w} C W indep}
    (γ : GrothendieckTrans B B') (j : ℤ) : B.cohomologyFunctor j ⟶ B'.cohomologyFunctor j where
  app X := AddCommGrpCat.ofHom (γ.app j (𝟙 X.unop))
  naturality _ _ g := by ext α; exact γ.map_cohomologyMap j g.unop α

@[simp] theorem toCohomologyNatTrans_app {B B' : BivariantTheory.{w} C W indep}
    (γ : GrothendieckTrans B B') (j : ℤ) (X : Cᵒᵖ) :
    (γ.toCohomologyNatTrans j).app X = AddCommGrpCat.ofHom (γ.app j (𝟙 X.unop)) := by rfl

/-- Naturality of a graded Grothendieck transformation with respect to `homologyMap`. -/
theorem map_homologyMap {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f)
    (α : B.homologyVal hpt i X) :
    γ.app (-i) (hpt.from Y) (B.homologyMap hpt i f hf α) =
      B'.homologyMap hpt i f hf (γ.app (-i) (hpt.from X) α) :=
  γ.map_pushforward hf (hpt.comp_from f) α

/-- Bundled homomorphism naturality of `γ` with respect to `homologyMap`. -/
theorem comp_homologyMap {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    {pt : C} (hpt : Limits.IsTerminal pt) (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (γ.app (-i) (hpt.from Y)).comp (B.homologyMap hpt i f hf) =
      (B'.homologyMap hpt i f hf).comp (γ.app (-i) (hpt.from X)) := by
  ext α; exact γ.map_homologyMap hpt i f hf α

/-- Compatibility of a graded Grothendieck transformation with `pushforwardToId`. -/
theorem map_pushforwardToId {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) (α : B.val i f) :
    γ.app i (𝟙 Y) (B.pushforwardToId i f hf α) = B'.pushforwardToId i f hf (γ.app i f α) :=
  γ.map_pushforward hf (Category.comp_id f) α

/-- A graded Grothendieck transformation maps `B.pushforwardImage i f hf` into
`B'.pushforwardImage i f hf`. -/
theorem image_pushforwardImage_subset {B : BivariantTheory.{w} C W indep}
    {B' : BivariantTheory.{w'} C W indep} (γ : GrothendieckTrans B B')
    (i : ℤ) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    γ.app i (𝟙 Y) '' B.pushforwardImage i f hf ⊆ B'.pushforwardImage i f hf := by
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩; exact ⟨γ.app i f α, (γ.map_pushforwardToId i f hf α).symm⟩

end GrothendieckTrans

end GrothendieckTransformations

/-! ### Bivariant subtheories and concrete benchmark theories -/

section SubtheoriesAndWitnesses

/-- A bivariant subtheory of an ungraded set-valued bivariant theory `B`, given by subsets
`S.mem f ⊆ B.val f` closed under bivariant product, pushforward, pullback, and units. -/
structure BivariantSetSubtheory {C : Type u} [Category.{v} C]
    {W : MorphismProperty C} {indep : IndependentSquares C}
    (B : BivariantSetTheory.{w} C W indep) where
  /-- Subset `S(f) ⊆ B(f)` selected on each morphism `f : X ⟶ Y`. -/
  mem : ∀ {X Y : C} (f : X ⟶ Y), Set (B.val f)
  /-- Closure under bivariant product. -/
  prod_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) {α : B.val f} {β : B.val g},
    α ∈ mem f → β ∈ mem g → B.prod hfg α β ∈ mem fg
  /-- Closure under bivariant pushforward along confined morphisms. -/
  pushforward_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) {α : B.val fg},
    α ∈ mem fg → B.pushforward hf hfg α ∈ mem g
  /-- Closure under bivariant pullback across independent squares. -/
  pullback_mem : ∀ {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) {α : B.val f},
    α ∈ mem f → B.pullback sq α ∈ mem f'
  /-- Inclusion of multiplicative units `1_X ∈ S(𝟙 X)`. -/
  unit_mem : ∀ (X : C), B.unit X ∈ mem (𝟙 X)

namespace BivariantSetSubtheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  {B : BivariantSetTheory.{w} C W indep}

/-- Two set-valued bivariant subtheories coincide if and only if they have the same elements on
every morphism. -/
@[ext] theorem ext {S₁ S₂ : BivariantSetSubtheory B}
    (h : ∀ {X Y : C} (f : X ⟶ Y) (α : B.val f), α ∈ S₁.mem f ↔ α ∈ S₂.mem f) : S₁ = S₂ := by
  cases S₁; cases S₂; congr; funext X Y f; exact Set.ext (h f)

/-- Ungraded set-valued bivariant theory inherited by a bivariant subtheory `S` of `B`. -/
@[expose] def toBivariantSetTheory (S : BivariantSetSubtheory B) :
    BivariantSetTheory.{w} C W indep where
  val _ _ f := ↥(S.mem f)
  prod hfg α β := ⟨B.prod hfg α.1 β.1, S.prod_mem hfg α.2 β.2⟩
  pushforward hf hfg α := ⟨B.pushforward hf hfg α.1, S.pushforward_mem hf hfg α.2⟩
  pullback sq α := ⟨B.pullback sq α.1, S.pullback_mem sq α.2⟩
  unit X := ⟨B.unit X, S.unit_mem X⟩
  pushforward_id := by intro _ _ hX _ α; exact Subtype.ext (B.pushforward_id hX α.1)
  pullback_id sq α := Subtype.ext (B.pullback_id sq α.1)
  prod_assoc hfg hgh hfgh₁ hfgh₂ α β γ :=
    Subtype.ext (B.prod_assoc hfg hgh hfgh₁ hfgh₂ α.1 β.1 γ.1)
  pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α :=
    Subtype.ext (B.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α.1)
  pullback_comp sq₁ sq₂ sq₁₂ α := Subtype.ext (B.pullback_comp sq₁ sq₂ sq₁₂ α.1)
  pushforward_prod hf hfg hgh hfgh₁ hfgh₂ α β :=
    Subtype.ext (B.pushforward_prod hf hfg hgh hfgh₁ hfgh₂ α.1 β.1)
  pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' α β :=
    Subtype.ext (B.pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' α.1 β.1)
  pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α :=
    Subtype.ext (B.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α.1)
  projection_formula sq hg hg' hgh hfh hf'gh hg'fh α β :=
    Subtype.ext (B.projection_formula sq hg hg' hgh hfh hf'gh hg'fh α.1 β.1)
  prod_unit_right α := Subtype.ext (B.prod_unit_right α.1)
  prod_unit_left β := Subtype.ext (B.prod_unit_left β.1)
  pullback_unit sq := Subtype.ext (B.pullback_unit sq)

/-- Canonical Grothendieck transformation embedding `S.toBivariantSetTheory` into `B`. -/
def subtypeTrans (S : BivariantSetSubtheory B) :
    GrothendieckSetTrans S.toBivariantSetTheory B where
  app _ := Subtype.val
  map_prod _ _ _ := rfl
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

@[simp, grind =] theorem subtypeTrans_app (S : BivariantSetSubtheory B) {X Y : C} (f : X ⟶ Y)
    (α : S.toBivariantSetTheory.val f) : S.subtypeTrans.app f α = Subtype.val α := by rfl

/-- The inclusion Grothendieck transformation of a subtheory preserves multiplicative units. -/
theorem preservesUnits_subtypeTrans (S : BivariantSetSubtheory B) :
    S.subtypeTrans.PreservesUnits := fun _ ↦ rfl

/-- Componentwise injectivity of `S.subtypeTrans` on every morphism `f : X ⟶ Y`. -/
theorem injective_subtypeTrans (S : BivariantSetSubtheory B) {X Y : C} (f : X ⟶ Y) :
    Function.Injective (S.subtypeTrans.app f) := Subtype.val_injective

end BivariantSetSubtheory

/-- A bivariant subtheory of a `ℤ`-graded abelian-group-valued bivariant theory `B`, given by
additive subgroups `S.sub i f ≤ B.val i f` closed under graded product, pushforward, pullback,
and degree-zero units. -/
structure BivariantSubtheory {C : Type u} [Category.{v} C]
    {W : MorphismProperty C} {indep : IndependentSquares C}
    (B : BivariantTheory.{w} C W indep) where
  /-- Additive subgroup `S^i(f) ≤ B^i(f)` in degree `i` on `f : X ⟶ Y`. -/
  sub : ∀ (i : ℤ) {X Y : C} (f : X ⟶ Y), AddSubgroup (B.val i f)
  /-- Closure under the graded bivariant product. -/
  prod_mem : ∀ {i j k : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hij : i + j = k) (hfg : f ≫ g = fg) {α : B.val i f} {β : B.val j g},
    α ∈ sub i f → β ∈ sub j g → B.prod hij hfg α β ∈ sub k fg
  /-- Closure under graded pushforward along confined morphisms. -/
  pushforward_mem : ∀ {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hf : W f) (hfg : f ≫ g = fg) {α : B.val i fg},
    α ∈ sub i fg → B.pushforward hf hfg α ∈ sub i g
  /-- Closure under graded pullback across independent squares. -/
  pullback_mem : ∀ {i : ℤ} {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : indep.prop g' f' f g) {α : B.val i f},
    α ∈ sub i f → B.pullback sq α ∈ sub i f'
  /-- Inclusion of degree-zero multiplicative units `1_X ∈ S^0(𝟙 X)`. -/
  unit_mem : ∀ (X : C), B.unit X ∈ sub 0 (𝟙 X)

namespace BivariantSubtheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}
  {B : BivariantTheory.{w} C W indep}

/-- Two graded bivariant subtheories coincide if and only if they have the same elements in every
degree and on every morphism. -/
@[ext] theorem ext {S₁ S₂ : BivariantSubtheory B}
    (h : ∀ (i : ℤ) {X Y : C} (f : X ⟶ Y) (α : B.val i f), α ∈ S₁.sub i f ↔ α ∈ S₂.sub i f) :
    S₁ = S₂ := by
  cases S₁; cases S₂; congr; funext i X Y f; exact AddSubgroup.ext (h i f)

/-- Degree-zero projection of a graded bivariant subtheory as a `BivariantSetSubtheory`. -/
def degreeZero (S : BivariantSubtheory B) : BivariantSetSubtheory B.degreeZero where
  mem f := (S.sub 0 f : Set (B.val 0 f))
  prod_mem := by intro _ _ _ _ _ _ hfg _ _ hα hβ; exact S.prod_mem (Int.add_zero 0) hfg hα hβ
  pushforward_mem := by intro _ _ _ _ _ _ hf hfg _ hα; exact S.pushforward_mem hf hfg hα
  pullback_mem := by intro _ _ _ _ _ _ _ _ sq _ hα; exact S.pullback_mem sq hα
  unit_mem X := S.unit_mem X

/-- `ℤ`-graded bivariant theory inherited by a graded bivariant subtheory `S` of `B`. -/
@[expose] def toBivariantTheory (S : BivariantSubtheory B) :
    BivariantTheory.{w} C W indep where
  val i _ _ f := ↥(S.sub i f)
  prod hij hfg :=
    AddMonoidHom.mk'
      (fun α ↦ AddMonoidHom.mk'
        (fun β ↦ ⟨B.prod hij hfg α.1 β.1, S.prod_mem hij hfg α.2 β.2⟩)
        (fun β₁ β₂ ↦ Subtype.ext (map_add (B.prod hij hfg α.1) β₁.1 β₂.1)))
      (fun α₁ α₂ ↦ by
        ext β
        change (B.prod hij hfg (α₁.1 + α₂.1)) β.1 =
          (B.prod hij hfg α₁.1) β.1 + (B.prod hij hfg α₂.1) β.1
        rw [map_add, AddMonoidHom.add_apply])
  pushforward hf hfg :=
    AddMonoidHom.mk'
      (fun α ↦ ⟨B.pushforward hf hfg α.1, S.pushforward_mem hf hfg α.2⟩)
      (fun α₁ α₂ ↦ Subtype.ext (map_add (B.pushforward hf hfg) α₁.1 α₂.1))
  pullback sq :=
    AddMonoidHom.mk'
      (fun α ↦ ⟨B.pullback sq α.1, S.pullback_mem sq α.2⟩)
      (fun α₁ α₂ ↦ Subtype.ext (map_add (B.pullback sq) α₁.1 α₂.1))
  unit X := ⟨B.unit X, S.unit_mem X⟩
  pushforward_id := by intro _ _ _ hX _ α; exact Subtype.ext (B.pushforward_id hX α.1)
  pullback_id sq α := Subtype.ext (B.pullback_id sq α.1)
  prod_assoc hij hjk hijk₁ hijk₂ hfg hgh hfgh₁ hfgh₂ α β γ :=
    Subtype.ext (B.prod_assoc hij hjk hijk₁ hijk₂ hfg hgh hfgh₁ hfgh₂ α.1 β.1 γ.1)
  pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α :=
    Subtype.ext (B.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α.1)
  pullback_comp sq₁ sq₂ sq₁₂ α := Subtype.ext (B.pullback_comp sq₁ sq₂ sq₁₂ α.1)
  pushforward_prod hij hf hfg hgh hfgh₁ hfgh₂ α β :=
    Subtype.ext (B.pushforward_prod hij hf hfg hgh hfgh₁ hfgh₂ α.1 β.1)
  pullback_prod hij sq₁ sq₂ sq₁₂ hfg hfg' α β :=
    Subtype.ext (B.pullback_prod hij sq₁ sq₂ sq₁₂ hfg hfg' α.1 β.1)
  pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α :=
    Subtype.ext (B.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α.1)
  projection_formula hij sq hg hg' hgh hfh hf'gh hg'fh α β :=
    Subtype.ext (B.projection_formula hij sq hg hg' hgh hfh hf'gh hg'fh α.1 β.1)
  prod_unit_right α := Subtype.ext (B.prod_unit_right α.1)
  prod_unit_left β := Subtype.ext (B.prod_unit_left β.1)
  pullback_unit sq := Subtype.ext (B.pullback_unit sq)

/-- Canonical Grothendieck transformation embedding `S.toBivariantTheory` into `B`. -/
def subtypeTrans (S : BivariantSubtheory B) :
    GrothendieckTrans S.toBivariantTheory B where
  app i {_ _} f := (S.sub i f).subtype
  map_prod _ _ _ _ := rfl
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

@[simp, grind =] theorem subtypeTrans_app_apply (S : BivariantSubtheory B) (i : ℤ) {X Y : C}
    (f : X ⟶ Y) (α : S.toBivariantTheory.val i f) : S.subtypeTrans.app i f α = Subtype.val α := by
  rfl

/-- The inclusion Grothendieck transformation of a graded subtheory preserves units. -/
theorem preservesUnits_subtypeTrans (S : BivariantSubtheory B) :
    S.subtypeTrans.PreservesUnits := fun _ ↦ rfl

/-- Componentwise injectivity of `S.subtypeTrans` in every degree and on every morphism. -/
theorem injective_subtypeTrans (S : BivariantSubtheory B) (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    Function.Injective (S.subtypeTrans.app i f) := Subtype.val_injective

end BivariantSubtheory

namespace BivariantTheory

/-- Constant `ℤ`-graded Fulton–MacPherson bivariant theory concentrated in degree `0` with
commutative ring fiber `R` on any category `C`, confined class `W`, and independent squares
`indep`, with ring multiplication as product and identity pushforwards and pullbacks. -/
@[expose] def constantCommRing (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) :
    BivariantTheory.{w} C W indep where
  val i _ _ _ :=
    ↥({ carrier := { r : R | i ≠ 0 → r = 0 }
        add_mem' := fun {a b} ha hb hi ↦ by simp [ha hi, hb hi]
        zero_mem' := fun _ ↦ rfl
        neg_mem' := fun {a} ha hi ↦ by simp [ha hi] } : AddSubgroup R)
  prod {i j k} {_ _ _ _ _ _} hij _ :=
    AddMonoidHom.mk'
      (fun α ↦ AddMonoidHom.mk'
        (fun β ↦ ⟨α.1 * β.1, fun hk ↦ by
          by_cases hi : i = 0
          · have hj : j ≠ 0 := by omega
            simp [β.2 hj]
          · simp [α.2 hi]⟩)
        (fun β₁ β₂ ↦ Subtype.ext (mul_add α.1 β₁.1 β₂.1)))
      (fun α₁ α₂ ↦ by
        ext β
        change (α₁.1 + α₂.1) * β.1 = α₁.1 * β.1 + α₂.1 * β.1
        exact add_mul α₁.1 α₂.1 β.1)
  pushforward _ _ := AddMonoidHom.id _
  pullback _ := AddMonoidHom.id _
  unit _ := ⟨1, fun h0 ↦ absurd rfl h0⟩
  pushforward_id := by intro _ _ _ _ _ _; rfl
  pullback_id _ _ := rfl
  prod_assoc _ _ _ _ _ _ _ _ α β γ := Subtype.ext (mul_assoc α.1 β.1 γ.1)
  pushforward_comp _ _ _ _ _ _ _ := rfl
  pullback_comp _ _ _ _ := rfl
  pushforward_prod _ _ _ _ _ _ _ _ := rfl
  pullback_prod _ _ _ _ _ _ _ _ := rfl
  pushforward_pullback _ _ _ _ _ _ _ _ := rfl
  projection_formula _ _ _ _ _ _ _ _ _ _ := rfl
  prod_unit_right α := Subtype.ext (mul_one α.1)
  prod_unit_left β := Subtype.ext (one_mul β.1)
  pullback_unit _ := rfl

/-- Additive isomorphism `(constantCommRing R C W indep).val 0 f ≃+ R` identifying each degree-zero
bivariant group with `R`. -/
def constantCommRingZeroEquiv (R : Type w) [CommRing R] {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) {X Y : C} (f : X ⟶ Y) :
    (constantCommRing R C W indep).val 0 f ≃+ R where
  toFun := Subtype.val
  invFun r := Subtype.mk r (fun h0 ↦ absurd rfl h0)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem constantCommRingZeroEquiv_apply (R : Type w) [CommRing R]
    {C : Type u} [Category.{v} C] (W : MorphismProperty C) (indep : IndependentSquares C)
    {X Y : C} (f : X ⟶ Y) (α : (constantCommRing R C W indep).val 0 f) :
    constantCommRingZeroEquiv R W indep f α = Subtype.val α := by rfl

/-- The inverse of `constantCommRingZeroEquiv` maps `1 : R` to the bivariant unit `1_X`. -/
@[simp, grind =] theorem constantCommRingZeroEquiv_symm_one (R : Type w) [CommRing R]
    {C : Type u} [Category.{v} C] (W : MorphismProperty C) (indep : IndependentSquares C) (X : C) :
    (constantCommRingZeroEquiv R W indep (𝟙 X)).symm 1 =
      (constantCommRing R C W indep).unit X := by rfl

/-- Every degree-zero fiber of `constantCommRing R C W indep` is nontrivial when `R` is
nontrivial. -/
instance instNontrivialConstantCommRingValZero (R : Type w) [CommRing R] [Nontrivial R]
    {C : Type u} [Category.{v} C] (W : MorphismProperty C) (indep : IndependentSquares C)
    {X Y : C} (f : X ⟶ Y) :
    Nontrivial ((constantCommRing R C W indep).val 0 f) :=
  (constantCommRingZeroEquiv R W indep f).toEquiv.nontrivial

/-- In every nonzero degree `i ≠ 0`, `(constantCommRing R C W indep).val i f` is trivial. -/
theorem subsingleton_constantCommRing_val_of_ne_zero (R : Type w) [CommRing R]
    {C : Type u} [Category.{v} C] (W : MorphismProperty C) (indep : IndependentSquares C)
    {i : ℤ} (hi : i ≠ 0) {X Y : C} (f : X ⟶ Y) :
    Subsingleton ((constantCommRing R C W indep).val i f) :=
  ⟨fun α β ↦ Subtype.ext ((Subtype.prop α hi).trans (Subtype.prop β hi).symm)⟩

/-- Every ring homomorphism `φ : R →+* S` induces a unit-preserving Grothendieck transformation
between the constant degree-zero bivariant theories over `R` and `S`. -/
def constantCommRingTrans {R : Type w} {S : Type w'} [CommRing R] [CommRing S]
    (φ : R →+* S) (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) :
    GrothendieckTrans (constantCommRing R C W indep) (constantCommRing S C W indep) where
  app _ {_ _} _ :=
    AddMonoidHom.mk'
      (fun α ↦ Subtype.mk (φ (Subtype.val α)) (fun hi ↦ by simp [Subtype.prop α hi]))
      (fun α₁ α₂ ↦ Subtype.ext (map_add φ (Subtype.val α₁) (Subtype.val α₂)))
  map_prod _ _ α β := Subtype.ext (map_mul φ (Subtype.val α) (Subtype.val β))
  map_pushforward _ _ _ := rfl
  map_pullback _ _ := rfl

/-- The Grothendieck transformation induced by a ring homomorphism preserves units. -/
theorem preservesUnits_constantCommRingTrans {R : Type w} {S : Type w'}
    [CommRing R] [CommRing S] (φ : R →+* S) (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) :
    (constantCommRingTrans φ C W indep).PreservesUnits :=
  fun _ ↦ Subtype.ext (map_one φ)

/-- Constant `ℤ`-graded Fulton–MacPherson bivariant theory concentrated in degree `0` with
integer fiber `ℤ`, providing a canonical nontrivial benchmark on every category `C`. -/
abbrev constantInt (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) (indep : IndependentSquares C) :
    BivariantTheory.{0} C W indep :=
  constantCommRing ℤ C W indep

end BivariantTheory

end SubtheoriesAndWitnesses

end PaperLib.CategoryTheory
