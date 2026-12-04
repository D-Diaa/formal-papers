module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Cartesian Arrow and Composable-Arrow Categories

This module develops the wide subcategories of pullback squares in arrow categories
(`CategoryTheory.ArrowCart`) and equifibered natural transformations in composable-arrow categories
(`CategoryTheory.ComposableArrowsCart`), built on Mathlib's `CategoryTheory.WideSubcategory`,
proves the pullback characterization of strongly cartesian and cartesian morphisms for the codomain
functor `Arrow.rightFunc : Arrow C ⥤ C` (yielding its Grothendieck fibration structure when `C` has
pullbacks), characterizes equifibered transformations by adjacent pullback squares, constructs face
and evaluation functors on `ComposableArrowsCart`, and establishes the equivalence
`ComposableArrowsCart C 1 ≌ ArrowCart C`, together with `[Nontrivial]` positive and negative
witnesses for `Arrow.pullbackMorphismProperty`.

## Main declarations

- `CategoryTheory.Arrow.pullbackMorphismProperty`, `CategoryTheory.ArrowCart`: the multiplicative
  morphism property of pullback squares on `Arrow C` and the resulting wide subcategory
  `ArrowCart C`, with faithful inclusion `ArrowCart.inclusion` and projections `ArrowCart.dom`,
  `ArrowCart.cod`.
- `CategoryTheory.Arrow.isStronglyCartesian_rightFunc_iff_isPullback`,
  `CategoryTheory.Arrow.instIsFiberedRightFunc`,
  `CategoryTheory.Arrow.isCartesian_rightFunc_iff_isPullback`: pullback characterization of
  (strongly) `Arrow.rightFunc`-cartesian morphisms and Grothendieck fibration instance on
  `Arrow.rightFunc` when `C` has pullbacks.
- `CategoryTheory.ComposableArrows.equifibered_iff_adjacent_isPullback`,
  `CategoryTheory.ComposableArrows.equifiberedMorphismProperty`,
  `CategoryTheory.ComposableArrowsCart`, `CategoryTheory.ComposableArrowsCart.arrowCartEquiv`:
  adjacent-square criterion for `NatTrans.Equifibered`, the multiplicative morphism property of
  equifibered transformations and its wide subcategory `ComposableArrowsCart C n`, monotone
  reindexing (`whiskerLeftFunctor`, `δ₀Functor`, `δlastFunctor`), arrow extraction
  (`arrowFunctor`), and equivalence `ComposableArrowsCart C 1 ≌ ArrowCart C`.
-/

@[expose] public section

namespace CategoryTheory

section CartesianArrow

variable {C : Type*} [Category* C]

variable (C) in
/-- Morphism property on `Arrow C` selecting morphisms whose underlying commutative square in `C`
is a pullback square (`IsPullback φ.left f.hom g.hom φ.right`). -/
def Arrow.pullbackMorphismProperty : MorphismProperty (Arrow C) :=
  fun f g φ ↦ IsPullback φ.left f.hom g.hom φ.right

variable (C) in
/-- Definitional expansion of `Arrow.pullbackMorphismProperty`. -/
lemma Arrow.pullbackMorphismProperty_def :
    Arrow.pullbackMorphismProperty C = fun f g φ ↦ IsPullback φ.left f.hom g.hom φ.right := rfl

/-- Characterization of `Arrow.pullbackMorphismProperty C φ` as `IsPullback`. -/
@[simp, grind =]
lemma Arrow.pullbackMorphismProperty_iff {f g : Arrow C} (φ : f ⟶ g) :
    Arrow.pullbackMorphismProperty C φ ↔ IsPullback φ.left f.hom g.hom φ.right := Iff.rfl

namespace Arrow

variable (C) in
/-- Pullback squares in `Arrow C` contain identities and compose horizontally. -/
instance instIsMultiplicativePullbackMorphismProperty :
    (Arrow.pullbackMorphismProperty C).IsMultiplicative where
  id_mem _ := IsPullback.of_horiz_isIso ⟨by simp⟩
  comp_mem _ _ hφ hψ := hφ.paste_horiz hψ

end Arrow

variable (C) in
/-- The wide subcategory `ArrowCart C` of `Arrow C` whose objects are morphisms of `C` and whose
morphisms are pullback squares. -/
abbrev ArrowCart := WideSubcategory (Arrow.pullbackMorphismProperty C)

namespace ArrowCart

/-- Extensionality for morphisms in `ArrowCart C` via their underlying arrow morphisms. -/
@[ext]
lemma hom_ext {f g : ArrowCart C} {φ ψ : f ⟶ g} (h : φ.hom = ψ.hom) : φ = ψ :=
  WideSubcategory.hom_ext _ h

/-- Constructor for morphisms of `ArrowCart C` from a pullback square in `Arrow C`. -/
@[simps]
def homMk {f g : ArrowCart C} (φ : f.obj ⟶ g.obj)
    (hφ : IsPullback φ.left f.obj.hom g.obj.hom φ.right) : f ⟶ g := ⟨φ, hφ⟩

/-- Definitional expansion of `ArrowCart.homMk`. -/
lemma homMk_def {f g : ArrowCart C} (φ : f.obj ⟶ g.obj)
    (hφ : IsPullback φ.left f.obj.hom g.obj.hom φ.right) :
    homMk φ hφ = (⟨φ, hφ⟩ : f ⟶ g) := rfl

/-- Underlying arrow morphism of `eqToHom` in `ArrowCart C`. -/
lemma eqToHom_hom {f g : ArrowCart C} (h : f = g) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by subst h; rfl

variable (C) in
/-- Faithful inclusion functor `ArrowCart C ⥤ Arrow C`. -/
abbrev inclusion : ArrowCart C ⥤ Arrow C :=
  wideSubcategoryInclusion (Arrow.pullbackMorphismProperty C)

variable (C) in
/-- Domain projection functor `ArrowCart C ⥤ C`. -/
@[simps!]
def dom : ArrowCart C ⥤ C := inclusion C ⋙ Arrow.leftFunc

variable (C) in
/-- Definitional expansion of `ArrowCart.dom`. -/
lemma dom_def : dom C = inclusion C ⋙ Arrow.leftFunc := rfl

variable (C) in
/-- Codomain projection functor `ArrowCart C ⥤ C`. -/
@[simps!]
def cod : ArrowCart C ⥤ C := inclusion C ⋙ Arrow.rightFunc

variable (C) in
/-- Definitional expansion of `ArrowCart.cod`. -/
lemma cod_def : cod C = inclusion C ⋙ Arrow.rightFunc := rfl

end ArrowCart

/-- Along the codomain projection `Arrow.rightFunc : Arrow C ⥤ C`, a morphism `φ : f ⟶ g` in
`Arrow C` is strongly `Arrow.rightFunc`-cartesian if and only if its underlying square in `C` is a
pullback square. -/
theorem Arrow.isStronglyCartesian_rightFunc_iff_isPullback {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.rightFunc : Arrow C ⥤ C).IsStronglyCartesian φ.right φ ↔
      IsPullback φ.left f.hom g.hom φ.right where
  mp hφ := by
    let coneTau (s : Limits.PullbackCone g.hom φ.right) : Arrow.mk (𝟙 s.pt) ⟶ g :=
      Arrow.homMk s.fst (s.snd ≫ φ.right) (by simpa using s.condition)
    have hConeTau (s : Limits.PullbackCone g.hom φ.right) :
        (Arrow.rightFunc : Arrow C ⥤ C).IsHomLift (s.snd ≫ φ.right) (coneTau s) :=
      IsHomLift.of_fac' _ _ _ rfl rfl (by
        change s.snd ≫ φ.right = eqToHom rfl ≫ (s.snd ≫ φ.right) ≫ eqToHom rfl
        simp)
    let coneLift (s : Limits.PullbackCone g.hom φ.right) : Arrow.mk (𝟙 s.pt) ⟶ f :=
      have := hConeTau s
      Functor.IsStronglyCartesian.map (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ
        (f' := s.snd ≫ φ.right) rfl (coneTau s)
    refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (Arrow.w φ)
      (fun s ↦ (coneLift s).left) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
    · have := hConeTau s
      exact congrArg CommaMorphism.left
        (Functor.IsStronglyCartesian.fac (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ
          (f' := s.snd ≫ φ.right) rfl (coneTau s))
    · have := hConeTau s
      have hlift : (Arrow.rightFunc : Arrow C ⥤ C).IsHomLift s.snd (coneLift s) :=
        Functor.IsStronglyCartesian.map_isHomLift (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ
          (f' := s.snd ≫ φ.right) rfl (coneTau s)
      have hπ_right : (coneLift s).right = s.snd := by
        have h : (coneLift s).right = eqToHom rfl ≫ s.snd ≫ eqToHom rfl :=
          IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) s.snd (coneLift s)
        simpa using h
      have hw : 𝟙 s.pt ≫ (coneLift s).right = (coneLift s).left ≫ f.hom :=
        (Arrow.w (coneLift s)).symm
      rw [Category.id_comp, hπ_right] at hw
      exact hw.symm
    · have := hConeTau s
      let π' : Arrow.mk (𝟙 s.pt) ⟶ f := Arrow.homMk m s.snd (by simpa using h₂)
      have : (Arrow.rightFunc : Arrow C ⥤ C).IsHomLift s.snd π' :=
        IsHomLift.of_fac' _ _ _ rfl rfl (by
          change s.snd = eqToHom rfl ≫ s.snd ≫ eqToHom rfl
          simp)
      have hπ'_comp : π' ≫ φ = coneTau s := by
        ext
        · simpa [π', coneTau] using h₁
        · simp [π', coneTau]
      exact congrArg CommaMorphism.left
        (Functor.IsStronglyCartesian.map_uniq (Arrow.rightFunc : Arrow C ⥤ C)
          φ.right φ (f' := s.snd ≫ φ.right) rfl (coneTau s) π' hπ'_comp)
  mpr hpb :=
    { toIsHomLift := IsHomLift.of_fac' _ _ _ rfl rfl (by
        change φ.right = eqToHom rfl ≫ φ.right ≫ eqToHom rfl
        simp)
      universal_property' := fun {a'} u τ hτ ↦ by
        have hτ_dom : a'.right = _ :=
          IsHomLift.domain_eq (Arrow.rightFunc : Arrow C ⥤ C) (u ≫ φ.right) τ
        have hτ_right : τ.right = eqToHom hτ_dom ≫ u ≫ φ.right := by
          have h : τ.right = eqToHom hτ_dom ≫ (u ≫ φ.right) ≫ eqToHom rfl :=
            IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) (u ≫ φ.right) τ
          simpa using h
        let r : a'.right ⟶ f.right := eqToHom hτ_dom ≫ u
        have hsq : τ.left ≫ g.hom = (a'.hom ≫ r) ≫ φ.right := by
          rw [Arrow.w τ, hτ_right]
          simp [r, Category.assoc]
        let π : a' ⟶ f := Arrow.homMk (hpb.lift τ.left (a'.hom ≫ r) hsq) r
          (hpb.lift_snd τ.left (a'.hom ≫ r) hsq)
        have hπ_lift : (Arrow.rightFunc : Arrow C ⥤ C).IsHomLift u π :=
          IsHomLift.of_fac' _ u π hτ_dom rfl (by
            change r = eqToHom hτ_dom ≫ u ≫ eqToHom rfl
            simp [r])
        refine ⟨π, ⟨hπ_lift, ?_⟩, ?_⟩
        · ext
          · exact hpb.lift_fst τ.left (a'.hom ≫ r) hsq
          · simpa [π, r, Category.assoc] using hτ_right.symm
        · rintro π' ⟨hπ'_lift, hπ'_comp⟩
          have hπ'_dom : a'.right = _ :=
            IsHomLift.domain_eq (Arrow.rightFunc : Arrow C ⥤ C) u π'
          have hπ'_right : π'.right = r := by
            have h : π'.right = eqToHom hπ'_dom ≫ u ≫ eqToHom rfl :=
              IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) u π'
            simpa [r] using h
          ext
          · refine hpb.hom_ext ?_ ?_
            · change π'.left ≫ φ.left = hpb.lift τ.left (a'.hom ≫ r) hsq ≫ φ.left
              rw [hpb.lift_fst]
              exact congrArg CommaMorphism.left hπ'_comp
            · change π'.left ≫ f.hom = hpb.lift τ.left (a'.hom ≫ r) hsq ≫ f.hom
              rw [hpb.lift_snd, Arrow.w π', hπ'_right]
          · exact hπ'_right }

namespace Arrow

/-- When `C` has pullbacks, the codomain functor `Arrow.rightFunc : Arrow C ⥤ C` is a
Grothendieck fibration (`Functor.IsFibered`). -/
instance instIsFiberedRightFunc [Limits.HasPullbacks C] :
    (Arrow.rightFunc : Arrow C ⥤ C).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun g _ u ↦ by
    let b : Arrow C := Arrow.mk (Limits.pullback.snd g.hom u)
    let φ : b ⟶ g := Arrow.homMk (Limits.pullback.fst g.hom u) u Limits.pullback.condition
    exact ⟨b, φ, (Arrow.isStronglyCartesian_rightFunc_iff_isPullback φ).mpr
      (IsPullback.of_hasPullback g.hom u)⟩

end Arrow

/-- When `C` has pullbacks, a morphism in `Arrow C` is `Arrow.rightFunc`-cartesian if and only if
its underlying square in `C` is a pullback square. -/
theorem Arrow.isCartesian_rightFunc_iff_isPullback [Limits.HasPullbacks C]
    {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.rightFunc : Arrow C ⥤ C).IsCartesian φ.right φ ↔
      IsPullback φ.left f.hom g.hom φ.right := by
  rw [← Arrow.isStronglyCartesian_rightFunc_iff_isPullback]
  exact ⟨fun h ↦ @Functor.IsFibered.isStronglyCartesian_of_isCartesian _ _ _ _
      (Arrow.rightFunc : Arrow C ⥤ C) _ _ _ _ _ _ φ h,
    fun h ↦ @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _
      (Arrow.rightFunc : Arrow C ⥤ C) _ _ _ _ _ φ h⟩

/-- A natural transformation `φ : F ⟶ G` in `ComposableArrows C n` is cartesian
(`NatTrans.Equifibered φ`) if and only if each of its `n` adjacent squares is a pullback square. -/
theorem ComposableArrows.equifibered_iff_adjacent_isPullback {n : ℕ}
    {F G : ComposableArrows C n} (φ : F ⟶ G) :
    NatTrans.Equifibered φ ↔
      ∀ (i : ℕ) (hi : i < n),
        IsPullback (F.map' i (i + 1)) (φ.app ⟨i, by lia⟩) (φ.app ⟨i + 1, by lia⟩)
          (G.map' i (i + 1)) where
  mp h i hi := h (homOfLE (Nat.le_succ i))
  mpr h := by
    suffices ∀ (k i j : ℕ) (hj : i + k = j) (hj' : j ≤ n),
        IsPullback (F.map' i j) (φ.app ⟨i, by lia⟩) (φ.app ⟨j, by lia⟩) (G.map' i j) by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ f
      have hij : i ≤ j := leOfHom f
      obtain ⟨k, hk⟩ := Nat.le.dest hij
      have hf : f = homOfLE (by simp only [Fin.mk_le_mk]; exact hij) := rfl
      rw [hf]
      exact this k i j hk (by lia)
    intro k
    induction k with intro i j hj hj'
    | zero =>
      simp only [add_zero] at hj
      subst hj
      rw [F.map'_self i, G.map'_self i]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    | succ k hk =>
      rw [← add_assoc] at hj
      subst hj
      rw [F.map'_comp i (i + k) (i + k + 1), G.map'_comp i (i + k) (i + k + 1)]
      exact (hk i (i + k) rfl (by lia)).paste_horiz (h (i + k) (by lia))

variable (C) in
/-- Morphism property on `ComposableArrows C n` selecting equifibered (cartesian) natural
transformations (`NatTrans.Equifibered`). -/
def ComposableArrows.equifiberedMorphismProperty (n : ℕ) :
    MorphismProperty (ComposableArrows C n) :=
  fun _ _ φ ↦ NatTrans.Equifibered φ

variable (C) in
/-- Definitional expansion of `ComposableArrows.equifiberedMorphismProperty`. -/
lemma ComposableArrows.equifiberedMorphismProperty_def (n : ℕ) :
    ComposableArrows.equifiberedMorphismProperty C n = fun _ _ φ ↦ NatTrans.Equifibered φ := rfl

/-- Characterization of `ComposableArrows.equifiberedMorphismProperty C n φ` as
`NatTrans.Equifibered φ`. -/
@[simp, grind =]
lemma ComposableArrows.equifiberedMorphismProperty_iff {n : ℕ}
    {F G : ComposableArrows C n} (φ : F ⟶ G) :
    ComposableArrows.equifiberedMorphismProperty C n φ ↔ NatTrans.Equifibered φ := Iff.rfl

namespace ComposableArrows

variable (C) in
/-- Equifibered natural transformations in `ComposableArrows C n` contain identities and are closed
under composition. -/
instance instIsMultiplicativeEquifiberedMorphismProperty (n : ℕ) :
    (ComposableArrows.equifiberedMorphismProperty C n).IsMultiplicative where
  id_mem F := NatTrans.Equifibered.of_isIso (𝟙 F)
  comp_mem _ _ hφ hψ := hφ.comp hψ

end ComposableArrows

variable (C) in
/-- The wide subcategory `(C^[n])_cart` of `ComposableArrows C n` whose morphisms are equifibered
(cartesian) natural transformations. -/
abbrev ComposableArrowsCart (n : ℕ) :=
  WideSubcategory (ComposableArrows.equifiberedMorphismProperty C n)

namespace ComposableArrowsCart

variable {n m : ℕ}

/-- Extensionality for morphisms in `ComposableArrowsCart C n` via their underlying natural
transformations. -/
@[ext]
lemma hom_ext {F G : ComposableArrowsCart C n} {φ ψ : F ⟶ G} (h : φ.hom = ψ.hom) : φ = ψ :=
  WideSubcategory.hom_ext _ h

/-- Constructor for morphisms of `ComposableArrowsCart C n` from an equifibered natural
transformation. -/
@[simps]
def homMk {F G : ComposableArrowsCart C n} (φ : F.obj ⟶ G.obj)
    (hφ : NatTrans.Equifibered φ) : F ⟶ G := ⟨φ, hφ⟩

/-- Definitional expansion of `ComposableArrowsCart.homMk`. -/
lemma homMk_def {F G : ComposableArrowsCart C n} (φ : F.obj ⟶ G.obj)
    (hφ : NatTrans.Equifibered φ) : homMk φ hφ = (⟨φ, hφ⟩ : F ⟶ G) := rfl

/-- Underlying natural transformation of `eqToHom` in `ComposableArrowsCart C n`. -/
lemma eqToHom_hom {F G : ComposableArrowsCart C n} (h : F = G) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by subst h; rfl

variable (C n) in
/-- Faithful inclusion functor `ComposableArrowsCart C n ⥤ ComposableArrows C n`. -/
abbrev inclusion : ComposableArrowsCart C n ⥤ ComposableArrows C n :=
  wideSubcategoryInclusion (ComposableArrows.equifiberedMorphismProperty C n)

/-- Precomposition with any monotone functor `Φ : Fin (n + 1) ⥤ Fin (m + 1)` restricts to a
functor `ComposableArrowsCart C m ⥤ ComposableArrowsCart C n`. -/
@[simps!]
def whiskerLeftFunctor (Φ : Fin (n + 1) ⥤ Fin (m + 1)) :
    ComposableArrowsCart C m ⥤ ComposableArrowsCart C n where
  obj F := ⟨F.obj.whiskerLeft Φ⟩
  map φ := homMk (Functor.whiskerLeft Φ φ.hom) (φ.property.whiskerLeft Φ)
  map_id _ := hom_ext (by ext; rfl)
  map_comp _ _ := hom_ext (by ext; rfl)

/-- Definitional expansion of `ComposableArrowsCart.whiskerLeftFunctor`. -/
lemma whiskerLeftFunctor_def (Φ : Fin (n + 1) ⥤ Fin (m + 1)) :
    (whiskerLeftFunctor Φ : ComposableArrowsCart C m ⥤ ComposableArrowsCart C n) =
      { obj := fun F ↦ ⟨F.obj.whiskerLeft Φ⟩
        map := fun φ ↦ homMk (Functor.whiskerLeft Φ φ.hom) (φ.property.whiskerLeft Φ)
        map_id := fun _ ↦ hom_ext (by ext; rfl)
        map_comp := fun _ _ ↦ hom_ext (by ext; rfl) } := rfl

/-- Face functor forgetting the first arrow on `ComposableArrowsCart`. -/
@[simps!]
def δ₀Functor : ComposableArrowsCart C (n + 1) ⥤ ComposableArrowsCart C n :=
  whiskerLeftFunctor (Fin.succFunctor (n + 1))

/-- Definitional expansion of `ComposableArrowsCart.δ₀Functor`. -/
lemma δ₀Functor_def :
    (δ₀Functor : ComposableArrowsCart C (n + 1) ⥤ ComposableArrowsCart C n) =
      whiskerLeftFunctor (Fin.succFunctor (n + 1)) := rfl

/-- Face functor forgetting the last arrow on `ComposableArrowsCart`. -/
@[simps!]
def δlastFunctor : ComposableArrowsCart C (n + 1) ⥤ ComposableArrowsCart C n :=
  whiskerLeftFunctor (Fin.castSuccFunctor (n + 1))

/-- Definitional expansion of `ComposableArrowsCart.δlastFunctor`. -/
lemma δlastFunctor_def :
    (δlastFunctor : ComposableArrowsCart C (n + 1) ⥤ ComposableArrowsCart C n) =
      whiskerLeftFunctor (Fin.castSuccFunctor (n + 1)) := rfl

/-- Extraction of the `(i, j)`-arrow (`i ≤ j ≤ n`) as a functor
`ComposableArrowsCart C n ⥤ ArrowCart C`. -/
@[simps!]
def arrowFunctor (i j : Fin (n + 1)) (hij : i ≤ j) :
    ComposableArrowsCart C n ⥤ ArrowCart C where
  obj F := ⟨Arrow.mk (F.obj.map (homOfLE hij))⟩
  map φ := ArrowCart.homMk
    (Arrow.homMk (φ.hom.app i) (φ.hom.app j) (φ.hom.naturality (homOfLE hij)).symm)
    (φ.property (homOfLE hij)).flip
  map_id _ := ArrowCart.hom_ext (by ext <;> rfl)
  map_comp _ _ := ArrowCart.hom_ext (by ext <;> rfl)

/-- Definitional expansion of `ComposableArrowsCart.arrowFunctor`. -/
lemma arrowFunctor_def (i j : Fin (n + 1)) (hij : i ≤ j) :
    (arrowFunctor i j hij : ComposableArrowsCart C n ⥤ ArrowCart C) =
      { obj := fun F ↦ ⟨Arrow.mk (F.obj.map (homOfLE hij))⟩
        map := fun φ ↦ ArrowCart.homMk
          (Arrow.homMk (φ.hom.app i) (φ.hom.app j) (φ.hom.naturality (homOfLE hij)).symm)
          (φ.property (homOfLE hij)).flip
        map_id := fun _ ↦ ArrowCart.hom_ext (by ext <;> rfl)
        map_comp := fun _ _ ↦ ArrowCart.hom_ext (by ext <;> rfl) } := rfl

variable (C) in
/-- Comparison functor `ComposableArrowsCart C 1 ⥤ ArrowCart C`. -/
@[simps!]
def toArrowCart : ComposableArrowsCart C 1 ⥤ ArrowCart C :=
  arrowFunctor 0 1 (Nat.zero_le 1)

variable (C) in
/-- Definitional expansion of `ComposableArrowsCart.toArrowCart`. -/
lemma toArrowCart_def : toArrowCart C = arrowFunctor (0 : Fin 2) 1 (Nat.zero_le 1) := rfl

variable (C) in
/-- Inverse comparison functor `ArrowCart C ⥤ ComposableArrowsCart C 1`. -/
@[simps!]
def fromArrowCart : ArrowCart C ⥤ ComposableArrowsCart C 1 where
  obj f := ⟨ComposableArrows.mk₁ f.obj.hom⟩
  map φ := homMk (ComposableArrows.homMk₁ φ.hom.left φ.hom.right (Arrow.w φ.hom).symm)
    ((ComposableArrows.equifibered_iff_adjacent_isPullback _).mpr fun i hi ↦ by
      obtain rfl : i = 0 := by lia
      exact φ.property.flip)
  map_id _ := hom_ext (ComposableArrows.hom_ext₁ rfl rfl)
  map_comp _ _ := hom_ext (ComposableArrows.hom_ext₁ rfl rfl)

variable (C) in
/-- Definitional expansion of `ComposableArrowsCart.fromArrowCart`. -/
lemma fromArrowCart_def :
    fromArrowCart C =
      { obj := fun f ↦ ⟨ComposableArrows.mk₁ f.obj.hom⟩
        map := fun φ ↦ homMk
          (ComposableArrows.homMk₁ φ.hom.left φ.hom.right (Arrow.w φ.hom).symm)
          ((ComposableArrows.equifibered_iff_adjacent_isPullback _).mpr fun i hi ↦ by
            obtain rfl : i = 0 := by lia
            exact φ.property.flip)
        map_id := fun _ ↦ hom_ext (ComposableArrows.hom_ext₁ rfl rfl)
        map_comp := fun _ _ ↦ hom_ext (ComposableArrows.hom_ext₁ rfl rfl) } := rfl

/-- Component isomorphism `F ≅ (toArrowCart C ⋙ fromArrowCart C).obj F` of the unit of
`arrowCartEquiv`. -/
@[simps!]
def unitIsoComponent (F : ComposableArrowsCart C 1) :
    F ≅ (toArrowCart C ⋙ fromArrowCart C).obj F :=
  let e : F.obj ≅ ((toArrowCart C ⋙ fromArrowCart C).obj F).obj :=
    ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _) (by
      dsimp only [toArrowCart, arrowFunctor, fromArrowCart, ComposableArrows.mk₁]
      simp)
  WideSubcategory.isoMk e (NatTrans.Equifibered.of_isIso e.hom)
    (NatTrans.Equifibered.of_isIso e.inv)

/-- Definitional expansion of `ComposableArrowsCart.unitIsoComponent`. -/
lemma unitIsoComponent_def (F : ComposableArrowsCart C 1) :
    unitIsoComponent F =
      (let e : F.obj ≅ ((toArrowCart C ⋙ fromArrowCart C).obj F).obj :=
        ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _) (by
          dsimp only [toArrowCart, arrowFunctor, fromArrowCart, ComposableArrows.mk₁]
          simp)
      WideSubcategory.isoMk e (NatTrans.Equifibered.of_isIso e.hom)
        (NatTrans.Equifibered.of_isIso e.inv)) := rfl

/-- Component isomorphism `(fromArrowCart C ⋙ toArrowCart C).obj f ≅ f` of the counit of
`arrowCartEquiv`. -/
@[simps!]
def counitIsoComponent (f : ArrowCart C) :
    (fromArrowCart C ⋙ toArrowCart C).obj f ≅ f :=
  let e : ((fromArrowCart C ⋙ toArrowCart C).obj f).obj ≅ f.obj :=
    Arrow.isoMk (Iso.refl f.obj.left) (Iso.refl f.obj.right) (by
      change 𝟙 f.obj.left ≫ f.obj.hom = f.obj.hom ≫ 𝟙 f.obj.right
      rw [Category.id_comp, Category.comp_id])
  WideSubcategory.isoMk e
    (by
      have : IsIso e.hom.left := by dsimp [e]; infer_instance
      have : IsIso e.hom.right := by dsimp [e]; infer_instance
      exact IsPullback.of_horiz_isIso ⟨e.hom.w⟩)
    (by
      have : IsIso e.inv.left := by dsimp [e]; infer_instance
      have : IsIso e.inv.right := by dsimp [e]; infer_instance
      exact IsPullback.of_horiz_isIso ⟨e.inv.w⟩)

/-- Definitional expansion of `ComposableArrowsCart.counitIsoComponent`. -/
lemma counitIsoComponent_def (f : ArrowCart C) :
    counitIsoComponent f =
      (let e : ((fromArrowCart C ⋙ toArrowCart C).obj f).obj ≅ f.obj :=
        Arrow.isoMk (Iso.refl f.obj.left) (Iso.refl f.obj.right) (by
          change 𝟙 f.obj.left ≫ f.obj.hom = f.obj.hom ≫ 𝟙 f.obj.right
          rw [Category.id_comp, Category.comp_id])
      WideSubcategory.isoMk e
        (by
          have : IsIso e.hom.left := by dsimp [e]; infer_instance
          have : IsIso e.hom.right := by dsimp [e]; infer_instance
          exact IsPullback.of_horiz_isIso ⟨e.hom.w⟩)
        (by
          have : IsIso e.inv.left := by dsimp [e]; infer_instance
          have : IsIso e.inv.right := by dsimp [e]; infer_instance
          exact IsPullback.of_horiz_isIso ⟨e.inv.w⟩)) := rfl

variable (C) in
/-- Equivalence of categories `ComposableArrowsCart C 1 ≌ ArrowCart C` identifying length-1 chains
and equifibered transformations with arrows and pullback squares. -/
@[simps]
def arrowCartEquiv : ComposableArrowsCart C 1 ≌ ArrowCart C where
  functor := toArrowCart C
  inverse := fromArrowCart C
  unitIso := NatIso.ofComponents unitIsoComponent
    (fun φ ↦ hom_ext (ComposableArrows.hom_ext₁
      (by change φ.hom.app 0 ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.app 0; simp)
      (by change φ.hom.app 1 ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.app 1; simp)))
  counitIso := NatIso.ofComponents counitIsoComponent
    (fun φ ↦ ArrowCart.hom_ext (by
      ext
      · change φ.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.left; simp
      · change φ.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.right; simp))
  functor_unitIso_comp F := ArrowCart.hom_ext (by
    ext
    · change 𝟙 (F.obj.obj 0) ≫ 𝟙 (F.obj.obj 0) = 𝟙 (F.obj.obj 0); simp
    · change 𝟙 (F.obj.obj 1) ≫ 𝟙 (F.obj.obj 1) = 𝟙 (F.obj.obj 1); simp)

variable (C) in
/-- Definitional expansion of `ComposableArrowsCart.arrowCartEquiv`. -/
lemma arrowCartEquiv_def :
    arrowCartEquiv C =
      { functor := toArrowCart C
        inverse := fromArrowCart C
        unitIso := NatIso.ofComponents unitIsoComponent
          (fun φ ↦ hom_ext (ComposableArrows.hom_ext₁
            (by change φ.hom.app 0 ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.app 0; simp)
            (by change φ.hom.app 1 ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.app 1; simp)))
        counitIso := NatIso.ofComponents counitIsoComponent
          (fun φ ↦ ArrowCart.hom_ext (by
            ext
            · change φ.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.left; simp
            · change φ.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom.right; simp))
        functor_unitIso_comp := fun F ↦ ArrowCart.hom_ext (by
          ext
          · change 𝟙 (F.obj.obj 0) ≫ 𝟙 (F.obj.obj 0) = 𝟙 (F.obj.obj 0); simp
          · change 𝟙 (F.obj.obj 1) ≫ 𝟙 (F.obj.obj 1) = 𝟙 (F.obj.obj 1); simp) } := rfl

end ComposableArrowsCart

end CartesianArrow

section CartesianArrowWitnesses

private lemma nontrivial_arrow_fin2 : Nontrivial (Arrow (Fin 2)) :=
  ⟨Arrow.mk (𝟙 (0 : Fin 2)), Arrow.mk (𝟙 (1 : Fin 2)),
    fun h ↦ Fin.zero_ne_one (congrArg Comma.left h)⟩

/-- Positive witness for `Arrow.pullbackMorphismProperty` on a nontrivial category with a
nontrivial arrow category (`Fin 2`). -/
theorem Arrow.exists_nontrivial_pullbackMorphismProperty :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Arrow C))
      (f g : Arrow C) (φ : f ⟶ g), Arrow.pullbackMorphismProperty C φ := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let f : Arrow (Fin 2) := Arrow.mk (𝟙 (0 : Fin 2))
  let g : Arrow (Fin 2) := Arrow.mk u
  let φ : f ⟶ g := Arrow.homMk (𝟙 (0 : Fin 2)) u (Subsingleton.elim _ _)
  refine ⟨Fin 2, inferInstance, inferInstance, nontrivial_arrow_fin2, f, g, φ, ?_⟩
  rw [Arrow.pullbackMorphismProperty_iff]
  exact IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (Arrow.w φ)
    (fun s ↦ s.fst)
    (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _))

/-- Negative non-tautology witness for `Arrow.pullbackMorphismProperty` on a nontrivial category
with a nontrivial arrow category (`Fin 2`): the square from `0 ⟶ 1` to `𝟙 1` is not a pullback
square. -/
theorem Arrow.exists_nontrivial_not_pullbackMorphismProperty :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Arrow C))
      (f g : Arrow C) (φ : f ⟶ g), ¬ Arrow.pullbackMorphismProperty C φ := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let f : Arrow (Fin 2) := Arrow.mk u
  let g : Arrow (Fin 2) := Arrow.mk (𝟙 (1 : Fin 2))
  let φ : f ⟶ g := Arrow.homMk u (𝟙 (1 : Fin 2)) (Subsingleton.elim _ _)
  refine ⟨Fin 2, inferInstance, inferInstance, nontrivial_arrow_fin2, f, g, φ, fun hpb ↦ ?_⟩
  rw [Arrow.pullbackMorphismProperty_iff] at hpb
  let m : (1 : Fin 2) ⟶ 0 := hpb.lift (𝟙 (1 : Fin 2)) (𝟙 (1 : Fin 2)) (Subsingleton.elim _ _)
  exact Nat.not_succ_le_zero 0 (leOfHom m)

end CartesianArrowWitnesses

end CategoryTheory
