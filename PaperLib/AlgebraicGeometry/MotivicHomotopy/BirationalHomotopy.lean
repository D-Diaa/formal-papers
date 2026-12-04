module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.BirationalPresheaf
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Unstable Birational Homotopy, \v{C}ech Nerves, and Connected Components

This module develops unstable birational homotopy theory on the smooth Nisnevich site
$\mathrm{Sm}_S$ (`AlgebraicGeometry.SmoothOver S`), proving Voevodsky's section-contraction lemma
for \v{C}ech nerves, the comparison theorems showing that Nisnevich and $\mathbb{A}^1$-weak
equivalences are inverted by birational localization, and the birational connected-components
isomorphism $\pi_0^b(\mathcal{Y}(X)) \cong \pi_0^{b\mathbb{A}^1}(X)$.

## Main declarations

- `AlgebraicGeometry.SmoothOver.SimplicialPresheaf`,
  `AlgebraicGeometry.SmoothOver.simplicialPresheafFlip`,
  `AlgebraicGeometry.SmoothOver.simplicialObjectFlip`,
  `AlgebraicGeometry.SmoothOver.constSimplicial`,
  `AlgebraicGeometry.SmoothOver.yonedaSimplicial`,
  `AlgebraicGeometry.SmoothOver.simplicialSchemeToPresheaf`,
  `AlgebraicGeometry.SmoothOver.cechNerve`, `AlgebraicGeometry.SmoothOver.cechAugmentation`,
  `AlgebraicGeometry.SmoothOver.cechNervePresheaf`,
  `AlgebraicGeometry.SmoothOver.cechAugmentationPresheaf`,
  `AlgebraicGeometry.SmoothOver.IsSimplicialHomotopyEquiv`,
  `AlgebraicGeometry.SmoothOver.isSimplicialHomotopyEquiv_cechAugmentation_of_section`:
  simplicial presheaves, \v{C}ech nerves of smooth morphisms, and contraction in the presence of
  a section.
- `AlgebraicGeometry.SmoothOver.IsUnstableBirationalEquivClass`,
  `AlgebraicGeometry.SmoothOver.birationalWeakEquiv`,
  `AlgebraicGeometry.SmoothOver.cechAugmentation_mem_birationalWeakEquiv`,
  `AlgebraicGeometry.SmoothOver.nisnevichCechAugmentations`,
  `AlgebraicGeometry.SmoothOver.nisnevichWeakEquiv`,
  `AlgebraicGeometry.SmoothOver.nisnevichWeakEquiv_le_birationalWeakEquiv`,
  `AlgebraicGeometry.SmoothOver.a1Proj_isIso_in_birationalLocalization`,
  `AlgebraicGeometry.SmoothOver.a1WeakEquiv`,
  `AlgebraicGeometry.SmoothOver.a1WeakEquiv_isInvertedBy_birationalLocalization`,
  `AlgebraicGeometry.SmoothOver.a1WeakEquiv_le_birationalWeakEquiv`,
  `AlgebraicGeometry.SmoothOver.birationalLocalizationFunctor`,
  `AlgebraicGeometry.SmoothOver.pi0b`, `AlgebraicGeometry.SmoothOver.pi0bMap`,
  `AlgebraicGeometry.SmoothOver.pi0bUnit`,
  `AlgebraicGeometry.SmoothOver.birationalConnectedComponentsIso`: unstable birational weak
  equivalences, localization comparisons, and the birational connected-components isomorphism.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.SmoothOver

/-! ### 1. Simplicial Presheaves, \v{C}ech Nerves, and the Section-Contraction Lemma -/

section SimplicialAndCech

variable {S : Scheme.{u}}

/-- The category of simplicial presheaves on `SmoothOver S`. -/
abbrev SimplicialPresheaf (S : Scheme.{u}) := (SmoothOver S)ᵒᵖ ⥤ SSet.{u}

/-- Flipping arguments from `SimplicialPresheaf S` to
`SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u)`. -/
def simplicialPresheafFlip (S : Scheme.{u}) :
    SimplicialPresheaf S ⥤ SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u) where
  obj F :=
    { obj := fun n ↦ { obj := fun U ↦ (F.obj U).obj n, map := fun g ↦ (F.map g).app n }
      map := fun α ↦ { app := fun U ↦ (F.obj U).map α } }
  map φ := { app := fun n ↦ { app := fun U ↦ (φ.app U).app n } }

@[simp]
theorem simplicialPresheafFlip_obj_obj_obj (S : Scheme.{u}) (F : SimplicialPresheaf S)
    (n : SimplexCategoryᵒᵖ) (U : (SmoothOver S)ᵒᵖ) :
    (((simplicialPresheafFlip S).obj F).obj n).obj U = (F.obj U).obj n := rfl

@[simp]
theorem simplicialPresheafFlip_map_app_app (S : Scheme.{u}) {F G : SimplicialPresheaf S}
    (φ : F ⟶ G) (n : SimplexCategoryᵒᵖ) (U : (SmoothOver S)ᵒᵖ) :
    (((simplicialPresheafFlip S).map φ).app n).app U = (φ.app U).app n := rfl

/-- Flipping arguments from `SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u)` to
`SimplicialPresheaf S`. -/
def simplicialObjectFlip (S : Scheme.{u}) :
    SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u) ⥤ SimplicialPresheaf S where
  obj X :=
    { obj := fun U ↦ { obj := fun n ↦ (X.obj n).obj U, map := fun α ↦ (X.map α).app U }
      map := fun g ↦ { app := fun n ↦ (X.obj n).map g } }
  map φ := { app := fun U ↦ { app := fun n ↦ (φ.app n).app U } }

@[simp]
theorem simplicialObjectFlip_obj_obj_obj (S : Scheme.{u})
    (X : SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u))
    (U : (SmoothOver S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    (((simplicialObjectFlip S).obj X).obj U).obj n = (X.obj n).obj U := rfl

@[simp]
theorem simplicialObjectFlip_map_app_app (S : Scheme.{u})
    {X Y : SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u)}
    (φ : X ⟶ Y) (U : (SmoothOver S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    (((simplicialObjectFlip S).map φ).app U).app n = (φ.app n).app U := rfl

/-- The constant simplicial presheaf functor from presheaves of types to `SimplicialPresheaf S`. -/
def constSimplicial (S : Scheme.{u}) :
    ((SmoothOver S)ᵒᵖ ⥤ Type u) ⥤ SimplicialPresheaf S :=
  (Functor.whiskeringRight (SmoothOver S)ᵒᵖ (Type u) SSet.{u}).obj (SimplicialObject.const (Type u))

/-- Definitional expansion of `SmoothOver.constSimplicial`. -/
theorem constSimplicial_def (S : Scheme.{u}) :
    constSimplicial S =
      (Functor.whiskeringRight (SmoothOver S)ᵒᵖ (Type u) SSet.{u}).obj
        (SimplicialObject.const (Type u)) :=
  rfl

/-- The Yoneda embedding of `SmoothOver S` into `SimplicialPresheaf S` as constant simplicial
presheaves. -/
def yonedaSimplicial (S : Scheme.{u}) : SmoothOver S ⥤ SimplicialPresheaf S :=
  yoneda ⋙ constSimplicial S

/-- Definitional expansion of `SmoothOver.yonedaSimplicial`. -/
theorem yonedaSimplicial_def (S : Scheme.{u}) :
    yonedaSimplicial S = yoneda ⋙ constSimplicial S := rfl

/-- The representable simplicial presheaf associated to a simplicial object in `SmoothOver S`. -/
def simplicialSchemeToPresheaf (S : Scheme.{u}) :
    SimplicialObject (SmoothOver S) ⥤ SimplicialPresheaf S :=
  (SimplicialObject.whiskering (SmoothOver S) ((SmoothOver S)ᵒᵖ ⥤ Type u)).obj yoneda ⋙
    simplicialObjectFlip S

/-- Natural isomorphism identifying `simplicialSchemeToPresheaf` on a constant simplicial object
with `yonedaSimplicial`. -/
def simplicialSchemeToPresheafConstIso (S : Scheme.{u}) (X : SmoothOver S) :
    (simplicialSchemeToPresheaf S).obj ((SimplicialObject.const (SmoothOver S)).obj X) ≅
      (yonedaSimplicial S).obj X :=
  NatIso.ofComponents
    (fun U ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      ext f
      simp [simplicialSchemeToPresheaf, simplicialObjectFlip, yonedaSimplicial, constSimplicial]
      rfl))
    (fun _ ↦ by ext _ _; rfl)

private lemma hasWidePullback_and_etale_of_smooth {U X : SmoothOver S} (p : U ⟶ X)
    [Smooth ((forget S).map p).left] :
    ∀ n : ℕ, ∃ (W : SmoothOver S) (b : W ⟶ X) (π : Fin (n + 1) → (W ⟶ U))
      (hπ : ∀ i, π i ≫ p = b),
      Nonempty (IsLimit (WidePullbackShape.mkCone
        (F := WidePullbackShape.wideCospan X (fun _ : Fin (n + 1) ↦ U) (fun _ ↦ p))
        b π hπ)) ∧
      (Etale ((forgetToScheme S).map p) → Etale ((forgetToScheme S).map b))
  | 0 => by
    refine ⟨U, p, fun _ ↦ 𝟙 U, fun _ ↦ Category.id_comp p, ⟨?_⟩, id⟩
    refine IsLimit.mk (fun s ↦ s.π.app (.some 0)) ?_ ?_
    · rintro s (_ | i)
      · simpa using s.w (WidePullbackShape.Hom.term 0)
      · fin_cases i; simp
    · intro s m hm
      simpa using hm (.some 0)
  | n + 1 => by
    obtain ⟨Wn, bn, πn, hπn, ⟨hlimn⟩, hetn⟩ := hasWidePullback_and_etale_of_smooth p n
    have : HasPullback bn p := hasPullback_of_smooth_right bn p
    let W := pullback bn p
    let b : W ⟶ X := pullback.fst bn p ≫ bn
    let π : Fin (n + 2) → (W ⟶ U) :=
      Fin.lastCases (pullback.snd bn p) (fun i ↦ pullback.fst bn p ≫ πn i)
    have hπ : ∀ i, π i ≫ p = b := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [π, b, pullback.condition]
      · simp [π, b, hπn j]
    refine ⟨W, b, π, hπ, ⟨?_⟩, fun hp_et ↦ ?_⟩
    · refine IsLimit.mk
        (fun s ↦
          let cn : Cone (WidePullbackShape.wideCospan X (fun _ : Fin (n + 1) ↦ U) (fun _ ↦ p)) :=
            WidePullbackShape.mkCone (s.π.app .none) (fun i ↦ s.π.app (.some i.castSucc))
              (fun i ↦ s.w (.term i.castSucc))
          pullback.lift (hlimn.lift cn) (s.π.app (.some (Fin.last (n + 1)))) (by
            have h1 := hlimn.fac cn .none
            have h2 := s.w (.term (Fin.last (n + 1)))
            simpa [cn] using h1.trans h2.symm))
        ?_ ?_
      · rintro s (_ | i)
        · dsimp only [WidePullbackShape.mkCone_π_app, b]
          rw [pullback.lift_fst_assoc]
          exact hlimn.fac _ .none
        · dsimp only [WidePullbackShape.mkCone_π_app]
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [π]
          · simp only [π, Fin.lastCases_castSucc, pullback.lift_fst_assoc]
            exact hlimn.fac _ (.some j)
      · intro s m hm
        let cn : Cone (WidePullbackShape.wideCospan X (fun _ : Fin (n + 1) ↦ U) (fun _ ↦ p)) :=
          WidePullbackShape.mkCone (s.π.app .none) (fun i ↦ s.π.app (.some i.castSucc))
            (fun i ↦ s.w (.term i.castSucc))
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          apply hlimn.hom_ext
          rintro (_ | j)
          · have hb := hm .none
            simp only [WidePullbackShape.mkCone_π_app, b] at hb ⊢
            rw [Category.assoc, hb]
            exact (hlimn.fac cn .none).symm
          · have hmj := hm (.some j.castSucc)
            simp only [WidePullbackShape.mkCone_π_app, π, Fin.lastCases_castSucc] at hmj ⊢
            rw [Category.assoc, hmj]
            exact (hlimn.fac cn (.some j)).symm
        · simpa [π] using hm (.some (Fin.last (n + 1)))
    · have : Etale ((forgetToScheme S).map bn) := hetn hp_et
      let _ := createsPullbackOfSmoothRight bn p
      have : PreservesLimit (cospan bn p) (forgetToScheme S) := by
        rw [forgetToScheme_def]; exact Limits.comp_preservesLimit (forget S) (Over.forget S)
      have hpbS := Functor.map_isPullback (forgetToScheme S) (IsPullback.of_hasPullback bn p)
      have : Etale ((forgetToScheme S).map (pullback.fst bn p)) :=
        MorphismProperty.of_isPullback hpbS.flip hp_et
      rw [(forgetToScheme S).map_comp]; infer_instance

/-- Every smooth morphism `p : U ⟶ X` in `SmoothOver S` admits all finite wide pullbacks
`U ×_X ⋯ ×_X U` in `SmoothOver S`. -/
theorem hasWidePullback_of_smooth {U X : SmoothOver S} (p : U ⟶ X)
    [Smooth ((forget S).map p).left] (n : ℕ) :
    HasWidePullback.{0} X (fun _ : Fin (n + 1) ↦ U) (fun _ ↦ p) := by
  obtain ⟨_, _, _, _, ⟨hlim⟩, _⟩ := hasWidePullback_and_etale_of_smooth p n
  exact ⟨⟨⟨_, hlim⟩⟩⟩

/-- Every morphism in `SmoothOver S` whose underlying scheme map is \'etale has smooth underlying
scheme morphism. -/
theorem smooth_of_etale_forgetToScheme {U X : SmoothOver S} (p : U ⟶ X)
    (hp : Etale ((forgetToScheme S).map p)) : Smooth ((forget S).map p).left := by
  have : Etale ((forget S).map p).left := by rwa [← forgetToScheme_map]
  exact SmoothOfRelativeDimension.smooth 0 _

private lemma etale_widePullback_base {U X : SmoothOver S} (p : U ⟶ X)
    [Etale ((forgetToScheme S).map p)] (n : ℕ)
    [HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom)] :
    Etale ((forgetToScheme S).map (WidePullback.base (B := (Arrow.mk p).right)
      (objs := fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (arrows := fun _ ↦ (Arrow.mk p).hom))) := by
  have : Smooth ((forget S).map p).left := smooth_of_etale_forgetToScheme p inferInstance
  obtain ⟨W, b, π, _, ⟨hlim⟩, het⟩ := hasWidePullback_and_etale_of_smooth p n
  have : Etale ((forgetToScheme S).map b) := het inferInstance
  let c : LimitCone (WidePullbackShape.wideCospan (Arrow.mk p).right
      (fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom)) := ⟨_, hlim⟩
  let e : widePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom) ≅ W :=
    limit.isoLimitCone c
  have he : e.hom ≫ b = WidePullback.base _ := limit.isoLimitCone_hom_π c .none
  rw [← he, (forgetToScheme S).map_comp]; infer_instance

/-- The \v{C}ech nerve of a smooth morphism `p : U ⟶ X` in `SmoothOver S`, constructed via
Mathlib's `CategoryTheory.Arrow.cechNerve`. -/
def cechNerve {U X : SmoothOver S} (p : U ⟶ X) [Smooth ((forget S).map p).left] :
    SimplicialObject (SmoothOver S) :=
  have : ∀ n, HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom) :=
    hasWidePullback_of_smooth p
  (Arrow.mk p).cechNerve

/-- The augmentation morphism from `cechNerve p` to the constant simplicial object on `X`. -/
def cechAugmentation {U X : SmoothOver S} (p : U ⟶ X) [Smooth ((forget S).map p).left] :
    cechNerve p ⟶ (SimplicialObject.const (SmoothOver S)).obj X :=
  have : ∀ n, HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom) :=
    hasWidePullback_of_smooth p
  (Arrow.mk p).augmentedCechNerve.hom

/-- The representable simplicial presheaf of the \v{C}ech nerve of a smooth morphism `p`. -/
def cechNervePresheaf {U X : SmoothOver S} (p : U ⟶ X) [Smooth ((forget S).map p).left] :
    SimplicialPresheaf S :=
  (simplicialSchemeToPresheaf S).obj (cechNerve p)

/-- The augmentation morphism `cechNervePresheaf p ⟶ (yonedaSimplicial S).obj X` in
`SimplicialPresheaf S`. -/
def cechAugmentationPresheaf {U X : SmoothOver S} (p : U ⟶ X) [Smooth ((forget S).map p).left] :
    cechNervePresheaf p ⟶ (yonedaSimplicial S).obj X :=
  (simplicialSchemeToPresheaf S).map (cechAugmentation p) ≫
    (simplicialSchemeToPresheafConstIso S X).hom

/-- A morphism `f : F ⟶ G` in `SimplicialPresheaf S` is a simplicial homotopy equivalence if it
admits a homotopy inverse `g : G ⟶ F` with combinatorial simplicial homotopies `f ≫ g ~ 𝟙 F` and
`g ≫ f ~ 𝟙 G`. -/
def IsSimplicialHomotopyEquiv {F G : SimplicialPresheaf S} (f : F ⟶ G) : Prop :=
  ∃ g : G ⟶ F,
    Nonempty (SimplicialObject.Homotopy ((simplicialPresheafFlip S).map (f ≫ g)) (𝟙 _)) ∧
    Nonempty (SimplicialObject.Homotopy ((simplicialPresheafFlip S).map (g ≫ f)) (𝟙 _))

/-- Definitional expansion of `SmoothOver.IsSimplicialHomotopyEquiv`. -/
theorem isSimplicialHomotopyEquiv_def {F G : SimplicialPresheaf S} (f : F ⟶ G) :
    IsSimplicialHomotopyEquiv f ↔
      ∃ g : G ⟶ F,
        Nonempty (SimplicialObject.Homotopy ((simplicialPresheafFlip S).map (f ≫ g)) (𝟙 _)) ∧
        Nonempty (SimplicialObject.Homotopy ((simplicialPresheafFlip S).map (g ≫ f)) (𝟙 _)) :=
  Iff.rfl

/-- Every isomorphism in `SimplicialPresheaf S` is a simplicial homotopy equivalence. -/
theorem isSimplicialHomotopyEquiv_of_isIso {F G : SimplicialPresheaf S} (f : F ⟶ G) [IsIso f] :
    IsSimplicialHomotopyEquiv f :=
  ⟨inv f,
    ⟨by rw [IsIso.hom_inv_id, (simplicialPresheafFlip S).map_id]
        exact SimplicialObject.Homotopy.refl _⟩,
    ⟨by rw [IsIso.inv_hom_id, (simplicialPresheafFlip S).map_id]
        exact SimplicialObject.Homotopy.refl _⟩⟩

@[simp]
theorem isSimplicialHomotopyEquiv_id (F : SimplicialPresheaf S) :
    IsSimplicialHomotopyEquiv (𝟙 F) :=
  isSimplicialHomotopyEquiv_of_isIso (𝟙 F)

/-- **Voevodsky Section-Contraction Lemma.** If a smooth morphism `p : U ⟶ X` in `SmoothOver S`
admits a section `s : X ⟶ U` (`s ≫ p = 𝟙 X`), then its \v{C}ech augmentation
`cechAugmentationPresheaf p` is a simplicial homotopy equivalence. -/
theorem isSimplicialHomotopyEquiv_cechAugmentation_of_section {U X : SmoothOver S}
    (p : U ⟶ X) [Smooth ((forget S).map p).left] (s : X ⟶ U) (hs : s ≫ p = 𝟙 X) :
    IsSimplicialHomotopyEquiv (cechAugmentationPresheaf p) := by
  have : ∀ n, HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (n + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom) :=
    hasWidePullback_of_smooth p
  let ed : SimplicialObject.Augmented.ExtraDegeneracy (Arrow.mk p).augmentedCechNerve :=
    Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk p) ⟨s, hs⟩
  let edY := ed.map yoneda
  let g₀ : (simplicialSchemeToPresheaf S).obj ((SimplicialObject.const (SmoothOver S)).obj X) ⟶
      (simplicialSchemeToPresheaf S).obj (cechNerve p) :=
    (simplicialObjectFlip S).map edY.section_
  let g : (yonedaSimplicial S).obj X ⟶ cechNervePresheaf p :=
    (simplicialSchemeToPresheafConstIso S X).inv ≫ g₀
  refine ⟨g, ⟨?_⟩, ⟨?_⟩⟩
  · have hfg : (simplicialPresheafFlip S).map (cechAugmentationPresheaf p ≫ g) =
        ((SimplicialObject.whiskering _ _).obj yoneda).map (cechAugmentation p) ≫ edY.section_ := by
      have h1 : cechAugmentationPresheaf p ≫ g =
          (simplicialSchemeToPresheaf S).map (cechAugmentation p) ≫ g₀ := by
        change ((simplicialSchemeToPresheaf S).map (cechAugmentation p) ≫
            (simplicialSchemeToPresheafConstIso S X).hom) ≫
            ((simplicialSchemeToPresheafConstIso S X).inv ≫ g₀) = _
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      rw [h1]
      ext n U f; rfl
    rw [hfg]; exact edY.homotopy
  · have hcomp : g₀ ≫ (simplicialSchemeToPresheaf S).map (cechAugmentation p) = 𝟙 _ := by
      have hsec := congrArg (simplicialObjectFlip S).map edY.section_comp_hom
      rw [(simplicialObjectFlip S).map_comp, (simplicialObjectFlip S).map_id] at hsec
      exact hsec
    have hgf : g ≫ cechAugmentationPresheaf p = 𝟙 _ := by
      change ((simplicialSchemeToPresheafConstIso S X).inv ≫ g₀) ≫
          ((simplicialSchemeToPresheaf S).map (cechAugmentation p) ≫
            (simplicialSchemeToPresheafConstIso S X).hom) = _
      rw [Category.assoc, ← Category.assoc g₀, hcomp, Category.id_comp, Iso.inv_hom_id]
    rw [hgf, (simplicialPresheafFlip S).map_id]
    exact SimplicialObject.Homotopy.refl _

end SimplicialAndCech

/-! ### 2. Unstable Birational Weak Equivalences and Comparison Theorems -/

section BirationalLocalization

variable {S : Scheme.{u}}

/-- An unstable birational weak equivalence class on `SimplicialPresheaf S` contains all simplicial
homotopy equivalences, satisfies 2-out-of-3, contains the Yoneda image of every dense open
immersion, and is closed under levelwise weak equivalences of simplicial objects in
`SmoothOver S`. -/
def IsUnstableBirationalEquivClass (W : MorphismProperty (SimplicialPresheaf S)) : Prop :=
  (∀ ⦃F G : SimplicialPresheaf S⦄ (f : F ⟶ G), IsSimplicialHomotopyEquiv f → W f) ∧
  W.HasTwoOutOfThreeProperty ∧
  (∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X), IsDenseOpenImmersion j →
    W ((yonedaSimplicial S).map j)) ∧
  (∀ ⦃X Y : SimplicialObject (SmoothOver S)⦄ (φ : X ⟶ Y),
    (∀ n : SimplexCategoryᵒᵖ, W ((yonedaSimplicial S).map (φ.app n))) →
    W ((simplicialSchemeToPresheaf S).map φ))

/-- Characterization of unstable birational weak equivalence classes. -/
@[grind =]
theorem isUnstableBirationalEquivClass_iff {W : MorphismProperty (SimplicialPresheaf S)} :
    IsUnstableBirationalEquivClass W ↔
      (∀ ⦃F G : SimplicialPresheaf S⦄ (f : F ⟶ G), IsSimplicialHomotopyEquiv f → W f) ∧
      W.HasTwoOutOfThreeProperty ∧
      (∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X), IsDenseOpenImmersion j →
        W ((yonedaSimplicial S).map j)) ∧
      (∀ ⦃X Y : SimplicialObject (SmoothOver S)⦄ (φ : X ⟶ Y),
        (∀ n : SimplexCategoryᵒᵖ, W ((yonedaSimplicial S).map (φ.app n))) →
        W ((simplicialSchemeToPresheaf S).map φ)) :=
  Iff.rfl

/-- The minimal unstable birational weak equivalence class on `SimplicialPresheaf S`. -/
def birationalWeakEquiv (S : Scheme.{u}) : MorphismProperty (SimplicialPresheaf S) :=
  fun _ _ f ↦ ∀ W, IsUnstableBirationalEquivClass W → W f

/-- `birationalWeakEquiv S` itself satisfies `IsUnstableBirationalEquivClass`. -/
theorem isUnstableBirationalEquivClass_birationalWeakEquiv (S : Scheme.{u}) :
    IsUnstableBirationalEquivClass (birationalWeakEquiv S) := by
  refine ⟨fun _ _ f hf W hW ↦ hW.1 f hf, ?_, fun _ _ j hj W hW ↦ hW.2.2.1 j hj,
    fun _ _ φ hφ W hW ↦ hW.2.2.2 φ (fun n ↦ hφ n W hW)⟩
  have : (birationalWeakEquiv S).IsStableUnderComposition :=
    ⟨fun _ _ hf hg W hW ↦ hW.2.1.comp_mem _ _ (hf W hW) (hg W hW)⟩
  have : (birationalWeakEquiv S).HasOfPostcompProperty (birationalWeakEquiv S) :=
    ⟨fun _ _ hf hfg W hW ↦ hW.2.1.of_postcomp _ _ (hf W hW) (hfg W hW)⟩
  have : (birationalWeakEquiv S).HasOfPrecompProperty (birationalWeakEquiv S) :=
    ⟨fun _ _ hg hfg W hW ↦ hW.2.1.of_precomp _ _ (hg W hW) (hfg W hW)⟩
  exact ⟨⟩

private lemma isPullback_mapCechNerve {UV U V X : SmoothOver S}
    {qV : UV ⟶ U} {pV : UV ⟶ V} {p : U ⟶ X} {j : V ⟶ X}
    (hpb : IsPullback qV pV p j)
    [∀ m, HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (m + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom)]
    [∀ m, HasWidePullback.{0} (Arrow.mk pV).right
      (fun _ : Fin (m + 1) ↦ (Arrow.mk pV).left) (fun _ ↦ (Arrow.mk pV).hom)]
    (n : SimplexCategoryᵒᵖ) :
    IsPullback ((Arrow.mapCechNerve (Arrow.homMk qV j hpb.w)).app n)
      (WidePullback.base (B := (Arrow.mk pV).right)
        (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk pV).left)
        (arrows := fun _ ↦ (Arrow.mk pV).hom))
      (WidePullback.base (B := (Arrow.mk p).right)
        (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk p).left)
        (arrows := fun _ ↦ (Arrow.mk p).hom))
      j := by
  let F : Arrow.mk pV ⟶ Arrow.mk p := Arrow.homMk qV j hpb.w
  have hw : (Arrow.mapCechNerve F).app n ≫
      WidePullback.base (B := (Arrow.mk p).right)
        (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk p).left)
        (arrows := fun _ ↦ (Arrow.mk p).hom) =
      WidePullback.base (B := (Arrow.mk pV).right)
        (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk pV).left)
        (arrows := fun _ ↦ (Arrow.mk pV).hom) ≫ j := by
    rw [Arrow.mapCechNerve_app, WidePullback.lift_base]; rfl
  refine IsPullback.of_isLimit (c := PullbackCone.mk ((Arrow.mapCechNerve F).app n)
    (WidePullback.base (B := (Arrow.mk pV).right)
      (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk pV).left)
      (arrows := fun _ ↦ (Arrow.mk pV).hom)) hw) <| PullbackCone.IsLimit.mk _
      (fun s ↦ WidePullback.lift (B := (Arrow.mk pV).right)
        (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk pV).left)
        (arrows := fun _ ↦ (Arrow.mk pV).hom) (s.snd : s.pt ⟶ (Arrow.mk pV).right)
        (fun i ↦ hpb.lift (s.fst ≫ WidePullback.π (B := (Arrow.mk p).right)
          (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk p).left)
          (fun _ ↦ (Arrow.mk p).hom) i) s.snd (by
          rw [Category.assoc]
          change s.fst ≫ WidePullback.π (fun _ ↦ (Arrow.mk p).hom) i ≫ (Arrow.mk p).hom = _
          rw [WidePullback.π_arrow, s.condition]))
        (fun i ↦ hpb.lift_snd _ _ _))
      (fun s ↦ by
        apply WidePullback.hom_ext
        · intro i
          rw [Category.assoc, Arrow.mapCechNerve_app, WidePullback.lift_π,
            WidePullback.lift_π_assoc]
          exact hpb.lift_fst _ _ _
        · rw [Category.assoc, Arrow.mapCechNerve_app, WidePullback.lift_base,
            WidePullback.lift_base_assoc]
          exact s.condition.symm)
      (fun s ↦ WidePullback.lift_base _ _ _ _)
      (fun s m hm₁ hm₂ ↦ by
        apply WidePullback.hom_ext
        · intro i
          rw [WidePullback.lift_π]
          apply hpb.hom_ext
          · rw [hpb.lift_fst]
            have h1 := congrArg (· ≫ WidePullback.π (B := (Arrow.mk p).right)
              (objs := fun _ : Fin (n.unop.len + 1) ↦ (Arrow.mk p).left)
              (fun _ ↦ (Arrow.mk p).hom) i) hm₁
            rw [Category.assoc, Arrow.mapCechNerve_app, WidePullback.lift_π] at h1
            exact h1
          · rw [hpb.lift_snd]
            change m ≫ WidePullback.π (fun _ ↦ (Arrow.mk pV).hom) i ≫ (Arrow.mk pV).hom = _
            rw [WidePullback.π_arrow]
            exact hm₂
        · rw [WidePullback.lift_base]
          exact hm₂)

/-- **\v{C}ech Augmentation Lemma.** For any Nisnevich covering `p : U ⟶ X` in
`SmoothOver (Spec (.of k))`, the \v{C}ech augmentation `cechAugmentationPresheaf p` belongs to
every unstable birational weak equivalence class `W`. -/
theorem cechAugmentation_mem_birationalWeakEquiv {k : Type u} [Field k]
    {U X : SmoothOver (Spec (.of k))} (p : U ⟶ X)
    (hp : IsNisnevichCovering (fun _ : PUnit.{1} ↦ p))
    (W : MorphismProperty (SimplicialPresheaf (Spec (.of k))))
    (hW : IsUnstableBirationalEquivClass W) :
    have : Smooth ((forget (Spec (.of k))).map p).left :=
      smooth_of_etale_forgetToScheme p (hp.etale PUnit.unit)
    W (cechAugmentationPresheaf p) := by
  have hp_et : Etale ((forgetToScheme (Spec (.of k))).map p) := hp.etale PUnit.unit
  have hp_sm : Smooth ((forget (Spec (.of k))).map p).left :=
    smooth_of_etale_forgetToScheme p hp_et
  obtain ⟨V, j, s, hj, hs⟩ := exists_denseOpenImmersion_section_of_isNisnevichCovering p hp
  have : HasPullback j p := hasPullback_of_smooth_right j p
  let UV : SmoothOver (Spec (.of k)) := pullback j p
  let pV : UV ⟶ V := pullback.fst j p
  let qV : UV ⟶ U := pullback.snd j p
  have hpb : IsPullback qV pV p j := (IsPullback.of_hasPullback j p).flip
  have hpV_et : Etale ((forgetToScheme (Spec (.of k))).map pV) := by
    let _ := createsPullbackOfSmoothRight j p
    have : PreservesLimit (cospan j p) (forgetToScheme (Spec (.of k))) := by
      rw [forgetToScheme_def]
      exact Limits.comp_preservesLimit (forget (Spec (.of k))) (Over.forget (Spec (.of k)))
    exact MorphismProperty.of_isPullback
      (Functor.map_isPullback (forgetToScheme (Spec (.of k))) (IsPullback.of_hasPullback j p)).flip
      hp_et
  have hpV_sm : Smooth ((forget (Spec (.of k))).map pV).left :=
    smooth_of_etale_forgetToScheme pV hpV_et
  let sV : V ⟶ UV := pullback.lift (𝟙 V) s (by rw [Category.id_comp, hs])
  have hsV : sV ≫ pV = 𝟙 V := pullback.lift_fst _ _ _
  have : ∀ m, HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (m + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom) :=
    hasWidePullback_of_smooth p
  have : ∀ m, HasWidePullback.{0} (Arrow.mk pV).right
      (fun _ : Fin (m + 1) ↦ (Arrow.mk pV).left) (fun _ ↦ (Arrow.mk pV).hom) :=
    hasWidePullback_of_smooth pV
  let F : Arrow.mk pV ⟶ Arrow.mk p := Arrow.homMk qV j hpb.w
  let φ : cechNerve pV ⟶ cechNerve p := Arrow.mapCechNerve F
  have hsq₀ : φ ≫ cechAugmentation p = cechAugmentation pV ≫ (SimplicialObject.const _).map j := by
    ext n
    exact WidePullback.lift_base (fun _ ↦ (Arrow.mk p).hom) _ _ _
  have hsq : (simplicialSchemeToPresheaf (Spec (.of k))).map φ ≫ cechAugmentationPresheaf p =
      cechAugmentationPresheaf pV ≫ (yonedaSimplicial (Spec (.of k))).map j := by
    dsimp only [cechAugmentationPresheaf, cechNervePresheaf]
    rw [← Category.assoc, ← (simplicialSchemeToPresheaf (Spec (.of k))).map_comp, hsq₀,
      (simplicialSchemeToPresheaf (Spec (.of k))).map_comp, Category.assoc]
    congr 1
  have hφ_mem : W ((simplicialSchemeToPresheaf (Spec (.of k))).map φ) := by
    apply hW.2.2.2 φ
    intro n
    apply hW.2.2.1
    have hpb_n := isPullback_mapCechNerve hpb n
    exact @isDenseOpenImmersion_of_isPullback_etale _ _ _ _ _ _ _ _ _ hpb_n.flip hj
      (etale_widePullback_base p n.unop.len)
  have haugV_mem : W (cechAugmentationPresheaf pV) :=
    hW.1 _ (isSimplicialHomotopyEquiv_cechAugmentation_of_section pV sV hsV)
  have hj_mem : W ((yonedaSimplicial (Spec (.of k))).map j) := hW.2.2.1 j hj
  have hcomp_mem :
      W ((simplicialSchemeToPresheaf (Spec (.of k))).map φ ≫ cechAugmentationPresheaf p) :=
    hsq ▸ hW.2.1.comp_mem _ _ haugV_mem hj_mem
  exact hW.2.1.of_precomp _ _ hφ_mem hcomp_mem

/-- The class of \v{C}ech augmentations of Nisnevich coverings in `SmoothOver S`. -/
def nisnevichCechAugmentations (S : Scheme.{u}) : MorphismProperty (SimplicialPresheaf S) :=
  fun F G f ↦ ∃ (U X : SmoothOver S) (p : U ⟶ X)
    (hp : IsNisnevichCovering (fun _ : PUnit.{1} ↦ p)),
    have : Smooth ((forget S).map p).left :=
      smooth_of_etale_forgetToScheme p (hp.etale PUnit.unit)
    ∃ (eF : F ≅ cechNervePresheaf p) (eG : G ≅ (yonedaSimplicial S).obj X),
      f = eF.hom ≫ cechAugmentationPresheaf p ≫ eG.inv

/-- The class of Nisnevich weak equivalences generated by simplicial homotopy equivalences and
Nisnevich \v{C}ech augmentations under 2-out-of-3. -/
def nisnevichWeakEquiv (S : Scheme.{u}) : MorphismProperty (SimplicialPresheaf S) :=
  fun _ _ f ↦ ∀ W : MorphismProperty (SimplicialPresheaf S),
    (∀ ⦃A B⦄ (g : A ⟶ B), IsSimplicialHomotopyEquiv g → W g) →
    W.HasTwoOutOfThreeProperty →
    nisnevichCechAugmentations S ≤ W →
    W f

/-- Every Nisnevich weak equivalence on `SimplicialPresheaf (Spec (.of k))` belongs to every
unstable birational weak equivalence class `W`. -/
theorem nisnevichWeakEquiv_le_birationalWeakEquiv {k : Type u} [Field k]
    (W : MorphismProperty (SimplicialPresheaf (Spec (.of k))))
    (hW : IsUnstableBirationalEquivClass W) :
    nisnevichWeakEquiv (Spec (.of k)) ≤ W := by
  intro F G f hf
  apply hf W hW.1 hW.2.1
  rintro A B g ⟨U, X, p, hp, eA, eB, rfl⟩
  have : Smooth ((forget (Spec (.of k))).map p).left :=
    smooth_of_etale_forgetToScheme p (hp.etale PUnit.unit)
  have h1 : W eA.hom := hW.1 eA.hom (isSimplicialHomotopyEquiv_of_isIso _)
  have h2 : W (cechAugmentationPresheaf p) := cechAugmentation_mem_birationalWeakEquiv p hp W hW
  have h3 : W eB.inv := hW.1 eB.inv (isSimplicialHomotopyEquiv_of_isIso _)
  exact hW.2.1.comp_mem _ _ h1 (hW.2.1.comp_mem _ _ h2 h3)

/-- **$\mathbb{A}^1$-Projection Isomorphism in Birational Localization.** For any base scheme $S$,
any functor `L : SimplicialPresheaf S ⥤ H` inverting the Yoneda image of every dense open immersion
in `SmoothOver S`, and any `X : SmoothOver S`, the projection `X ⨯ 𝔸¹_S ⟶ X` becomes an
isomorphism under `yonedaSimplicial S ⋙ L`. -/
theorem a1Proj_isIso_of_inverts_denseOpen {H : Type*} [Category.{v} H]
    (L : SimplicialPresheaf S ⥤ H)
    (hL : ∀ ⦃U X : SmoothOver S⦄ (j : U ⟶ X),
      IsDenseOpenImmersion j → IsIso (L.map ((yonedaSimplicial S).map j)))
    (X : SmoothOver S) :
    IsIso (L.map ((yonedaSimplicial S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X))) := by
  let pX : X ⨯ affineLine S ⟶ X := Limits.prod.fst
  let LpX := L.map ((yonedaSimplicial S).map pX)
  have hbij : ∀ Z : H, Function.Bijective (fun (φ : L.obj ((yonedaSimplicial S).obj X) ⟶ Z) ↦
      LpX ≫ φ) := fun Z ↦ by
    let FZ : (SmoothOver S)ᵒᵖ ⥤ Type v :=
      { obj := fun Y ↦ L.obj ((yonedaSimplicial S).obj Y.unop) ⟶ Z
        map := fun g ↦ TypeCat.ofHom (fun φ ↦ L.map ((yonedaSimplicial S).map g.unop) ≫ φ)
        map_id := fun _ ↦ by ext φ; simp
        map_comp := fun _ _ ↦ by ext φ; simp }
    exact isA1Invariant_of_denseOpen_bijective FZ (fun U Y j hj ↦ by
      have : IsIso (L.map ((yonedaSimplicial S).map j)) := hL j hj
      refine ⟨fun φ₁ φ₂ h ↦ (cancel_epi (L.map ((yonedaSimplicial S).map j))).mp h,
        fun ψ ↦ ⟨inv (L.map ((yonedaSimplicial S).map j)) ≫ ψ, by
          change L.map ((yonedaSimplicial S).map j) ≫
            (inv (L.map ((yonedaSimplicial S).map j)) ≫ ψ) = ψ
          simp⟩⟩) X
  obtain ⟨q, hq⟩ := (hbij (L.obj ((yonedaSimplicial S).obj (X ⨯ affineLine S)))).2 (𝟙 _)
  dsimp only at hq
  have hq' : q ≫ LpX = 𝟙 _ := (hbij (L.obj ((yonedaSimplicial S).obj X))).1 (by
    dsimp only
    rw [Category.comp_id, ← Category.assoc, hq, Category.id_comp])
  exact ⟨⟨q, hq, hq'⟩⟩

/-- In the localization `W.Localization` of any unstable birational weak equivalence class `W`, the
projection `X ⨯ affineLine S ⟶ X` is inverted for every `X : SmoothOver S`. -/
theorem a1Proj_isIso_in_birationalLocalization
    (W : MorphismProperty (SimplicialPresheaf S)) (hW : IsUnstableBirationalEquivClass W)
    (X : SmoothOver S) :
    IsIso (W.Q.map ((yonedaSimplicial S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X))) :=
  a1Proj_isIso_of_inverts_denseOpen W.Q (fun _ _ j hj ↦ W.Q_inverts _ (hW.2.2.1 j hj)) X

/-- The class of $\mathbb{A}^1$-weak equivalences generated by simplicial homotopy equivalences,
Nisnevich \v{C}ech augmentations, and $\mathbb{A}^1$-projections `X ⨯ 𝔸¹_S ⟶ X` under 2-out-of-3. -/
def a1WeakEquiv (S : Scheme.{u}) : MorphismProperty (SimplicialPresheaf S) :=
  fun _ _ f ↦ ∀ W : MorphismProperty (SimplicialPresheaf S),
    (∀ ⦃A B⦄ (g : A ⟶ B), IsSimplicialHomotopyEquiv g → W g) →
    W.HasTwoOutOfThreeProperty →
    nisnevichCechAugmentations S ≤ W →
    (∀ X : SmoothOver S, W ((yonedaSimplicial S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X))) →
    W f

/-- Every $\mathbb{A}^1$-weak equivalence over a field `k` is inverted by the localization functor
`W.Q` of any unstable birational weak equivalence class `W`. -/
theorem a1WeakEquiv_isInvertedBy_birationalLocalization {k : Type u} [Field k]
    (W : MorphismProperty (SimplicialPresheaf (Spec (.of k))))
    (hW : IsUnstableBirationalEquivClass W) :
    (a1WeakEquiv (Spec (.of k))).IsInvertedBy W.Q := by
  let Wiso : MorphismProperty (SimplicialPresheaf (Spec (.of k))) :=
    fun _ _ f ↦ IsIso (W.Q.map f)
  have h23 : Wiso.HasTwoOutOfThreeProperty := by
    have : Wiso.IsStableUnderComposition :=
      ⟨fun _ _ hf hg ↦ by dsimp [Wiso] at *; rw [W.Q.map_comp]; infer_instance⟩
    have : Wiso.HasOfPostcompProperty Wiso :=
      ⟨fun f g hf hfg ↦ by
        dsimp [Wiso] at *
        rw [W.Q.map_comp] at hfg
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ (W.Q.map f) (W.Q.map g) hf hfg⟩
    have : Wiso.HasOfPrecompProperty Wiso :=
      ⟨fun f g hg hfg ↦ by
        dsimp [Wiso] at *
        rw [W.Q.map_comp] at hfg
        exact @IsIso.of_isIso_comp_left _ _ _ _ _ (W.Q.map f) (W.Q.map g) hg hfg⟩
    exact ⟨⟩
  intro F G f hf
  exact hf Wiso (fun _ _ g hg ↦ W.Q_inverts _ (hW.1 g hg)) h23
    (fun _ _ g hg ↦ W.Q_inverts _ (nisnevichWeakEquiv_le_birationalWeakEquiv W hW g
      (fun _ _ _ hC ↦ hC g hg)))
    (a1Proj_isIso_in_birationalLocalization W hW)

/-- Every $\mathbb{A}^1$-weak equivalence over `Spec (.of k)` belongs to any saturated unstable
birational weak equivalence class `W`. -/
theorem a1WeakEquiv_le_birationalWeakEquiv {k : Type u} [Field k]
    (W : MorphismProperty (SimplicialPresheaf (Spec (.of k))))
    (hW : IsUnstableBirationalEquivClass W)
    (hsat : ∀ ⦃F G : SimplicialPresheaf (Spec (.of k))⦄ (f : F ⟶ G), IsIso (W.Q.map f) → W f) :
    a1WeakEquiv (Spec (.of k)) ≤ W :=
  fun _ _ f hf ↦ hsat f (a1WeakEquiv_isInvertedBy_birationalLocalization W hW f hf)

/-- The canonical comparison functor from the $\mathbb{A}^1$-localization to the birational
localization. -/
def birationalLocalizationFunctor {k : Type u} [Field k]
    (W : MorphismProperty (SimplicialPresheaf (Spec (.of k))))
    (hW : IsUnstableBirationalEquivClass W) :
    (a1WeakEquiv (Spec (.of k))).Localization ⥤ W.Localization :=
  Localization.lift W.Q (a1WeakEquiv_isInvertedBy_birationalLocalization W hW)
    (a1WeakEquiv (Spec (.of k))).Q

/-- The birational connected-components presheaf $\pi_0^b(\mathcal{F})$ associated to a localization
functor `L : SimplicialPresheaf S ⥤ H` (`U ↦ Hom_H(L(U), L(ℱ))`). -/
def pi0b {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    (ℱ : SimplicialPresheaf S) : (SmoothOver S)ᵒᵖ ⥤ Type v where
  obj U := L.obj ((yonedaSimplicial S).obj U.unop) ⟶ L.obj ℱ
  map f := TypeCat.ofHom (fun φ ↦ L.map ((yonedaSimplicial S).map f.unop) ≫ φ)
  map_id _ := by ext φ; simp
  map_comp _ _ := by ext φ; simp

/-- Definitional evaluation of `SmoothOver.pi0b`. -/
theorem pi0b_obj_def {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    (ℱ : SimplicialPresheaf S) (U : (SmoothOver S)ᵒᵖ) :
    (pi0b L ℱ).obj U = (L.obj ((yonedaSimplicial S).obj U.unop) ⟶ L.obj ℱ) := rfl

@[simp]
theorem pi0b_map {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    (ℱ : SimplicialPresheaf S) {U V : (SmoothOver S)ᵒᵖ} (f : U ⟶ V)
    (φ : (pi0b L ℱ).obj U) :
    (pi0b L ℱ).map f φ = L.map ((yonedaSimplicial S).map f.unop) ≫ φ := rfl

/-- The functorial action of `pi0b L` on morphisms of simplicial presheaves. -/
def pi0bMap {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    {ℱ 𝒢 : SimplicialPresheaf S} (f : ℱ ⟶ 𝒢) : pi0b L ℱ ⟶ pi0b L 𝒢 where
  app _ := TypeCat.ofHom (fun φ ↦ φ ≫ L.map f)
  naturality _ _ _ := by
    ext φ; dsimp only [pi0b] at φ ⊢
    exact Category.assoc _ _ _

@[simp]
theorem pi0bMap_app {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    {ℱ 𝒢 : SimplicialPresheaf S} (f : ℱ ⟶ 𝒢) (U : (SmoothOver S)ᵒᵖ) (φ : (pi0b L ℱ).obj U) :
    (pi0bMap L f).app U φ = φ ≫ L.map f := rfl

@[simp]
theorem pi0bMap_id {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    (ℱ : SimplicialPresheaf S) :
    pi0bMap L (𝟙 ℱ) = 𝟙 (pi0b L ℱ) := by
  ext U φ
  dsimp only [pi0b] at φ
  change φ ≫ L.map (𝟙 ℱ) = φ
  rw [L.map_id, Category.comp_id]

@[simp]
theorem pi0bMap_comp {H : Type*} [Category.{v} H] (L : SimplicialPresheaf S ⥤ H)
    {ℱ 𝒢 ℋ : SimplicialPresheaf S} (f : ℱ ⟶ 𝒢) (g : 𝒢 ⟶ ℋ) :
    pi0bMap L (f ≫ g) = pi0bMap L f ≫ pi0bMap L g := by
  ext U φ
  dsimp only [pi0b] at φ
  change φ ≫ L.map (f ≫ g) = (φ ≫ L.map f) ≫ L.map g
  rw [L.map_comp, Category.assoc]

/-- The canonical natural transformation `F ⟶ pi0b L ((constSimplicial S).obj F)` sending a
section `x ∈ F(U)` to the localized image of the corresponding Yoneda morphism
`yoneda.obj U ⟶ F`. -/
def pi0bUnit {H : Type*} [Category.{u} H] (L : SimplicialPresheaf S ⥤ H)
    (F : (SmoothOver S)ᵒᵖ ⥤ Type u) : F ⟶ pi0b L ((constSimplicial S).obj F) where
  app U := TypeCat.ofHom (fun x ↦ L.map ((constSimplicial S).map (yonedaEquiv.symm x)))
  naturality U V g := by
    ext x
    change L.map ((constSimplicial S).map (yonedaEquiv.symm (F.map g x))) =
      L.map ((constSimplicial S).map (yoneda.map g.unop)) ≫
        L.map ((constSimplicial S).map (yonedaEquiv.symm x))
    rw [← L.map_comp, ← (constSimplicial S).map_comp]
    congr 2
    ext W h
    simp [yonedaEquiv]

@[simp]
theorem pi0bUnit_app {H : Type*} [Category.{u} H] (L : SimplicialPresheaf S ⥤ H)
    (F : (SmoothOver S)ᵒᵖ ⥤ Type u) (U : (SmoothOver S)ᵒᵖ) (x : F.obj U) :
    (pi0bUnit L F).app U x = L.map ((constSimplicial S).map (yonedaEquiv.symm x)) := rfl

/-- Naturality of `pi0bUnit` with respect to morphisms of presheaves `α : F ⟶ G`. -/
theorem pi0bUnit_naturality {H : Type*} [Category.{u} H] (L : SimplicialPresheaf S ⥤ H)
    {F G : (SmoothOver S)ᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    pi0bUnit L F ≫ pi0bMap L ((constSimplicial S).map α) = α ≫ pi0bUnit L G := by
  ext U x
  change L.map ((constSimplicial S).map (yonedaEquiv.symm x)) ≫
      L.map ((constSimplicial S).map α) =
    L.map ((constSimplicial S).map (yonedaEquiv.symm (α.app U x)))
  rw [← L.map_comp, ← (constSimplicial S).map_comp]
  congr 2
  ext W h
  simp [yonedaEquiv]

/-- **Birational Connected Components Comparison Theorem.** Let `L : SimplicialPresheaf S ⥤ H`
invert every dense open immersion in `SmoothOver S`, and let `pi0bA1 : (SmoothOver S)ᵒᵖ ⥤ Type u`
satisfy the Kahn--Sujatha universal property for `X : SmoothOver S` (identifying `pi0bA1` with
`Hom_{S_b⁻¹ Sm_S}(-, X)` along a sectionwise surjective map `α : yoneda.obj X ⟶ pi0bA1`),
birational fibrancy `IsIso (pi0bUnit L pi0bA1)`, and the local uniqueness property of
`π = pi0bUnit L (yoneda.obj X)`. Then `pi0b L ((yonedaSimplicial S).obj X) ≅ pi0bA1`. -/
def birationalConnectedComponentsIso {H : Type*} [Category.{u} H]
    (L : SimplicialPresheaf S ⥤ H)
    (hL : ∀ ⦃U Y : SmoothOver S⦄ (j : U ⟶ Y),
      IsDenseOpenImmersion j → IsIso (L.map ((yonedaSimplicial S).map j)))
    (X : SmoothOver S) (pi0bA1 : (SmoothOver S)ᵒᵖ ⥤ Type u)
    (α : yoneda.obj X ⟶ pi0bA1)
    (hα_surj : ∀ U : SmoothOver S, Function.Surjective (α.app (op U)))
    (hks : ∀ U : SmoothOver S,
      pi0bA1.obj (op U) ≃
        ((denseOpenImmersions S).Q.obj U ⟶ (denseOpenImmersions S).Q.obj X))
    (hks_nat : ∀ ⦃U V : SmoothOver S⦄ (g : V ⟶ U) (a : pi0bA1.obj (op U)),
      hks V (pi0bA1.map g.op a) = (denseOpenImmersions S).Q.map g ≫ hks U a)
    (hks_α : ∀ (U : SmoothOver S) (f : U ⟶ X),
      hks U (α.app (op U) f) = (denseOpenImmersions S).Q.map f)
    [IsIso (pi0bUnit L pi0bA1)]
    (hpi_inj : Function.Injective
      (fun (φ : pi0b L ((constSimplicial S).obj (yoneda.obj X)) ⟶
          pi0b L ((constSimplicial S).obj (yoneda.obj X))) ↦
        pi0bUnit L (yoneda.obj X) ≫ φ)) :
    pi0b L ((yonedaSimplicial S).obj X) ≅ pi0bA1 := by
  have hL' : (denseOpenImmersions S).IsInvertedBy (yonedaSimplicial S ⋙ L) :=
    fun _ _ j hj ↦ hL j (denseOpenImmersions_iff.mp hj)
  let Φ : (denseOpenImmersions S).Localization ⥤ H :=
    Localization.lift (yonedaSimplicial S ⋙ L) hL' (denseOpenImmersions S).Q
  have hΦ : (denseOpenImmersions S).Q ⋙ Φ ≅ yonedaSimplicial S ⋙ L :=
    Localization.fac (yonedaSimplicial S ⋙ L) hL' (denseOpenImmersions S).Q
  let η : pi0bA1 ⟶ pi0b L ((constSimplicial S).obj (yoneda.obj X)) :=
    { app := fun U ↦ TypeCat.ofHom
        (fun a ↦ (hΦ.inv.app U.unop) ≫ Φ.map (hks U.unop a) ≫ (hΦ.hom.app X))
      naturality := fun U V g ↦ by
        ext a
        change (hΦ.inv.app V.unop) ≫ Φ.map (hks V.unop (pi0bA1.map g a)) ≫ (hΦ.hom.app X) =
          L.map ((yonedaSimplicial S).map g.unop) ≫
            (hΦ.inv.app U.unop) ≫ Φ.map (hks U.unop a) ≫ (hΦ.hom.app X)
        rw [← Quiver.Hom.op_unop g, hks_nat g.unop a, Φ.map_comp, Quiver.Hom.unop_op]
        have hnat := hΦ.inv.naturality g.unop
        dsimp [Functor.comp_map] at hnat
        rw [← Category.assoc, ← Category.assoc, ← hnat, Category.assoc, Category.assoc] }
  have hαη : α ≫ η = pi0bUnit L (yoneda.obj X) := by
    ext U f
    change (hΦ.inv.app U.unop) ≫ Φ.map (hks U.unop (α.app U f)) ≫ (hΦ.hom.app X) =
      L.map ((constSimplicial S).map (yonedaEquiv.symm f))
    rw [hks_α U.unop f]
    have hnat := hΦ.hom.naturality f
    dsimp [Functor.comp_map] at hnat
    have hye : yonedaEquiv.symm f = yoneda.map f := by
      ext W h; simp [yonedaEquiv]
    rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp, hye]; rfl
  let θ : pi0b L ((constSimplicial S).obj (yoneda.obj X)) ⟶ pi0bA1 :=
    pi0bMap L ((constSimplicial S).map α) ≫ inv (pi0bUnit L pi0bA1)
  have hπθ : pi0bUnit L (yoneda.obj X) ≫ θ = α := by
    dsimp only [θ]
    rw [← Category.assoc, pi0bUnit_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hθη : θ ≫ η = 𝟙 (pi0b L ((constSimplicial S).obj (yoneda.obj X))) :=
    hpi_inj (by dsimp only; rw [← Category.assoc, hπθ, hαη, Category.comp_id])
  have hθ_app : ∀ U : (SmoothOver S)ᵒᵖ, IsIso (θ.app U) := fun U ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have := congrArg (η.app U) hx
      have h1 : (η.app U) ((θ.app U) x₁) = x₁ := congrArg (fun τ ↦ (τ.app U) x₁) hθη
      have h2 : (η.app U) ((θ.app U) x₂) = x₂ := congrArg (fun τ ↦ (τ.app U) x₂) hθη
      exact h1.symm.trans (this.trans h2)
    · obtain ⟨f, rfl⟩ := hα_surj U.unop y
      exact ⟨(pi0bUnit L (yoneda.obj X)).app U f, congrArg (fun τ ↦ (τ.app U) f) hπθ⟩
  have hθ : IsIso θ := NatIso.isIso_of_isIso_app θ
  exact @asIso _ _ _ _ θ hθ

end BirationalLocalization

end AlgebraicGeometry.SmoothOver
