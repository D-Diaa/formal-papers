module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.Opfibration

/-!
# Arrow Projections, Slice Discrete (Op)fibrations, Pullback Stability, and CoGrothendieck Lifts

This module develops four complementary aspects of 1-categorical Grothendieck fibrations and
opfibrations:

1. **Arrow-category projections (`Arrow.leftFunc` and `Arrow.rightFunc`)**:
   - The domain functor `Arrow.leftFunc : Arrow C ⥤ C` is a split Grothendieck fibration for every
     category `C` via precomposition (`Arrow.leftFuncLiftObj`, `Arrow.leftFuncLiftHom`), whose
     (strongly) cartesian morphisms are precisely the squares with invertible right leg
     (`Arrow.isStronglyCartesian_leftFunc_iff_isIso_right`,
     `Arrow.isCartesian_leftFunc_iff_isIso_right`).
   - Dually, a morphism in `Arrow C` is strongly `Arrow.leftFunc`-cocartesian iff its underlying
     square is a pushout square (`Arrow.isStronglyCocartesian_leftFunc_iff_isPushout`), making
     `Arrow.leftFunc` a Grothendieck opfibration whenever `C` has pushouts
     (`Arrow.instIsOpfiberedLeftFunc`).
   - Complementing the codomain fibration in `CartesianArrow.lean`, the codomain functor
     `Arrow.rightFunc : Arrow C ⥤ C` is a split Grothendieck opfibration for every category `C`
     via postcomposition (`Arrow.rightFuncPushforwardObj`, `Arrow.rightFuncPushforwardMap`),
     whose (strongly) cocartesian morphisms are the squares with invertible left leg
     (`Arrow.isStronglyCocartesian_rightFunc_iff_isIso_left`).
2. **Slice and coslice discrete (op)fibrations**:
   `Over.forget S` is a discrete fibration and `Over.map f` is a cartesian functor; dually,
   `Under.forget S` is a discrete opfibration and `Under.map f` (`Under T ⥤ Under S`) is a
   cocartesian functor.
3. **Pullback stability and strict-lift criteria**:
   General Grothendieck (op)fibrations are stable under strict categorical pullback
   (`Functor.PullbackCat.isFibered_snd`, `Functor.PullbackCat.isOpfibered_snd`), with cartesian
   (resp. cocartesian) first projections, accompanied by strict-lift criteria
   (`Functor.IsCartesianFunctor.of_strict_lift`, `Functor.IsCocartesianFunctor.of_strict_lift`).
4. **CoGrothendieck fiber-lift characterization and nontrivial witnesses**:
   Every morphism in `∫ᶜ F` factors canonically through `cartesianLift` via the fiber inclusion
   (`Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift`), is (strongly)
   `forget F`-cartesian iff its fiber component is an isomorphism
   (`Pseudofunctor.CoGrothendieck.isStronglyCartesian_iff_isIso_fiber`), and nontrivial positive and
   negative witnesses are verified on `Fin 2`, `Type 0`, and `CoGrothendieck`.

## Main declarations

- `CategoryTheory.Arrow.leftFuncLiftObj`, `CategoryTheory.Arrow.leftFuncLiftHom`,
  `CategoryTheory.Arrow.isStronglyCartesian_leftFunc_iff_isIso_right`,
  `CategoryTheory.Arrow.instIsFiberedLeftFunc`,
  `CategoryTheory.Arrow.isCartesian_leftFunc_iff_isIso_right`,
  `CategoryTheory.Arrow.isStronglyCocartesian_leftFunc_iff_isPushout`,
  `CategoryTheory.Arrow.instIsOpfiberedLeftFunc`,
  `CategoryTheory.Arrow.isCocartesian_leftFunc_iff_isPushout`
- `CategoryTheory.Arrow.rightFuncPushforwardObj`, `CategoryTheory.Arrow.rightFuncPushforwardMap`,
  `CategoryTheory.Arrow.isStronglyCocartesian_rightFunc_iff_isIso_left`,
  `CategoryTheory.Arrow.instIsOpfiberedRightFunc`,
  `CategoryTheory.Arrow.isCocartesian_rightFunc_iff_isIso_left`
- `CategoryTheory.Over.isDiscreteFibration_forget`,
  `CategoryTheory.Over.instIsDiscreteFibrationForget`,
  `CategoryTheory.Over.isCartesianFunctor_map`, `CategoryTheory.Under.isDiscreteOpfibration_forget`,
  `CategoryTheory.Under.instIsDiscreteOpfibrationForget`,
  `CategoryTheory.Under.isCocartesianFunctor_map`
- `CategoryTheory.Functor.IsStronglyCartesian.pullback`,
  `CategoryTheory.Functor.PullbackCat.isFibered_snd`,
  `CategoryTheory.Functor.PullbackCat.isCartesianFunctor_fstFunctor`,
  `CategoryTheory.Functor.IsStronglyCocartesian.pullback`,
  `CategoryTheory.Functor.PullbackCat.isOpfibered_snd`,
  `CategoryTheory.Functor.IsCartesianFunctor.of_strict_lift`,
  `CategoryTheory.Functor.IsCocartesianFunctor.of_strict_lift`
- `CategoryTheory.Pseudofunctor.CoGrothendieck.fiber_hom_lift_eq`,
  `CategoryTheory.Pseudofunctor.CoGrothendieck.isStronglyCartesian_iff_isIso_fiber`,
  `CategoryTheory.Pseudofunctor.CoGrothendieck.isCartesian_iff_isIso_fiber`
-/

@[expose] public section

namespace CategoryTheory

section EqToHomTransfer

private lemma isStronglyCartesian_of_eqToHom {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]
    (p : 𝒳 ⥤ 𝒮) {R S R' S' : 𝒮} (f : R ⟶ S) (g : R' ⟶ S') {a b : 𝒳} (φ : a ⟶ b)
    (hR : R = R') (hS : S = S') (hf : f = eqToHom hR ≫ g ≫ eqToHom hS.symm)
    [p.IsStronglyCartesian f φ] : p.IsStronglyCartesian g φ := by
  subst hR hS; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf; subst hf
  infer_instance

private lemma isCartesian_of_eqToHom {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]
    (p : 𝒳 ⥤ 𝒮) {R S R' S' : 𝒮} (f : R ⟶ S) (g : R' ⟶ S') {a b : 𝒳} (φ : a ⟶ b)
    (hR : R = R') (hS : S = S') (hf : f = eqToHom hR ≫ g ≫ eqToHom hS.symm)
    [p.IsCartesian f φ] : p.IsCartesian g φ := by
  subst hR hS; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf; subst hf
  infer_instance

private lemma isStronglyCocartesian_of_eqToHom {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]
    (p : 𝒳 ⥤ 𝒮) {R S R' S' : 𝒮} (f : R ⟶ S) (g : R' ⟶ S') {a b : 𝒳} (φ : a ⟶ b)
    (hR : R = R') (hS : S = S') (hf : f = eqToHom hR ≫ g ≫ eqToHom hS.symm)
    [p.IsStronglyCocartesian f φ] : p.IsStronglyCocartesian g φ := by
  subst hR hS; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf; subst hf
  infer_instance

private lemma isCocartesian_of_eqToHom {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]
    (p : 𝒳 ⥤ 𝒮) {R S R' S' : 𝒮} (f : R ⟶ S) (g : R' ⟶ S') {a b : 𝒳} (φ : a ⟶ b)
    (hR : R = R') (hS : S = S') (hf : f = eqToHom hR ≫ g ≫ eqToHom hS.symm)
    [p.IsCocartesian f φ] : p.IsCocartesian g φ := by
  subst hR hS; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf; subst hf
  infer_instance

end EqToHomTransfer

section ArrowLeftFunc

variable {C : Type*} [Category* C]

namespace Arrow

/-- Canonical split cartesian lift object in `Arrow C` of `g : Arrow C` along `u : R ⟶ g.left`,
given by precomposition `u ≫ g.hom`. -/
def leftFuncLiftObj (g : Arrow C) {R : C} (u : R ⟶ g.left) : Arrow C :=
  Arrow.mk (u ≫ g.hom)

/-- Definitional expansion of `Arrow.leftFuncLiftObj`. -/
lemma leftFuncLiftObj_def (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    leftFuncLiftObj g u = Arrow.mk (u ≫ g.hom) := rfl

/-- Left endpoint of `Arrow.leftFuncLiftObj g u`. -/
@[simp, grind =]
lemma leftFuncLiftObj_left (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    (leftFuncLiftObj g u).left = R := rfl

/-- Right endpoint of `Arrow.leftFuncLiftObj g u`. -/
@[simp, grind =]
lemma leftFuncLiftObj_right (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    (leftFuncLiftObj g u).right = g.right := rfl

/-- Underlying morphism of `Arrow.leftFuncLiftObj g u`. -/
@[simp, grind =]
lemma leftFuncLiftObj_hom (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    (leftFuncLiftObj g u).hom = u ≫ g.hom := rfl

/-- Canonical split cartesian lift morphism `leftFuncLiftObj g u ⟶ g` over `u` with identity
right leg. -/
def leftFuncLiftHom (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    leftFuncLiftObj g u ⟶ g :=
  Arrow.homMk u (𝟙 g.right) (by simp)

/-- Definitional expansion of `Arrow.leftFuncLiftHom`. -/
lemma leftFuncLiftHom_def (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    leftFuncLiftHom g u =
      (Arrow.homMk u (𝟙 g.right) (by simp) : leftFuncLiftObj g u ⟶ g) := rfl

/-- Left leg of `Arrow.leftFuncLiftHom g u`. -/
@[simp, grind =]
lemma leftFuncLiftHom_left (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    (leftFuncLiftHom g u).left = u := rfl

/-- Right leg of `Arrow.leftFuncLiftHom g u`. -/
@[simp, grind =]
lemma leftFuncLiftHom_right (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    (leftFuncLiftHom g u).right = 𝟙 g.right := rfl

/-- Split identity law for `Arrow.leftFuncLiftObj`: lifting `𝟙 g.left` yields `g`. -/
@[simp, grind =]
lemma leftFuncLiftObj_id (g : Arrow C) : leftFuncLiftObj g (𝟙 g.left) = g := by
  simp [leftFuncLiftObj]

/-- Split identity law for `Arrow.leftFuncLiftHom`: lifting `𝟙 g.left` yields `eqToHom`. -/
lemma leftFuncLiftHom_id (g : Arrow C) :
    leftFuncLiftHom g (𝟙 g.left) = eqToHom (leftFuncLiftObj_id g) := by
  ext
  · rw [Arrow.eqToHom_left]; change 𝟙 g.left = eqToHom (rfl : _ = _); simp
  · rw [Arrow.eqToHom_right]; change 𝟙 g.right = eqToHom (rfl : _ = _); simp

/-- Split composition law for `Arrow.leftFuncLiftObj`: lifting `v ≫ u` equals iterated lifting. -/
lemma leftFuncLiftObj_comp (g : Arrow C) {Q R : C} (v : Q ⟶ R) (u : R ⟶ g.left) :
    leftFuncLiftObj g (v ≫ u) = leftFuncLiftObj (leftFuncLiftObj g u) v := by
  simp [leftFuncLiftObj, Category.assoc]

/-- Split composition law for `Arrow.leftFuncLiftHom` up to the strict object equality
`leftFuncLiftObj_comp`. -/
lemma leftFuncLiftHom_comp (g : Arrow C) {Q R : C} (v : Q ⟶ R) (u : R ⟶ g.left) :
    leftFuncLiftHom g (v ≫ u) =
      eqToHom (leftFuncLiftObj_comp g v u) ≫
        leftFuncLiftHom (leftFuncLiftObj g u) v ≫ leftFuncLiftHom g u := by
  ext
  · simp only [Arrow.comp_left, Arrow.eqToHom_left]
    change v ≫ u = eqToHom (rfl : _ = _) ≫ v ≫ u; simp
  · simp only [Arrow.comp_right, Arrow.eqToHom_right]
    change 𝟙 g.right = eqToHom (rfl : _ = _) ≫ 𝟙 g.right ≫ 𝟙 g.right; simp

/-- Any morphism `φ : f ⟶ g` in `Arrow C` whose right component `φ.right` is an isomorphism is
strongly `(Arrow.leftFunc : Arrow C ⥤ C)`-cartesian over `φ.left`. -/
theorem isStronglyCartesian_leftFunc_of_isIso_right {f g : Arrow C} (φ : f ⟶ g)
    [IsIso φ.right] :
    (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCartesian φ.left φ where
  toIsHomLift := Functor.IsHomLift.map (p := (Arrow.leftFunc : Arrow C ⥤ C)) φ
  universal_property' {a'} u τ hτ := by
    have hτ_left : τ.left = u ≫ φ.left := by
      have h := IsHomLift.fac' (Arrow.leftFunc : Arrow C ⥤ C) (u ≫ φ.left) τ
      change τ.left = eqToHom (rfl : _ = _) ≫ (u ≫ φ.left) ≫ eqToHom (rfl : _ = _) at h
      simpa using h
    have hw : u ≫ f.hom = a'.hom ≫ (τ.right ≫ inv φ.right) := by
      rw [← Category.assoc, IsIso.eq_comp_inv, Category.assoc, ← Arrow.w φ,
        ← Category.assoc, ← hτ_left, Arrow.w τ]
    let χ : a' ⟶ f := Arrow.homMk u (τ.right ≫ inv φ.right) hw
    refine ⟨χ, ⟨Functor.IsHomLift.map (p := (Arrow.leftFunc : Arrow C ⥤ C)) χ, ?_⟩, ?_⟩
    · ext
      · simpa [χ] using hτ_left.symm
      · simp [χ]
    · rintro χ' ⟨hχ'_lift, hχ'_fac⟩
      have hχ'_left : χ'.left = u := by
        have h := IsHomLift.fac' (Arrow.leftFunc : Arrow C ⥤ C) u χ'
        change χ'.left = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h; simpa using h
      have hχ'_right : χ'.right = τ.right ≫ inv φ.right := by
        rw [IsIso.eq_comp_inv]; exact congrArg (fun k : a' ⟶ g ↦ k.right) hχ'_fac
      ext
      · simpa [χ] using hχ'_left
      · simpa [χ] using hχ'_right

/-- Every canonical precomposition lift `Arrow.leftFuncLiftHom g u` is strongly
`Arrow.leftFunc`-cartesian over `u`. -/
instance isStronglyCartesian_leftFuncLiftHom (g : Arrow C) {R : C} (u : R ⟶ g.left) :
    (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCartesian u (leftFuncLiftHom g u) :=
  have : IsIso (leftFuncLiftHom g u).right := inferInstanceAs (IsIso (𝟙 g.right))
  isStronglyCartesian_leftFunc_of_isIso_right (leftFuncLiftHom g u)

private lemma isIso_right_of_isCartesian_leftFunc {f g : Arrow C} (φ : f ⟶ g)
    (hφ : (Arrow.leftFunc : Arrow C ⥤ C).IsCartesian φ.left φ) : IsIso φ.right := by
  let ψ : leftFuncLiftObj g φ.left ⟶ g := leftFuncLiftHom g φ.left
  let e : f ≅ leftFuncLiftObj g φ.left :=
    Functor.IsCartesian.domainUniqueUpToIso (Arrow.leftFunc : Arrow C ⥤ C) φ.left ψ φ
  have he_fac : e.hom ≫ ψ = φ :=
    Functor.IsCartesian.fac (Arrow.leftFunc : Arrow C ⥤ C) φ.left ψ φ
  have hright : φ.right = e.hom.right ≫ (leftFuncLiftHom g φ.left).right :=
    congrArg (fun k : f ⟶ g ↦ k.right) he_fac.symm
  have : IsIso e.hom.right := Arrow.isIso_right e.hom
  have : IsIso (leftFuncLiftHom g φ.left).right := inferInstanceAs (IsIso (𝟙 g.right))
  rw [hright]; exact IsIso.comp_isIso

/-- Along the domain projection `Arrow.leftFunc : Arrow C ⥤ C`, a morphism `φ : f ⟶ g` in
`Arrow C` is strongly `Arrow.leftFunc`-cartesian if and only if its right component `φ.right` is
an isomorphism. -/
theorem isStronglyCartesian_leftFunc_iff_isIso_right {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCartesian φ.left φ ↔ IsIso φ.right where
  mp _ := isIso_right_of_isCartesian_leftFunc φ inferInstance
  mpr _ := isStronglyCartesian_leftFunc_of_isIso_right φ

/-- For any category `C`, the domain functor `Arrow.leftFunc : Arrow C ⥤ C` is a Grothendieck
fibration (`Functor.IsFibered`) via precomposition. -/
instance instIsFiberedLeftFunc : (Arrow.leftFunc : Arrow C ⥤ C).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun g _ u ↦
    ⟨leftFuncLiftObj g u, leftFuncLiftHom g u, inferInstance⟩

/-- A morphism `φ : f ⟶ g` in `Arrow C` is `Arrow.leftFunc`-cartesian if and only if its right
component `φ.right` is an isomorphism. -/
theorem isCartesian_leftFunc_iff_isIso_right {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.leftFunc : Arrow C ⥤ C).IsCartesian φ.left φ ↔ IsIso φ.right where
  mp hφ := isIso_right_of_isCartesian_leftFunc φ hφ
  mpr _ :=
    have : (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCartesian φ.left φ :=
      isStronglyCartesian_leftFunc_of_isIso_right φ
    inferInstance

/-- Along the domain projection `Arrow.leftFunc : Arrow C ⥤ C`, a morphism `φ : f ⟶ g` in
`Arrow C` is strongly `Arrow.leftFunc`-cocartesian if and only if its underlying square in `C` is a
pushout square (`IsPushout f.hom φ.left φ.right g.hom`). -/
theorem isStronglyCocartesian_leftFunc_iff_isPushout {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCocartesian φ.left φ ↔
      IsPushout f.hom φ.left φ.right g.hom where
  mp hφ := by
    let coconeTau (s : Limits.PushoutCocone f.hom φ.left) : f ⟶ Arrow.mk (𝟙 s.pt) :=
      Arrow.homMk (φ.left ≫ s.inr) s.inl (by simp [s.condition])
    have htau (s : Limits.PushoutCocone f.hom φ.left) :
        (Arrow.leftFunc : Arrow C ⥤ C).IsHomLift (φ.left ≫ s.inr) (coconeTau s) :=
      Functor.IsHomLift.map (p := (Arrow.leftFunc : Arrow C ⥤ C)) (coconeTau s)
    let coconeLift (s : Limits.PushoutCocone f.hom φ.left) : g ⟶ Arrow.mk (𝟙 s.pt) :=
      have := htau s
      Functor.IsStronglyCocartesian.map (Arrow.leftFunc : Arrow C ⥤ C) φ.left φ
        (g := s.inr) (f' := φ.left ≫ s.inr) rfl (coconeTau s)
    refine IsPushout.of_isColimit (Limits.PushoutCocone.IsColimit.mk (Arrow.w φ).symm
      (fun s ↦ (coconeLift s).right) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
    · have := htau s
      exact congrArg (fun k : f ⟶ Arrow.mk (𝟙 s.pt) ↦ k.right)
        (Functor.IsStronglyCocartesian.fac (Arrow.leftFunc : Arrow C ⥤ C) φ.left φ
          (g := s.inr) (f' := φ.left ≫ s.inr) rfl (coconeTau s))
    · have := htau s
      have hlift : (Arrow.leftFunc : Arrow C ⥤ C).IsHomLift s.inr (coconeLift s) :=
        Functor.IsStronglyCocartesian.map_isHomLift (Arrow.leftFunc : Arrow C ⥤ C) φ.left φ
          (g := s.inr) (f' := φ.left ≫ s.inr) rfl (coconeTau s)
      have h_left : (coconeLift s).left = s.inr := by
        have h := IsHomLift.fac' (Arrow.leftFunc : Arrow C ⥤ C) s.inr (coconeLift s)
        change (coconeLift s).left = eqToHom (rfl : _ = _) ≫ s.inr ≫ eqToHom (rfl : _ = _) at h
        simpa using h
      simpa [h_left] using (Arrow.w (coconeLift s)).symm
    · have := htau s
      let χ' : g ⟶ Arrow.mk (𝟙 s.pt) := Arrow.homMk s.inr m (by simp [h₂])
      have : (Arrow.leftFunc : Arrow C ⥤ C).IsHomLift s.inr χ' :=
        Functor.IsHomLift.map (p := (Arrow.leftFunc : Arrow C ⥤ C)) χ'
      have hχ'_comp : φ ≫ χ' = coconeTau s := by
        ext
        · rfl
        · simpa [χ', coconeTau] using h₁
      exact congrArg (fun k : g ⟶ Arrow.mk (𝟙 s.pt) ↦ k.right)
        (Functor.IsStronglyCocartesian.map_uniq (Arrow.leftFunc : Arrow C ⥤ C)
          φ.left φ (g := s.inr) (f' := φ.left ≫ s.inr) rfl (coconeTau s) χ' hχ'_comp)
  mpr hpo :=
    { toIsHomLift := Functor.IsHomLift.map (p := (Arrow.leftFunc : Arrow C ⥤ C)) φ
      universal_property' := fun {b'} u τ hτ ↦ by
        have hτ_left : τ.left = φ.left ≫ u := by
          have h := IsHomLift.fac' (Arrow.leftFunc : Arrow C ⥤ C) (φ.left ≫ u) τ
          change τ.left = eqToHom (rfl : _ = _) ≫ (φ.left ≫ u) ≫ eqToHom (rfl : _ = _) at h
          simpa using h
        have hsq : f.hom ≫ τ.right = φ.left ≫ (u ≫ b'.hom) := by
          rw [← Arrow.w τ, hτ_left, Category.assoc]
        let d : g.right ⟶ b'.right := hpo.desc τ.right (u ≫ b'.hom) hsq
        let χ : g ⟶ b' := Arrow.homMk u d (hpo.inr_desc τ.right (u ≫ b'.hom) hsq).symm
        have hχ_lift : (Arrow.leftFunc : Arrow C ⥤ C).IsHomLift u χ :=
          Functor.IsHomLift.map (p := (Arrow.leftFunc : Arrow C ⥤ C)) χ
        refine ⟨χ, ⟨hχ_lift, ?_⟩, ?_⟩
        · ext
          · simpa [χ] using hτ_left.symm
          · exact hpo.inl_desc τ.right (u ≫ b'.hom) hsq
        · rintro χ' ⟨hχ'_lift, hχ'_comp⟩
          have hχ'_left : χ'.left = u := by
            have h := IsHomLift.fac' (Arrow.leftFunc : Arrow C ⥤ C) u χ'
            change χ'.left = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h
            simpa using h
          ext
          · exact hχ'_left
          · refine hpo.hom_ext ?_ ?_
            · change φ.right ≫ χ'.right = φ.right ≫ d; rw [hpo.inl_desc]
              exact congrArg (fun k : f ⟶ b' ↦ k.right) hχ'_comp
            · change g.hom ≫ χ'.right = g.hom ≫ d; rw [hpo.inr_desc, ← Arrow.w χ', hχ'_left] }

/-- When `C` has pushouts, the domain functor `Arrow.leftFunc : Arrow C ⥤ C` is a Grothendieck
opfibration (`Functor.IsOpfibered`). -/
instance instIsOpfiberedLeftFunc [Limits.HasPushouts C] :
    (Arrow.leftFunc : Arrow C ⥤ C).IsOpfibered :=
  Functor.IsOpfibered.of_exists_isStronglyCocartesian fun f _ u ↦ by
    let b : Arrow C := Arrow.mk (Limits.pushout.inr f.hom u)
    let φ : f ⟶ b := Arrow.homMk u (Limits.pushout.inl f.hom u) Limits.pushout.condition.symm
    exact ⟨b, φ, (Arrow.isStronglyCocartesian_leftFunc_iff_isPushout φ).mpr
      (IsPushout.of_hasPushout f.hom u)⟩

/-- When `C` has pushouts, a morphism in `Arrow C` is `Arrow.leftFunc`-cocartesian if and only if
its underlying square in `C` is a pushout square. -/
theorem isCocartesian_leftFunc_iff_isPushout [Limits.HasPushouts C]
    {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.leftFunc : Arrow C ⥤ C).IsCocartesian φ.left φ ↔
      IsPushout f.hom φ.left φ.right g.hom := by
  rw [← Arrow.isStronglyCocartesian_leftFunc_iff_isPushout]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end Arrow

end ArrowLeftFunc

section ArrowRightFunc

variable {C : Type*} [Category* C]

namespace Arrow

/-- Canonical split cocartesian pushforward object in `Arrow C` of `f : Arrow C` along
`u : f.right ⟶ S`, given by postcomposition `f.hom ≫ u`. -/
def rightFuncPushforwardObj (f : Arrow C) {S : C} (u : f.right ⟶ S) : Arrow C :=
  Arrow.mk (f.hom ≫ u)

/-- Definitional expansion of `Arrow.rightFuncPushforwardObj`. -/
lemma rightFuncPushforwardObj_def (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    rightFuncPushforwardObj f u = Arrow.mk (f.hom ≫ u) := rfl

/-- Left endpoint of `Arrow.rightFuncPushforwardObj f u`. -/
@[simp, grind =]
lemma rightFuncPushforwardObj_left (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    (rightFuncPushforwardObj f u).left = f.left := rfl

/-- Right endpoint of `Arrow.rightFuncPushforwardObj f u`. -/
@[simp, grind =]
lemma rightFuncPushforwardObj_right (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    (rightFuncPushforwardObj f u).right = S := rfl

/-- Underlying morphism of `Arrow.rightFuncPushforwardObj f u`. -/
@[simp, grind =]
lemma rightFuncPushforwardObj_hom (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    (rightFuncPushforwardObj f u).hom = f.hom ≫ u := rfl

/-- Canonical split cocartesian pushforward morphism `f ⟶ rightFuncPushforwardObj f u` over `u`
with identity left leg. -/
def rightFuncPushforwardMap (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    f ⟶ rightFuncPushforwardObj f u :=
  Arrow.homMk (𝟙 f.left) u (by simp)

/-- Definitional expansion of `Arrow.rightFuncPushforwardMap`. -/
lemma rightFuncPushforwardMap_def (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    rightFuncPushforwardMap f u =
      (Arrow.homMk (𝟙 f.left) u (by simp) : f ⟶ rightFuncPushforwardObj f u) := rfl

/-- Left leg of `Arrow.rightFuncPushforwardMap f u`. -/
@[simp, grind =]
lemma rightFuncPushforwardMap_left (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    (rightFuncPushforwardMap f u).left = 𝟙 f.left := rfl

/-- Right leg of `Arrow.rightFuncPushforwardMap f u`. -/
@[simp, grind =]
lemma rightFuncPushforwardMap_right (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    (rightFuncPushforwardMap f u).right = u := rfl

/-- Split identity law for `Arrow.rightFuncPushforwardObj`. -/
@[simp, grind =]
lemma rightFuncPushforwardObj_id (f : Arrow C) :
    rightFuncPushforwardObj f (𝟙 f.right) = f := by
  simp [rightFuncPushforwardObj]

/-- Split identity law for `Arrow.rightFuncPushforwardMap`. -/
lemma rightFuncPushforwardMap_id (f : Arrow C) :
    rightFuncPushforwardMap f (𝟙 f.right) = eqToHom (rightFuncPushforwardObj_id f).symm := by
  ext
  · rw [Arrow.eqToHom_left]; change 𝟙 f.left = eqToHom (rfl : _ = _); simp
  · rw [Arrow.eqToHom_right]; change 𝟙 f.right = eqToHom (rfl : _ = _); simp

/-- Split composition law for `Arrow.rightFuncPushforwardObj`. -/
lemma rightFuncPushforwardObj_comp (f : Arrow C) {S T : C} (u : f.right ⟶ S) (v : S ⟶ T) :
    rightFuncPushforwardObj f (u ≫ v) =
      rightFuncPushforwardObj (rightFuncPushforwardObj f u) v := by
  simp [rightFuncPushforwardObj, Category.assoc]

/-- Split composition law for `Arrow.rightFuncPushforwardMap` up to the strict object equality
`rightFuncPushforwardObj_comp`. -/
lemma rightFuncPushforwardMap_comp (f : Arrow C) {S T : C} (u : f.right ⟶ S) (v : S ⟶ T) :
    rightFuncPushforwardMap f (u ≫ v) =
      rightFuncPushforwardMap f u ≫
        rightFuncPushforwardMap (rightFuncPushforwardObj f u) v ≫
        eqToHom (rightFuncPushforwardObj_comp f u v).symm := by
  ext
  · simp only [Arrow.comp_left, Arrow.eqToHom_left]
    change 𝟙 f.left = 𝟙 f.left ≫ 𝟙 f.left ≫ eqToHom (rfl : _ = _); simp
  · simp only [Arrow.comp_right, Arrow.eqToHom_right]
    change u ≫ v = u ≫ v ≫ eqToHom (rfl : _ = _); simp

/-- Any morphism `φ : f ⟶ g` in `Arrow C` whose left component `φ.left` is an isomorphism is
strongly `(Arrow.rightFunc : Arrow C ⥤ C)`-cocartesian over `φ.right`. -/
theorem isStronglyCocartesian_rightFunc_of_isIso_left {f g : Arrow C} (φ : f ⟶ g)
    [IsIso φ.left] :
    (Arrow.rightFunc : Arrow C ⥤ C).IsStronglyCocartesian φ.right φ where
  toIsHomLift := Functor.IsHomLift.map (p := (Arrow.rightFunc : Arrow C ⥤ C)) φ
  universal_property' {b'} u τ hτ := by
    have hτ_right : τ.right = φ.right ≫ u := by
      have h := IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) (φ.right ≫ u) τ
      change τ.right = eqToHom (rfl : _ = _) ≫ (φ.right ≫ u) ≫ eqToHom (rfl : _ = _) at h
      simpa using h
    have hw : (inv φ.left ≫ τ.left) ≫ b'.hom = g.hom ≫ u := by
      rw [Category.assoc, Arrow.w τ, hτ_right, IsIso.inv_comp_eq, ← Category.assoc,
        ← Arrow.w φ, Category.assoc]
    let χ : g ⟶ b' := Arrow.homMk (inv φ.left ≫ τ.left) u hw
    refine ⟨χ, ⟨Functor.IsHomLift.map (p := (Arrow.rightFunc : Arrow C ⥤ C)) χ, ?_⟩, ?_⟩
    · ext
      · simp [χ]
      · simpa [χ] using hτ_right.symm
    · rintro χ' ⟨hχ'_lift, hχ'_fac⟩
      have hχ'_right : χ'.right = u := by
        have h := IsHomLift.fac' (Arrow.rightFunc : Arrow C ⥤ C) u χ'
        change χ'.right = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h; simpa using h
      have hχ'_left : χ'.left = inv φ.left ≫ τ.left := by
        rw [IsIso.eq_inv_comp]; exact congrArg (fun k : f ⟶ b' ↦ k.left) hχ'_fac
      ext
      · simpa [χ] using hχ'_left
      · simpa [χ] using hχ'_right

/-- Every canonical postcomposition pushforward `Arrow.rightFuncPushforwardMap f u` is strongly
`Arrow.rightFunc`-cocartesian over `u`. -/
instance isStronglyCocartesian_rightFuncPushforwardMap (f : Arrow C) {S : C} (u : f.right ⟶ S) :
    (Arrow.rightFunc : Arrow C ⥤ C).IsStronglyCocartesian u (rightFuncPushforwardMap f u) :=
  have : IsIso (rightFuncPushforwardMap f u).left := inferInstanceAs (IsIso (𝟙 f.left))
  isStronglyCocartesian_rightFunc_of_isIso_left (rightFuncPushforwardMap f u)

private lemma isIso_left_of_isCocartesian_rightFunc {f g : Arrow C} (φ : f ⟶ g)
    (hφ : (Arrow.rightFunc : Arrow C ⥤ C).IsCocartesian φ.right φ) : IsIso φ.left := by
  let ψ : f ⟶ rightFuncPushforwardObj f φ.right := rightFuncPushforwardMap f φ.right
  let e : g ≅ rightFuncPushforwardObj f φ.right :=
    Functor.IsCocartesian.codomainUniqueUpToIso (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ ψ
  have he_fac : φ ≫ e.hom = ψ :=
    Functor.IsCocartesian.fac (Arrow.rightFunc : Arrow C ⥤ C) φ.right φ ψ
  have hleft : φ.left ≫ e.hom.left = 𝟙 f.left := by
    have h := congrArg (fun k : f ⟶ rightFuncPushforwardObj f φ.right ↦ k.left) he_fac
    simpa [ψ] using h
  have : IsIso e.hom.left := Arrow.isIso_left e.hom
  have hφ_eq : φ.left = inv e.hom.left := by
    simpa using (IsIso.eq_comp_inv e.hom.left).mpr hleft
  exact hφ_eq ▸ (inferInstance : IsIso (inv e.hom.left))

/-- Along the codomain projection `Arrow.rightFunc : Arrow C ⥤ C`, a morphism `φ : f ⟶ g` in
`Arrow C` is strongly `Arrow.rightFunc`-cocartesian if and only if its left component `φ.left` is
an isomorphism. -/
theorem isStronglyCocartesian_rightFunc_iff_isIso_left {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.rightFunc : Arrow C ⥤ C).IsStronglyCocartesian φ.right φ ↔ IsIso φ.left where
  mp _ := isIso_left_of_isCocartesian_rightFunc φ inferInstance
  mpr _ := isStronglyCocartesian_rightFunc_of_isIso_left φ

/-- For any category `C`, the codomain functor `Arrow.rightFunc : Arrow C ⥤ C` is a Grothendieck
opfibration (`Functor.IsOpfibered`) via postcomposition. -/
instance instIsOpfiberedRightFunc : (Arrow.rightFunc : Arrow C ⥤ C).IsOpfibered :=
  Functor.IsOpfibered.of_exists_isStronglyCocartesian fun f _ u ↦
    ⟨rightFuncPushforwardObj f u, rightFuncPushforwardMap f u, inferInstance⟩

/-- A morphism `φ : f ⟶ g` in `Arrow C` is `Arrow.rightFunc`-cocartesian if and only if its left
component `φ.left` is an isomorphism. -/
theorem isCocartesian_rightFunc_iff_isIso_left {f g : Arrow C} (φ : f ⟶ g) :
    (Arrow.rightFunc : Arrow C ⥤ C).IsCocartesian φ.right φ ↔ IsIso φ.left where
  mp hφ := isIso_left_of_isCocartesian_rightFunc φ hφ
  mpr _ :=
    have : (Arrow.rightFunc : Arrow C ⥤ C).IsStronglyCocartesian φ.right φ :=
      isStronglyCocartesian_rightFunc_of_isIso_left φ
    inferInstance

end Arrow

end ArrowRightFunc

section SliceCoslice

variable {C : Type*} [Category* C]

namespace Over

/-- For every object `S : C`, the slice forgetful functor `Over.forget S : Over S ⥤ C` is a
contravariant discrete fibration. -/
theorem isDiscreteFibration_forget {S : C} :
    (Over.forget S).IsDiscreteFibration := by
  refine Functor.IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro x R u
    let φ : Over.mk (u ≫ x.hom) ⟶ x := Over.homMk u rfl
    exact ⟨Over.mk (u ≫ x.hom), φ, IsHomLift.of_fac' (Over.forget S) u φ rfl rfl (by simp [φ])⟩
  · intro x y₁ y₂ R u φ₁ φ₂ h₁ h₂
    rcases y₁ with ⟨l₁, ⟨⟨⟩⟩, hy₁⟩; rcases y₂ with ⟨l₂, ⟨⟨⟩⟩, hy₂⟩
    have hl₁ : l₁ = R := IsHomLift.domain_eq (Over.forget S) u φ₁
    have hl₂ : l₂ = R := IsHomLift.domain_eq (Over.forget S) u φ₂
    have h1 := IsHomLift.fac' (Over.forget S) u φ₁
    have h2 := IsHomLift.fac' (Over.forget S) u φ₂
    subst hl₁ hl₂
    have hφ₁ : φ₁.left = u := by
      change φ₁.left = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h1; simpa using h1
    have hφ₂ : φ₂.left = u := by
      change φ₂.left = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h2; simpa using h2
    have heq₁ : hy₁ = u ≫ x.hom := by simpa [hφ₁] using (Over.w φ₁).symm
    have heq₂ : hy₂ = u ≫ x.hom := by simpa [hφ₂] using (Over.w φ₂).symm
    subst heq₁ heq₂
    refine ⟨rfl, ?_⟩; ext; simpa using hφ₁.trans hφ₂.symm

/-- Discrete fibration instance for `Over.forget S : Over S ⥤ C`. -/
instance instIsDiscreteFibrationForget {S : C} :
    (Over.forget S).IsDiscreteFibration :=
  isDiscreteFibration_forget

/-- For any morphism `f : S ⟶ T` in `C`, the base-change functor `Over.map f : Over S ⥤ Over T`
is a cartesian functor from `Over.forget S` to `Over.forget T`. -/
theorem isCartesianFunctor_map {S T : C} (f : S ⟶ T) :
    Functor.IsCartesianFunctor (Over.forget S) (Over.forget T) (Over.map f) :=
  Functor.IsCartesianFunctor.of_isDiscreteFibration (Over.forget S) (Over.forget T) (Over.map f)

end Over

namespace Under

/-- For every object `S : C`, the coslice forgetful functor `Under.forget S : Under S ⥤ C` is a
covariant discrete opfibration. -/
theorem isDiscreteOpfibration_forget {S : C} :
    (Under.forget S).IsDiscreteOpfibration := by
  refine Functor.IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro x T u
    let φ : x ⟶ Under.mk (x.hom ≫ u) := Under.homMk u rfl
    exact ⟨Under.mk (x.hom ≫ u), φ, IsHomLift.of_fac' (Under.forget S) u φ rfl rfl (by simp [φ])⟩
  · intro x y₁ y₂ T u φ₁ φ₂ h₁ h₂
    rcases y₁ with ⟨⟨⟨⟩⟩, r₁, hy₁⟩; rcases y₂ with ⟨⟨⟨⟩⟩, r₂, hy₂⟩
    have hr₁ : r₁ = T := IsHomLift.codomain_eq (Under.forget S) u φ₁
    have hr₂ : r₂ = T := IsHomLift.codomain_eq (Under.forget S) u φ₂
    have h1 := IsHomLift.fac' (Under.forget S) u φ₁
    have h2 := IsHomLift.fac' (Under.forget S) u φ₂
    subst hr₁ hr₂
    have hφ₁ : φ₁.right = u := by
      change φ₁.right = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h1; simpa using h1
    have hφ₂ : φ₂.right = u := by
      change φ₂.right = eqToHom (rfl : _ = _) ≫ u ≫ eqToHom (rfl : _ = _) at h2; simpa using h2
    have heq₁ : hy₁ = x.hom ≫ u := by simpa [hφ₁] using (Under.w φ₁).symm
    have heq₂ : hy₂ = x.hom ≫ u := by simpa [hφ₂] using (Under.w φ₂).symm
    subst heq₁ heq₂
    refine ⟨rfl, ?_⟩; ext; simpa using hφ₁.trans hφ₂.symm

/-- Discrete opfibration instance for `Under.forget S : Under S ⥤ C`. -/
instance instIsDiscreteOpfibrationForget {S : C} :
    (Under.forget S).IsDiscreteOpfibration :=
  isDiscreteOpfibration_forget

/-- For any morphism `f : S ⟶ T` in `C`, the contravariant base-change functor
`Under.map f : Under T ⥤ Under S` is a cocartesian functor from `Under.forget T` to
`Under.forget S`. -/
theorem isCocartesianFunctor_map {S T : C} (f : S ⟶ T) :
    Functor.IsCocartesianFunctor (Under.forget T) (Under.forget S) (Under.map f) :=
  Functor.IsCocartesianFunctor.of_isDiscreteOpfibration
    (Under.forget T) (Under.forget S) (Under.map f)

end Under

end SliceCoslice

section PullbackAndCartesianCriteria

namespace Functor

variable {𝒮 𝒳 𝒴 𝒯 : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒴] [Category* 𝒯]

private lemma pullbackCat_snd_eq {𝒮 𝒳 𝒯 : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒯]
    {p : 𝒳 ⥤ 𝒮} {F : 𝒯 ⥤ 𝒮} {a b : PullbackCat p F} {f : a.snd ⟶ b.snd} {φ : a ⟶ b}
    (h : (PullbackCat.sndFunctor p F).IsHomLift f φ) : φ.snd = f := by
  have hfac := @IsHomLift.fac' _ _ _ _ (PullbackCat.sndFunctor p F) _ _ _ _ f φ h
  change φ.snd = eqToHom (rfl : a.snd = a.snd) ≫ f ≫ eqToHom (rfl : b.snd = b.snd) at hfac
  simpa using hfac

/-- If `φ : a ⟶ b` in `PullbackCat p F` has strongly `p`-cartesian first component over
`F.map φ.snd`, then `φ` is strongly `(PullbackCat.sndFunctor p F)`-cartesian over `φ.snd`. -/
theorem IsStronglyCartesian.pullback (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b)
    [p.IsStronglyCartesian (F.map φ.snd) φ.fst] :
    (PullbackCat.sndFunctor p F).IsStronglyCartesian φ.snd φ where
  toIsHomLift := IsHomLift.map (p := PullbackCat.sndFunctor p F) φ
  universal_property' {a'} g τ hτ := by
    let g' : a'.snd ⟶ a.snd := g
    have hτ_snd : τ.snd = g' ≫ φ.snd := pullbackCat_snd_eq hτ
    have hτ_fst : p.IsHomLift (eqToHom a'.eq ≫ F.map τ.snd) τ.fst :=
      @IsHomLift.lift_eqToHom_comp _ _ _ _ p _ _ _ _ (F.map τ.snd) τ.fst τ.lift _ a'.eq
    have hfac : eqToHom a'.eq ≫ F.map τ.snd = (eqToHom a'.eq ≫ F.map g') ≫ F.map φ.snd := by
      rw [hτ_snd, F.map_comp, Category.assoc]
    let χ_fst : a'.fst ⟶ a.fst :=
      IsStronglyCartesian.map p (F.map φ.snd) φ.fst (g := eqToHom a'.eq ≫ F.map g') hfac τ.fst
    have hχ_fst_lift' : p.IsHomLift (eqToHom a'.eq ≫ F.map g') χ_fst :=
      IsStronglyCartesian.map_isHomLift p (F.map φ.snd) φ.fst hfac τ.fst
    have hχ_fst_lift : p.IsHomLift (F.map g') χ_fst :=
      (IsHomLift.lift_eqToHom_comp_iff p (F.map g') χ_fst a'.eq).mp hχ_fst_lift'
    let χ : a' ⟶ a := ⟨χ_fst, g', hχ_fst_lift⟩
    refine ⟨χ, ⟨IsHomLift.map (p := PullbackCat.sndFunctor p F) χ, ?_⟩, ?_⟩
    · refine PullbackCat.hom_ext ?_ hτ_snd.symm
      exact IsStronglyCartesian.fac p (F.map φ.snd) φ.fst hfac τ.fst
    · rintro χ' ⟨hχ'_lift, hχ'_fac⟩
      have hχ'_snd : χ'.snd = g' := pullbackCat_snd_eq hχ'_lift
      have hχ'_fst_lift : p.IsHomLift (eqToHom a'.eq ≫ F.map g') χ'.fst := by
        have h := χ'.lift; rw [hχ'_snd] at h
        exact @IsHomLift.lift_eqToHom_comp _ _ _ _ p _ _ _ _ (F.map g') χ'.fst h _ a'.eq
      refine PullbackCat.hom_ext ?_ hχ'_snd
      exact IsStronglyCartesian.map_uniq p (F.map φ.snd) φ.fst hfac τ.fst χ'.fst
        (congrArg PullbackCat.Hom.fst hχ'_fac)

/-- Variant of `IsStronglyCartesian.pullback` taking strong `p`-cartesianness over `p.map φ.fst`. -/
theorem IsStronglyCartesian.pullback_of_fst (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) [p.IsStronglyCartesian (p.map φ.fst) φ.fst] :
    (PullbackCat.sndFunctor p F).IsStronglyCartesian φ.snd φ :=
  have : p.IsStronglyCartesian (F.map φ.snd) φ.fst :=
    isStronglyCartesian_of_eqToHom p (p.map φ.fst) (F.map φ.snd) φ.fst a.eq b.eq
      (IsHomLift.fac' p (F.map φ.snd) φ.fst)
  IsStronglyCartesian.pullback p F φ

/-- If `φ : a ⟶ b` in `PullbackCat p F` has `p`-cartesian first component over `F.map φ.snd`,
then `φ` is `(PullbackCat.sndFunctor p F)`-cartesian over `φ.snd`. -/
theorem IsCartesian.pullback (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) [p.IsCartesian (F.map φ.snd) φ.fst] :
    (PullbackCat.sndFunctor p F).IsCartesian φ.snd φ where
  toIsHomLift := IsHomLift.map (p := PullbackCat.sndFunctor p F) φ
  universal_property {a'} τ hτ := by
    rcases a with ⟨a₁, a₂, ha⟩
    rcases a' with ⟨a'₁, a'₂, ha'⟩
    obtain rfl : a₂ = a'₂ := (IsHomLift.domain_eq (PullbackCat.sndFunctor p F) φ.snd τ).symm
    have hτ_snd : τ.snd = φ.snd := pullbackCat_snd_eq hτ
    have hτ_fst : p.IsHomLift (F.map φ.snd) τ.fst := by have h := τ.lift; rwa [hτ_snd] at h
    let χ_fst : a'₁ ⟶ a₁ := IsCartesian.map p (F.map φ.snd) φ.fst τ.fst
    have hχ_fst_lift : p.IsHomLift (F.map (𝟙 a₂)) χ_fst := by
      rw [F.map_id]; exact IsCartesian.map_isHomLift p (F.map φ.snd) φ.fst τ.fst
    let χ : (⟨a'₁, a₂, ha'⟩ : PullbackCat p F) ⟶ ⟨a₁, a₂, ha⟩ :=
      ⟨χ_fst, 𝟙 a₂, hχ_fst_lift⟩
    refine ⟨χ, ⟨IsHomLift.map (p := PullbackCat.sndFunctor p F) χ, ?_⟩, ?_⟩
    · refine PullbackCat.hom_ext (IsCartesian.fac p (F.map φ.snd) φ.fst τ.fst) ?_
      simpa [χ] using hτ_snd.symm
    · rintro χ' ⟨hχ'_lift, hχ'_fac⟩
      have hχ'_snd : χ'.snd = 𝟙 a₂ := pullbackCat_snd_eq hχ'_lift
      have hχ'_fst_lift : p.IsHomLift (𝟙 (F.obj a₂)) χ'.fst := by
        have h := χ'.lift; rwa [hχ'_snd, F.map_id] at h
      exact PullbackCat.hom_ext
        (IsCartesian.map_uniq p (F.map φ.snd) φ.fst τ.fst χ'.fst
          (congrArg PullbackCat.Hom.fst hχ'_fac)) hχ'_snd

/-- Prefibered functors are stable under strict pullback along any functor `F : 𝒯 ⥤ 𝒮`. -/
theorem PullbackCat.isPreFibered_snd (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsPreFibered where
  exists_isCartesian' {a} {R} u := by
    let b_fst := IsPreFibered.pullbackObj a.eq (F.map u)
    let φ_fst : b_fst ⟶ a.fst := IsPreFibered.pullbackMap a.eq (F.map u)
    have hb : p.obj b_fst = F.obj R := IsPreFibered.pullbackObj_proj a.eq (F.map u)
    let b : PullbackCat p F := ⟨b_fst, R, hb⟩
    let φ : b ⟶ a := ⟨φ_fst, u, inferInstance⟩
    exact ⟨b, φ, IsCartesian.pullback p F φ⟩

/-- Prefibered instance for `PullbackCat.sndFunctor p F` when `p` is prefibered. -/
instance PullbackCat.instIsPreFiberedSnd (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsPreFibered :=
  PullbackCat.isPreFibered_snd p F

/-- Grothendieck fibrations are stable under strict pullback: if `p : 𝒳 ⥤ 𝒮` is fibered, then
`PullbackCat.sndFunctor p F : PullbackCat p F ⥤ 𝒯` is fibered for any `F : 𝒯 ⥤ 𝒮`. -/
theorem PullbackCat.isFibered_snd (p : 𝒳 ⥤ 𝒮) [p.IsFibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsFibered :=
  IsFibered.of_exists_isStronglyCartesian fun a R u ↦ by
    let b_fst := IsPreFibered.pullbackObj a.eq (F.map u)
    let φ_fst : b_fst ⟶ a.fst := IsPreFibered.pullbackMap a.eq (F.map u)
    have hb : p.obj b_fst = F.obj R := IsPreFibered.pullbackObj_proj a.eq (F.map u)
    have : p.IsCartesian (F.map u) φ_fst := IsPreFibered.pullbackMap.IsCartesian a.eq (F.map u)
    have hstrong : p.IsStronglyCartesian (F.map u) φ_fst :=
      IsFibered.isStronglyCartesian_of_isCartesian p (F.map u) φ_fst
    let b : PullbackCat p F := ⟨b_fst, R, hb⟩
    let φ : b ⟶ a := ⟨φ_fst, u, inferInstance⟩
    exact ⟨b, φ, IsStronglyCartesian.pullback p F φ⟩

/-- Grothendieck fibration instance for `PullbackCat.sndFunctor p F` when `p` is fibered. -/
instance PullbackCat.instIsFiberedSnd (p : 𝒳 ⥤ 𝒮) [p.IsFibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsFibered :=
  PullbackCat.isFibered_snd p F

private lemma pullbackCat_isCartesian_fst_of_snd {p : 𝒳 ⥤ 𝒮} [p.IsFibered] {F : 𝒯 ⥤ 𝒮}
    {a b : PullbackCat p F} (φ : a ⟶ b)
    (hφ : (PullbackCat.sndFunctor p F).IsCartesian φ.snd φ) :
    p.IsCartesian (p.map φ.fst) φ.fst := by
  let c_fst := IsPreFibered.pullbackObj b.eq (F.map φ.snd)
  let ψ_fst : c_fst ⟶ b.fst := IsPreFibered.pullbackMap b.eq (F.map φ.snd)
  have hc : p.obj c_fst = F.obj a.snd := IsPreFibered.pullbackObj_proj b.eq (F.map φ.snd)
  let c : PullbackCat p F := ⟨c_fst, a.snd, hc⟩
  let ψ : c ⟶ b := ⟨ψ_fst, φ.snd, inferInstance⟩
  have hψ : (PullbackCat.sndFunctor p F).IsCartesian φ.snd ψ :=
    IsCartesian.pullback p F ψ
  let e : a ≅ c := IsCartesian.domainUniqueUpToIso (PullbackCat.sndFunctor p F) φ.snd ψ φ
  have he_lift_snd : (PullbackCat.sndFunctor p F).IsHomLift (𝟙 a.snd) e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift (PullbackCat.sndFunctor p F) φ.snd ψ φ
  have he_snd : e.hom.snd = 𝟙 a.snd := pullbackCat_snd_eq he_lift_snd
  have he_fst_lift : p.IsHomLift (𝟙 (F.obj a.snd)) e.hom.fst := by
    have h := e.hom.lift; rwa [he_snd, F.map_id] at h
  let e_fst : a.fst ≅ c_fst := (PullbackCat.fstFunctor p F).mapIso e
  have hcomp_cart : p.IsCartesian (F.map φ.snd) (e_fst.hom ≫ ψ_fst) :=
    @IsCartesian.of_iso_comp _ _ _ _ p _ _ _ _ (F.map φ.snd) ψ_fst _ _ e_fst he_fst_lift
  have hfac : e_fst.hom ≫ ψ_fst = φ.fst :=
    congrArg PullbackCat.Hom.fst (IsCartesian.fac (PullbackCat.sndFunctor p F) φ.snd ψ φ)
  rw [hfac] at hcomp_cart
  exact isCartesian_of_eqToHom p (F.map φ.snd) (p.map φ.fst) φ.fst a.eq.symm b.eq.symm
    (IsHomLift.fac p (F.map φ.snd) φ.fst)

/-- When `p : 𝒳 ⥤ 𝒮` is fibered, a morphism `φ : a ⟶ b` in `PullbackCat p F` is strongly
`(PullbackCat.sndFunctor p F)`-cartesian if and only if `φ.fst` is strongly `p`-cartesian. -/
theorem PullbackCat.isStronglyCartesian_snd_iff (p : 𝒳 ⥤ 𝒮) [p.IsFibered] (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) :
    (PullbackCat.sndFunctor p F).IsStronglyCartesian φ.snd φ ↔
      p.IsStronglyCartesian (p.map φ.fst) φ.fst where
  mp _ :=
    have : p.IsCartesian (p.map φ.fst) φ.fst := pullbackCat_isCartesian_fst_of_snd φ inferInstance
    inferInstance
  mpr _ := IsStronglyCartesian.pullback_of_fst p F φ

/-- When `p : 𝒳 ⥤ 𝒮` is fibered, a morphism `φ : a ⟶ b` in `PullbackCat p F` is
`(PullbackCat.sndFunctor p F)`-cartesian if and only if `φ.fst` is `p`-cartesian. -/
theorem PullbackCat.isCartesian_snd_iff (p : 𝒳 ⥤ 𝒮) [p.IsFibered] (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) :
    (PullbackCat.sndFunctor p F).IsCartesian φ.snd φ ↔
      p.IsCartesian (p.map φ.fst) φ.fst where
  mp hφ := pullbackCat_isCartesian_fst_of_snd φ hφ
  mpr _ :=
    have : p.IsStronglyCartesian (p.map φ.fst) φ.fst := inferInstance
    have : (PullbackCat.sndFunctor p F).IsStronglyCartesian φ.snd φ :=
      IsStronglyCartesian.pullback_of_fst p F φ
    inferInstance

/-- When `p : 𝒳 ⥤ 𝒮` is fibered, the first pullback projection
`PullbackCat.fstFunctor p F : PullbackCat p F ⥤ 𝒳` is a cartesian functor from
`PullbackCat.sndFunctor p F` to `p`. -/
theorem PullbackCat.isCartesianFunctor_fstFunctor (p : 𝒳 ⥤ 𝒮) [p.IsFibered] (F : 𝒯 ⥤ 𝒮) :
    IsCartesianFunctor (PullbackCat.sndFunctor p F) p (PullbackCat.fstFunctor p F) :=
  fun _ _ φ hφ ↦ (PullbackCat.isCartesian_snd_iff p F φ).mp hφ

/-- If `φ : a ⟶ b` in `PullbackCat p F` has strongly `p`-cocartesian first component over
`F.map φ.snd`, then `φ` is strongly `(PullbackCat.sndFunctor p F)`-cocartesian over `φ.snd`. -/
theorem IsStronglyCocartesian.pullback (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b)
    [p.IsStronglyCocartesian (F.map φ.snd) φ.fst] :
    (PullbackCat.sndFunctor p F).IsStronglyCocartesian φ.snd φ where
  toIsHomLift := IsHomLift.map (p := PullbackCat.sndFunctor p F) φ
  universal_property' {b'} g τ hτ := by
    let g' : b.snd ⟶ b'.snd := g
    have hτ_snd : τ.snd = φ.snd ≫ g' := pullbackCat_snd_eq hτ
    have hτ_fst : p.IsHomLift (F.map τ.snd ≫ eqToHom b'.eq.symm) τ.fst :=
      @IsHomLift.lift_comp_eqToHom _ _ _ _ p _ _ _ _ (F.map τ.snd) τ.fst τ.lift _ b'.eq.symm
    have hfac : F.map τ.snd ≫ eqToHom b'.eq.symm =
        F.map φ.snd ≫ (F.map g' ≫ eqToHom b'.eq.symm) := by
      rw [hτ_snd, F.map_comp, Category.assoc]
    let χ_fst : b.fst ⟶ b'.fst :=
      IsStronglyCocartesian.map p (F.map φ.snd) φ.fst
        (g := F.map g' ≫ eqToHom b'.eq.symm) hfac τ.fst
    have hχ_fst_lift' : p.IsHomLift (F.map g' ≫ eqToHom b'.eq.symm) χ_fst :=
      IsStronglyCocartesian.map_isHomLift p (F.map φ.snd) φ.fst hfac τ.fst
    have hχ_fst_lift : p.IsHomLift (F.map g') χ_fst :=
      (IsHomLift.lift_comp_eqToHom_iff p (F.map g') χ_fst b'.eq.symm).mp hχ_fst_lift'
    let χ : b ⟶ b' := ⟨χ_fst, g', hχ_fst_lift⟩
    refine ⟨χ, ⟨IsHomLift.map (p := PullbackCat.sndFunctor p F) χ, ?_⟩, ?_⟩
    · refine PullbackCat.hom_ext ?_ hτ_snd.symm
      exact IsStronglyCocartesian.fac p (F.map φ.snd) φ.fst hfac τ.fst
    · rintro χ' ⟨hχ'_lift, hχ'_fac⟩
      have hχ'_snd : χ'.snd = g' := pullbackCat_snd_eq hχ'_lift
      have hχ'_fst_lift : p.IsHomLift (F.map g' ≫ eqToHom b'.eq.symm) χ'.fst := by
        have h := χ'.lift; rw [hχ'_snd] at h
        exact @IsHomLift.lift_comp_eqToHom _ _ _ _ p _ _ _ _ (F.map g') χ'.fst h _ b'.eq.symm
      refine PullbackCat.hom_ext ?_ hχ'_snd
      exact IsStronglyCocartesian.map_uniq p (F.map φ.snd) φ.fst hfac τ.fst χ'.fst
        (congrArg PullbackCat.Hom.fst hχ'_fac)

/-- If `φ : a ⟶ b` in `PullbackCat p F` has `p`-cocartesian first component over `F.map φ.snd`,
then `φ` is `(PullbackCat.sndFunctor p F)`-cocartesian over `φ.snd`. -/
theorem IsCocartesian.pullback (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) [p.IsCocartesian (F.map φ.snd) φ.fst] :
    (PullbackCat.sndFunctor p F).IsCocartesian φ.snd φ where
  toIsHomLift := IsHomLift.map (p := PullbackCat.sndFunctor p F) φ
  universal_property {b'} τ hτ := by
    rcases b with ⟨b₁, b₂, hb⟩
    rcases b' with ⟨b'₁, b'₂, hb'⟩
    obtain rfl : b₂ = b'₂ := (IsHomLift.codomain_eq (PullbackCat.sndFunctor p F) φ.snd τ).symm
    have hτ_snd : τ.snd = φ.snd := pullbackCat_snd_eq hτ
    have hτ_fst : p.IsHomLift (F.map φ.snd) τ.fst := by have h := τ.lift; rwa [hτ_snd] at h
    let χ_fst : b₁ ⟶ b'₁ := IsCocartesian.map p (F.map φ.snd) φ.fst τ.fst
    have hχ_fst_lift : p.IsHomLift (F.map (𝟙 b₂)) χ_fst := by
      rw [F.map_id]; exact IsCocartesian.map_isHomLift p (F.map φ.snd) φ.fst τ.fst
    let χ : (⟨b₁, b₂, hb⟩ : PullbackCat p F) ⟶ ⟨b'₁, b₂, hb'⟩ :=
      ⟨χ_fst, 𝟙 b₂, hχ_fst_lift⟩
    refine ⟨χ, ⟨IsHomLift.map (p := PullbackCat.sndFunctor p F) χ, ?_⟩, ?_⟩
    · refine PullbackCat.hom_ext (IsCocartesian.fac p (F.map φ.snd) φ.fst τ.fst) ?_
      simpa [χ] using hτ_snd.symm
    · rintro χ' ⟨hχ'_lift, hχ'_fac⟩
      have hχ'_snd : χ'.snd = 𝟙 b₂ := pullbackCat_snd_eq hχ'_lift
      have hχ'_fst_lift : p.IsHomLift (𝟙 (F.obj b₂)) χ'.fst := by
        have h := χ'.lift; rwa [hχ'_snd, F.map_id] at h
      exact PullbackCat.hom_ext
        (IsCocartesian.map_uniq p (F.map φ.snd) φ.fst τ.fst χ'.fst
          (congrArg PullbackCat.Hom.fst hχ'_fac)) hχ'_snd

/-- Pre-opfibered functors are stable under strict pullback along any functor `F : 𝒯 ⥤ 𝒮`. -/
theorem PullbackCat.isPreOpfibered_snd (p : 𝒳 ⥤ 𝒮) [p.IsPreOpfibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsPreOpfibered where
  exists_isCocartesian' {a} {S} u := by
    let b_fst := IsPreOpfibered.pushforwardObj a.eq (F.map u)
    let φ_fst : a.fst ⟶ b_fst := IsPreOpfibered.pushforwardMap a.eq (F.map u)
    have hb : p.obj b_fst = F.obj S := IsPreOpfibered.pushforwardObj_proj a.eq (F.map u)
    let b : PullbackCat p F := ⟨b_fst, S, hb⟩
    let φ : a ⟶ b := ⟨φ_fst, u, inferInstance⟩
    exact ⟨b, φ, IsCocartesian.pullback p F φ⟩

/-- Pre-opfibered instance for `PullbackCat.sndFunctor p F` when `p` is pre-opfibered. -/
instance PullbackCat.instIsPreOpfiberedSnd (p : 𝒳 ⥤ 𝒮) [p.IsPreOpfibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsPreOpfibered :=
  PullbackCat.isPreOpfibered_snd p F

/-- Grothendieck opfibrations are stable under strict pullback along any functor `F : 𝒯 ⥤ 𝒮`. -/
theorem PullbackCat.isOpfibered_snd (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsOpfibered :=
  IsOpfibered.of_exists_isStronglyCocartesian fun a S u ↦ by
    let b_fst := IsPreOpfibered.pushforwardObj a.eq (F.map u)
    let φ_fst : a.fst ⟶ b_fst := IsPreOpfibered.pushforwardMap a.eq (F.map u)
    have hb : p.obj b_fst = F.obj S := IsPreOpfibered.pushforwardObj_proj a.eq (F.map u)
    have : p.IsCocartesian (F.map u) φ_fst :=
      IsPreOpfibered.pushforwardMap_isCocartesian a.eq (F.map u)
    have hstrong : p.IsStronglyCocartesian (F.map u) φ_fst :=
      IsOpfibered.isStronglyCocartesian_of_isCocartesian p (F.map u) φ_fst
    let b : PullbackCat p F := ⟨b_fst, S, hb⟩
    let φ : a ⟶ b := ⟨φ_fst, u, inferInstance⟩
    exact ⟨b, φ, IsStronglyCocartesian.pullback p F φ⟩

/-- Grothendieck opfibration instance for `PullbackCat.sndFunctor p F` when `p` is opfibered. -/
instance PullbackCat.instIsOpfiberedSnd (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsOpfibered :=
  PullbackCat.isOpfibered_snd p F

private lemma pullbackCat_isCocartesian_fst_of_snd {p : 𝒳 ⥤ 𝒮} [p.IsOpfibered] {F : 𝒯 ⥤ 𝒮}
    {a b : PullbackCat p F} (φ : a ⟶ b)
    (hφ : (PullbackCat.sndFunctor p F).IsCocartesian φ.snd φ) :
    p.IsCocartesian (p.map φ.fst) φ.fst := by
  let c_fst := IsPreOpfibered.pushforwardObj a.eq (F.map φ.snd)
  let ψ_fst : a.fst ⟶ c_fst := IsPreOpfibered.pushforwardMap a.eq (F.map φ.snd)
  have hc : p.obj c_fst = F.obj b.snd := IsPreOpfibered.pushforwardObj_proj a.eq (F.map φ.snd)
  let c : PullbackCat p F := ⟨c_fst, b.snd, hc⟩
  let ψ : a ⟶ c := ⟨ψ_fst, φ.snd, inferInstance⟩
  have hψ : (PullbackCat.sndFunctor p F).IsCocartesian φ.snd ψ :=
    IsCocartesian.pullback p F ψ
  let e : c ≅ b := IsCocartesian.codomainUniqueUpToIso (PullbackCat.sndFunctor p F) φ.snd ψ φ
  have he_lift_snd : (PullbackCat.sndFunctor p F).IsHomLift (𝟙 b.snd) e.hom :=
    IsCocartesian.map_isHomLift (PullbackCat.sndFunctor p F) φ.snd ψ φ
  have he_snd : e.hom.snd = 𝟙 b.snd := pullbackCat_snd_eq he_lift_snd
  have he_fst_lift : p.IsHomLift (𝟙 (F.obj b.snd)) e.hom.fst := by
    have h := e.hom.lift; rwa [he_snd, F.map_id] at h
  let e_fst : c_fst ≅ b.fst := (PullbackCat.fstFunctor p F).mapIso e
  have hcomp_cocart : p.IsCocartesian (F.map φ.snd) (ψ_fst ≫ e_fst.hom) :=
    @IsCocartesian.of_comp_iso _ _ _ _ p _ _ _ _ (F.map φ.snd) ψ_fst _ _ e_fst he_fst_lift
  have hfac : ψ_fst ≫ e_fst.hom = φ.fst :=
    congrArg PullbackCat.Hom.fst (IsCocartesian.fac (PullbackCat.sndFunctor p F) φ.snd ψ φ)
  rw [hfac] at hcomp_cocart
  exact isCocartesian_of_eqToHom p (F.map φ.snd) (p.map φ.fst) φ.fst a.eq.symm b.eq.symm
    (IsHomLift.fac p (F.map φ.snd) φ.fst)

/-- When `p : 𝒳 ⥤ 𝒮` is opfibered, a morphism `φ : a ⟶ b` in `PullbackCat p F` is strongly
`(PullbackCat.sndFunctor p F)`-cocartesian if and only if `φ.fst` is strongly `p`-cocartesian. -/
theorem PullbackCat.isStronglyCocartesian_snd_iff (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) :
    (PullbackCat.sndFunctor p F).IsStronglyCocartesian φ.snd φ ↔
      p.IsStronglyCocartesian (p.map φ.fst) φ.fst where
  mp _ :=
    have : p.IsCocartesian (p.map φ.fst) φ.fst :=
      pullbackCat_isCocartesian_fst_of_snd φ inferInstance
    inferInstance
  mpr _ :=
    have : p.IsStronglyCocartesian (F.map φ.snd) φ.fst :=
      isStronglyCocartesian_of_eqToHom p (p.map φ.fst) (F.map φ.snd) φ.fst a.eq b.eq
        (IsHomLift.fac' p (F.map φ.snd) φ.fst)
    IsStronglyCocartesian.pullback p F φ

/-- When `p : 𝒳 ⥤ 𝒮` is opfibered, a morphism `φ : a ⟶ b` in `PullbackCat p F` is
`(PullbackCat.sndFunctor p F)`-cocartesian if and only if `φ.fst` is `p`-cocartesian. -/
theorem PullbackCat.isCocartesian_snd_iff (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] (F : 𝒯 ⥤ 𝒮)
    {a b : PullbackCat p F} (φ : a ⟶ b) :
    (PullbackCat.sndFunctor p F).IsCocartesian φ.snd φ ↔
      p.IsCocartesian (p.map φ.fst) φ.fst where
  mp hφ := pullbackCat_isCocartesian_fst_of_snd φ hφ
  mpr _ :=
    have : p.IsStronglyCocartesian (p.map φ.fst) φ.fst := inferInstance
    have : (PullbackCat.sndFunctor p F).IsStronglyCocartesian φ.snd φ :=
      (PullbackCat.isStronglyCocartesian_snd_iff p F φ).mpr this
    inferInstance

/-- When `p : 𝒳 ⥤ 𝒮` is opfibered, the first pullback projection
`PullbackCat.fstFunctor p F : PullbackCat p F ⥤ 𝒳` is a cocartesian functor from
`PullbackCat.sndFunctor p F` to `p`. -/
theorem PullbackCat.isCocartesianFunctor_fstFunctor (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] (F : 𝒯 ⥤ 𝒮) :
    IsCocartesianFunctor (PullbackCat.sndFunctor p F) p (PullbackCat.fstFunctor p F) :=
  fun _ _ φ hφ ↦ (PullbackCat.isCocartesian_snd_iff p F φ).mp hφ

/-- When `p : 𝒳 ⥤ 𝒮` is fibered, any functor `K : 𝒳 ⥤ 𝒴` preserving strongly cartesian morphisms
is a cartesian functor from `p` to `q`. -/
theorem IsCartesianFunctor.of_preserves_isStronglyCartesian
    (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) [p.IsFibered] (K : 𝒳 ⥤ 𝒴)
    (hK : ∀ ⦃a b : 𝒳⦄ (φ : a ⟶ b),
      p.IsStronglyCartesian (p.map φ) φ → q.IsStronglyCartesian (q.map (K.map φ)) (K.map φ)) :
    IsCartesianFunctor p q K :=
  fun _ _ φ _ ↦
    have : p.IsStronglyCartesian (p.map φ) φ :=
      IsFibered.isStronglyCartesian_of_isCartesian p (p.map φ) φ
    have : q.IsStronglyCartesian (q.map (K.map φ)) (K.map φ) := hK φ this
    inferInstance

/-- Over a strictly commuting square `K ⋙ q = p ⋙ L`, `K` is a cartesian functor as soon as
every base morphism `f : R ⟶ p.obj a` admits a `p`-cartesian lift `φ : b ⟶ a` whose image
`K.map φ` is `q`-cartesian over `L.map f`. -/
theorem IsCartesianFunctor.of_strict_lift
    (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (K : 𝒳 ⥤ 𝒴) (L : 𝒮 ⥤ 𝒯) (hsq : K ⋙ q = p ⋙ L)
    (hlift : ∀ (a : 𝒳) (R : 𝒮) (f : R ⟶ p.obj a),
      ∃ (b : 𝒳) (φ : b ⟶ a), p.IsCartesian f φ ∧ q.IsCartesian (L.map f) (K.map φ)) :
    IsCartesianFunctor p q K := by
  intro a' a ψ hψ
  obtain ⟨b, φ, hφ, hKφ⟩ := hlift a (p.obj a') (p.map ψ)
  let e : a' ≅ b := IsCartesian.domainUniqueUpToIso p (p.map ψ) φ ψ
  have he_fac : e.hom ≫ φ = ψ := IsCartesian.fac p (p.map ψ) φ ψ
  have hb_base : p.obj b = p.obj a' := IsHomLift.domain_eq p (p.map ψ) φ
  have he_lift_p : p.IsHomLift (𝟙 (p.obj a')) e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift p (p.map ψ) φ ψ
  have he_p : p.map e.hom = eqToHom hb_base.symm := by
    simpa using IsHomLift.fac' p (𝟙 (p.obj a')) e.hom
  have ha'q : q.obj (K.obj a') = L.obj (p.obj a') := Functor.congr_obj hsq a'
  have hbq : q.obj (K.obj b) = L.obj (p.obj b) := Functor.congr_obj hsq b
  have hq_obj : q.obj (K.obj a') = q.obj (K.obj b) :=
    ha'q.trans ((congrArg L.obj hb_base.symm).trans hbq.symm)
  have he_q : q.map (K.map e.hom) = eqToHom hq_obj := by
    have hcongr := Functor.congr_hom hsq e.hom; dsimp at hcongr
    rw [he_p, eqToHom_map] at hcongr; simpa [eqToHom_trans] using hcongr
  have he_lift : q.IsHomLift (𝟙 (q.obj (K.obj b))) (K.map e.hom) :=
    IsHomLift.of_fac' q (𝟙 (q.obj (K.obj b))) (K.map e.hom) hq_obj rfl (by simp [he_q])
  have hKφ_map : q.IsCartesian (q.map (K.map φ)) (K.map φ) := by
    have haq : q.obj (K.obj a) = L.obj (p.obj a) := Functor.congr_obj hsq a
    have hcongr := Functor.congr_hom hsq φ; dsimp at hcongr
    have hpmap : p.map φ = eqToHom hb_base ≫ p.map ψ := by
      simpa using IsHomLift.fac' p (p.map ψ) φ
    rw [hpmap, L.map_comp, eqToHom_map] at hcongr
    have ha'L : L.obj (p.obj a') = q.obj (K.obj b) :=
      (congrArg L.obj hb_base.symm).trans hbq.symm
    exact isCartesian_of_eqToHom q (L.map (p.map ψ)) (q.map (K.map φ)) (K.map φ)
      ha'L haq.symm (by rw [hcongr]; simp)
  have hcomp : q.IsCartesian (q.map (K.map φ)) (K.map e.hom ≫ K.map φ) :=
    @IsCartesian.of_iso_comp _ _ _ _ q _ _ _ _ (q.map (K.map φ)) (K.map φ) _ _
      (K.mapIso e) he_lift
  rw [← K.map_comp, he_fac] at hcomp
  have hq_fac : q.map (K.map φ) = eqToHom hq_obj.symm ≫ q.map (K.map ψ) ≫ eqToHom rfl := by
    have h := congrArg q.map (congrArg K.map he_fac)
    rw [K.map_comp, q.map_comp, he_q] at h; simp [← h]
  exact isCartesian_of_eqToHom q (q.map (K.map φ)) (q.map (K.map ψ)) (K.map ψ)
    hq_obj.symm rfl hq_fac

/-- Specialization of `IsCartesianFunctor.of_strict_lift` using `IsPreFibered.pullbackMap` when
`[p.IsFibered]`. -/
theorem IsCartesianFunctor.of_strict_lift_pullbackMap
    (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) [p.IsFibered] (K : 𝒳 ⥤ 𝒴) (L : 𝒮 ⥤ 𝒯) (hsq : K ⋙ q = p ⋙ L)
    (hlift : ∀ (a : 𝒳) (R : 𝒮) (f : R ⟶ p.obj a),
      q.IsCartesian (L.map f) (K.map (IsPreFibered.pullbackMap rfl f))) :
    IsCartesianFunctor p q K :=
  IsCartesianFunctor.of_strict_lift p q K L hsq fun a _ f ↦
    ⟨_, IsPreFibered.pullbackMap rfl f, inferInstance, hlift a _ f⟩

/-- When `p : 𝒳 ⥤ 𝒮` is opfibered, any functor `K : 𝒳 ⥤ 𝒴` preserving strongly cocartesian
morphisms is a cocartesian functor from `p` to `q`. -/
theorem IsCocartesianFunctor.of_preserves_isStronglyCocartesian
    (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) [p.IsOpfibered] (K : 𝒳 ⥤ 𝒴)
    (hK : ∀ ⦃a b : 𝒳⦄ (φ : a ⟶ b),
      p.IsStronglyCocartesian (p.map φ) φ →
        q.IsStronglyCocartesian (q.map (K.map φ)) (K.map φ)) :
    IsCocartesianFunctor p q K :=
  fun _ _ φ _ ↦
    have : p.IsStronglyCocartesian (p.map φ) φ :=
      IsOpfibered.isStronglyCocartesian_of_isCocartesian p (p.map φ) φ
    have : q.IsStronglyCocartesian (q.map (K.map φ)) (K.map φ) := hK φ this
    inferInstance

/-- Over a strictly commuting square `K ⋙ q = p ⋙ L`, `K` is a cocartesian functor as soon as
every base morphism `f : p.obj a ⟶ S` admits a `p`-cocartesian lift `φ : a ⟶ b` whose image
`K.map φ` is `q`-cocartesian over `L.map f`. -/
theorem IsCocartesianFunctor.of_strict_lift
    (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (K : 𝒳 ⥤ 𝒴) (L : 𝒮 ⥤ 𝒯) (hsq : K ⋙ q = p ⋙ L)
    (hlift : ∀ (a : 𝒳) (S : 𝒮) (f : p.obj a ⟶ S),
      ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ ∧ q.IsCocartesian (L.map f) (K.map φ)) :
    IsCocartesianFunctor p q K := by
  intro a b' ψ hψ
  obtain ⟨b, φ, hφ, hKφ⟩ := hlift a (p.obj b') (p.map ψ)
  let e : b ≅ b' := IsCocartesian.codomainUniqueUpToIso p (p.map ψ) φ ψ
  have he_fac : φ ≫ e.hom = ψ := IsCocartesian.fac p (p.map ψ) φ ψ
  have hb_base : p.obj b = p.obj b' := IsHomLift.codomain_eq p (p.map ψ) φ
  have he_lift_p : p.IsHomLift (𝟙 (p.obj b')) e.hom :=
    IsCocartesian.map_isHomLift p (p.map ψ) φ ψ
  have he_p : p.map e.hom = eqToHom hb_base := by
    simpa using IsHomLift.fac' p (𝟙 (p.obj b')) e.hom
  have haq : q.obj (K.obj a) = L.obj (p.obj a) := Functor.congr_obj hsq a
  have hbq : q.obj (K.obj b) = L.obj (p.obj b) := Functor.congr_obj hsq b
  have hb'q : q.obj (K.obj b') = L.obj (p.obj b') := Functor.congr_obj hsq b'
  have hq_obj : q.obj (K.obj b) = q.obj (K.obj b') :=
    hbq.trans ((congrArg L.obj hb_base).trans hb'q.symm)
  have he_q : q.map (K.map e.hom) = eqToHom hq_obj := by
    have hcongr := Functor.congr_hom hsq e.hom; dsimp at hcongr
    rw [he_p, eqToHom_map] at hcongr; simpa [eqToHom_trans] using hcongr
  have he_lift : q.IsHomLift (𝟙 (q.obj (K.obj b))) (K.map e.hom) :=
    IsHomLift.of_fac' q (𝟙 (q.obj (K.obj b))) (K.map e.hom) rfl hq_obj.symm (by simp [he_q])
  have hKφ_map : q.IsCocartesian (q.map (K.map φ)) (K.map φ) := by
    have hcongr := Functor.congr_hom hsq φ; dsimp at hcongr
    have hpmap : p.map φ = p.map ψ ≫ eqToHom hb_base.symm := by
      simpa using IsHomLift.fac' p (p.map ψ) φ
    rw [hpmap, L.map_comp, eqToHom_map] at hcongr
    have hb'L : L.obj (p.obj b') = q.obj (K.obj b) :=
      (congrArg L.obj hb_base.symm).trans hbq.symm
    exact isCocartesian_of_eqToHom q (L.map (p.map ψ)) (q.map (K.map φ)) (K.map φ)
      haq.symm hb'L (by rw [hcongr]; simp)
  have hcomp : q.IsCocartesian (q.map (K.map φ)) (K.map φ ≫ K.map e.hom) :=
    @IsCocartesian.of_comp_iso _ _ _ _ q _ _ _ _ (q.map (K.map φ)) (K.map φ) _ _
      (K.mapIso e) he_lift
  rw [← K.map_comp, he_fac] at hcomp
  have hq_fac : q.map (K.map φ) = eqToHom rfl ≫ q.map (K.map ψ) ≫ eqToHom hq_obj.symm := by
    have h := congrArg q.map (congrArg K.map he_fac)
    rw [K.map_comp, q.map_comp, he_q] at h; simp [← h]
  exact isCocartesian_of_eqToHom q (q.map (K.map φ)) (q.map (K.map ψ)) (K.map ψ)
    rfl hq_obj hq_fac

end Functor

end PullbackAndCartesianCriteria

section CoGrothendieckSection

namespace Pseudofunctor.CoGrothendieck

open CategoryTheory.Functor Opposite Bicategory

variable {𝒮 : Type*} [Category* 𝒮] {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat}

/-- Base component formula for any morphism `φ : X ⟶ Y` in `∫ᶜ F` lifting `f : R ⟶ S` along
`CoGrothendieck.forget F`. -/
lemma base_eq_of_isHomLift {R S : 𝒮} {X Y : ∫ᶜ F} (f : R ⟶ S) (φ : X ⟶ Y)
    [(forget F).IsHomLift f φ] :
    φ.base =
      eqToHom (IsHomLift.domain_eq (forget F) f φ) ≫ f ≫
        eqToHom (IsHomLift.codomain_eq (forget F) f φ).symm :=
  IsHomLift.fac' (forget F) f φ

/-- Any morphism `α : X.fiber ⟶ (domainCartesianLift Y.fiber f).fiber` in the fiber over `X.base`
induces via `(ι F X.base).map α ≫ cartesianLift Y.fiber f` the morphism `⟨f, α⟩ : X ⟶ Y`. -/
theorem ι_map_comp_cartesianLift {X Y : ∫ᶜ F} (f : X.base ⟶ Y.base)
    (α : X.fiber ⟶ (domainCartesianLift Y.fiber f).fiber) :
    ((ι F X.base).map α ≫ cartesianLift Y.fiber f : X ⟶ Y) = ⟨f, α⟩ := by
  have hbase : ((ι F X.base).map α ≫ cartesianLift Y.fiber f).base = f := Category.id_comp f
  refine Hom.ext _ _ hbase ?_
  have hid := Hom.congr (Category.id_comp (cartesianLift Y.fiber f))
  change (α ≫ (F.mapId ⟨op X.base⟩).inv.toNatTrans.app (domainCartesianLift Y.fiber f).fiber) ≫
      (F.map (𝟙 X.base).op.toLoc).toFunctor.map (𝟙 _) ≫
      (F.mapComp f.op.toLoc (𝟙 X.base).op.toLoc).inv.toNatTrans.app Y.fiber =
    α ≫ eqToHom _
  change (F.mapId ⟨op X.base⟩).inv.toNatTrans.app (domainCartesianLift Y.fiber f).fiber ≫
      (F.map (𝟙 X.base).op.toLoc).toFunctor.map (𝟙 _) ≫
      (F.mapComp f.op.toLoc (𝟙 X.base).op.toLoc).inv.toNatTrans.app Y.fiber =
    𝟙 _ ≫ eqToHom _ at hid
  rw [Category.assoc, hid]
  simp

/-- Canonical vertical-cartesian factorization in `∫ᶜ F`: every morphism `φ : X ⟶ Y` factors as
`(ι F X.base).map φ.fiber ≫ cartesianLift Y.fiber φ.base`. -/
theorem ι_map_fiber_comp_cartesianLift {X Y : ∫ᶜ F} (φ : X ⟶ Y) :
    (ι F X.base).map φ.fiber ≫ cartesianLift Y.fiber φ.base = φ :=
  ι_map_comp_cartesianLift φ.base φ.fiber

private lemma base_eq_of_isHomLift_same {R S : 𝒮} {X Y : ∫ᶜ F} (f : R ⟶ S) (φ ψ : X ⟶ Y)
    [(forget F).IsHomLift f φ] [(forget F).IsHomLift f ψ] : φ.base = ψ.base :=
  (base_eq_of_isHomLift f φ).trans (base_eq_of_isHomLift f ψ).symm

/-- Two morphisms `φ, ψ : X ⟶ Y` in `∫ᶜ F` lifting the same base morphism `f : R ⟶ S` along
`CoGrothendieck.forget F` are equal if and only if their fiber components agree up to the induced
base-equality transport. -/
theorem fiber_hom_lift_eq {R S : 𝒮} {X Y : ∫ᶜ F} (f : R ⟶ S) (φ ψ : X ⟶ Y)
    [(forget F).IsHomLift f φ] [(forget F).IsHomLift f ψ] :
    φ = ψ ↔
      φ.fiber = ψ.fiber ≫ eqToHom (by rw [base_eq_of_isHomLift_same f φ ψ]) := by
  rw [Hom.ext_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨base_eq_of_isHomLift_same f φ ψ, h⟩⟩

/-- Any morphism `φ : X ⟶ Y` in `∫ᶜ F` whose fiber component `φ.fiber` is an isomorphism is
strongly `(CoGrothendieck.forget F)`-cartesian over `φ.base`. -/
theorem isStronglyCartesian_of_isIso_fiber {X Y : ∫ᶜ F} (φ : X ⟶ Y) [IsIso φ.fiber] :
    (forget F).IsStronglyCartesian φ.base φ := by
  rcases X with ⟨Xb, Xf⟩
  rcases Y with ⟨Yb, Yf⟩
  let m : (⟨Xb, Xf⟩ : ∫ᶜ F) ⟶ domainCartesianLift Yf φ.base := (ι F Xb).map φ.fiber
  have he_iso : IsIso m := (ι F Xb).map_isIso φ.fiber
  have he_lift : (forget F).IsHomLift (𝟙 Xb) m := HasFibers.homLift (p := forget F) φ.fiber
  have he_strong : (forget F).IsStronglyCartesian (𝟙 Xb) m :=
    IsStronglyCartesian.of_isIso (forget F) (𝟙 Xb) m
  have hlift_strong : (forget F).IsStronglyCartesian φ.base (cartesianLift Yf φ.base) :=
    isStronglyCartesian_homCartesianLift Yf φ.base
  have hcomp : (forget F).IsStronglyCartesian (𝟙 Xb ≫ φ.base)
      (m ≫ cartesianLift Yf φ.base) := inferInstance
  have hfac : m ≫ cartesianLift Yf φ.base = φ := ι_map_fiber_comp_cartesianLift φ
  rw [hfac] at hcomp
  have : (forget F).IsStronglyCartesian (𝟙 Xb ≫ φ.base) φ := hcomp
  exact isStronglyCartesian_of_eqToHom (forget F) (𝟙 Xb ≫ φ.base) φ.base φ rfl rfl (by simp)

/-- A morphism `φ : X ⟶ Y` in `∫ᶜ F` is strongly `(CoGrothendieck.forget F)`-cartesian over
`φ.base` if and only if its fiber component `φ.fiber` is an isomorphism. -/
theorem isStronglyCartesian_iff_isIso_fiber {X Y : ∫ᶜ F} (φ : X ⟶ Y) :
    (forget F).IsStronglyCartesian φ.base φ ↔ IsIso φ.fiber where
  mp hφ := by
    rcases X with ⟨Xb, Xf⟩; rcases Y with ⟨Yb, Yf⟩
    let ψ : domainCartesianLift Yf φ.base ⟶ ⟨Yb, Yf⟩ := cartesianLift Yf φ.base
    have hψ : (forget F).IsStronglyCartesian φ.base ψ :=
      isStronglyCartesian_homCartesianLift Yf φ.base
    let e : (⟨Xb, Xf⟩ : ∫ᶜ F) ≅ domainCartesianLift Yf φ.base :=
      IsCartesian.domainUniqueUpToIso (forget F) φ.base ψ φ
    have he_lift : (forget F).IsHomLift (𝟙 Xb) e.hom :=
      IsCartesian.domainUniqueUpToIso_inv_isHomLift (forget F) φ.base ψ φ
    let e_fib : Xf ≅ (domainCartesianLift Yf φ.base).fiber :=
      HasFibers.Fib.isoMk (p := forget F) e he_lift
    have he_map : (ι F Xb).map e_fib.hom = e.hom :=
      @HasFibers.Fib.map_homMk _ _ _ _ (forget F) _ Xb Xf
        (domainCartesianLift Yf φ.base).fiber e.hom he_lift
    have he_fac : e.hom ≫ ψ = φ := IsCartesian.fac (forget F) φ.base ψ φ
    have hstep :
        ((ι F Xb).map e_fib.hom : (⟨Xb, Xf⟩ : ∫ᶜ F) ⟶ domainCartesianLift Yf φ.base) ≫ ψ =
          e.hom ≫ ψ :=
      congrArg (fun k : (⟨Xb, Xf⟩ : ∫ᶜ F) ⟶ domainCartesianLift Yf φ.base ↦ k ≫ ψ) he_map
    have hcomp : (⟨φ.base, e_fib.hom⟩ : (⟨Xb, Xf⟩ : ∫ᶜ F) ⟶ ⟨Yb, Yf⟩) = φ :=
      (ι_map_comp_cartesianLift φ.base e_fib.hom).symm.trans (hstep.trans he_fac)
    have hfib : φ.fiber = e_fib.hom ≫ eqToHom (hcomp.symm ▸ rfl) := Hom.congr hcomp.symm
    rw [hfib]; exact IsIso.comp_isIso
  mpr _ := isStronglyCartesian_of_isIso_fiber φ

/-- A morphism `φ : X ⟶ Y` in `∫ᶜ F` is `(CoGrothendieck.forget F)`-cartesian over `φ.base`
if and only if its fiber component `φ.fiber` is an isomorphism. -/
theorem isCartesian_iff_isIso_fiber {X Y : ∫ᶜ F} (φ : X ⟶ Y) :
    (forget F).IsCartesian φ.base φ ↔ IsIso φ.fiber := by
  rw [← isStronglyCartesian_iff_isIso_fiber φ]
  exact ⟨fun _ ↦ IsFibered.isStronglyCartesian_of_isCartesian (forget F) φ.base φ,
    fun _ ↦ inferInstance⟩

/-- Every isomorphism `φ : X ⟶ Y` in `∫ᶜ F` has an isomorphism as its fiber component. -/
theorem isIso_fiber_of_isIso {X Y : ∫ᶜ F} (φ : X ⟶ Y) [IsIso φ] : IsIso φ.fiber := by
  have : (forget F).IsHomLift φ.base φ := IsHomLift.map (forget F) φ
  have : (forget F).IsStronglyCartesian φ.base φ :=
    IsStronglyCartesian.of_isIso (forget F) φ.base φ
  exact (isStronglyCartesian_iff_isIso_fiber φ).mp this

/-- A morphism `φ : X ⟶ Y` in `∫ᶜ F` is an isomorphism if and only if both `φ.base` and
`φ.fiber` are isomorphisms. -/
theorem isIso_iff_isIso_base_and_isIso_fiber {X Y : ∫ᶜ F} (φ : X ⟶ Y) :
    IsIso φ ↔ IsIso φ.base ∧ IsIso φ.fiber where
  mp _ := ⟨(forget F).map_isIso φ, isIso_fiber_of_isIso φ⟩
  mpr := fun ⟨_, _⟩ ↦ by
    have : (forget F).IsStronglyCartesian φ.base φ := isStronglyCartesian_of_isIso_fiber φ
    exact IsStronglyCartesian.isIso_of_base_isIso (forget F) φ.base φ

end Pseudofunctor.CoGrothendieck

end CoGrothendieckSection

section Witnesses

open Opposite Bicategory Pseudofunctor.CoGrothendieck

private lemma nontrivial_fin2 : Nontrivial (Fin 2) := inferInstance

private lemma nontrivial_arrow_fin2 : Nontrivial (Arrow (Fin 2)) :=
  ⟨Arrow.mk (𝟙 (0 : Fin 2)), Arrow.mk (𝟙 (1 : Fin 2)),
    fun h ↦ Fin.zero_ne_one (congrArg Comma.left h)⟩

private lemma nontrivial_type0 : Nontrivial (Type 0) :=
  ⟨Bool, Empty, fun h ↦ by
    have hb : Nonempty Bool := ⟨true⟩
    rw [h] at hb
    exact hb.elim Empty.elim⟩

private lemma nontrivial_arrow_type0 : Nontrivial (Arrow (Type 0)) :=
  ⟨Arrow.mk (𝟙 (Bool : Type 0)), Arrow.mk (𝟙 (Empty : Type 0)), fun h ↦ by
    have hb : Nonempty Bool := ⟨true⟩
    have hl : Bool = Empty := congrArg Comma.left h
    rw [hl] at hb
    exact hb.elim Empty.elim⟩

private lemma fin2_not_one_le_zero (h : (1 : Fin 2) ⟶ (0 : Fin 2)) : False :=
  absurd (leOfHom h) (by decide)

private lemma over_mk_ne_of_ne {C : Type*} [Category* C] {S X : C} {f g : X ⟶ S}
    (hfg : f ≠ g) : Over.mk f ≠ Over.mk g := fun h ↦
  hfg (by injection h)

private lemma under_mk_ne_of_ne {C : Type*} [Category* C] {S X : C} {f g : S ⟶ X}
    (hfg : f ≠ g) : Under.mk f ≠ Under.mk g := fun h ↦
  hfg (by injection h)

/-- Positive nontrivial witness for `Arrow.leftFunc`-strongly cartesian morphisms in `Fin 2`. -/
theorem Arrow.exists_nontrivial_isStronglyCartesian_leftFunc :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Arrow C))
      (f g : Arrow C) (φ : f ⟶ g),
      ¬ IsIso φ.left ∧ (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCartesian φ.left φ := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let φ : Arrow.mk u ⟶ Arrow.mk (𝟙 (1 : Fin 2)) :=
    Arrow.homMk u (𝟙 (1 : Fin 2)) (Subsingleton.elim _ _)
  have hright : IsIso φ.right := inferInstanceAs (IsIso (𝟙 (1 : Fin 2)))
  refine ⟨Fin 2, inferInstance, nontrivial_fin2, nontrivial_arrow_fin2, _, _, φ,
    fun hiso ↦ fin2_not_one_le_zero (@inv (Fin 2) _ _ _ φ.left hiso),
    (Arrow.isStronglyCartesian_leftFunc_iff_isIso_right φ).mpr hright⟩

/-- Negative nontrivial witness for `Arrow.leftFunc`-strongly cartesian morphisms in `Fin 2`. -/
theorem Arrow.exists_nontrivial_not_isStronglyCartesian_leftFunc :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Arrow C))
      (f g : Arrow C) (φ : f ⟶ g),
      ¬ (Arrow.leftFunc : Arrow C ⥤ C).IsStronglyCartesian φ.left φ := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let φ : Arrow.mk (𝟙 (0 : Fin 2)) ⟶ Arrow.mk u :=
    Arrow.homMk (𝟙 (0 : Fin 2)) u (Subsingleton.elim _ _)
  refine ⟨Fin 2, inferInstance, nontrivial_fin2, nontrivial_arrow_fin2, _, _, φ, fun h ↦ ?_⟩
  have hiso : IsIso φ.right := (Arrow.isStronglyCartesian_leftFunc_iff_isIso_right φ).mp h
  exact fin2_not_one_le_zero (@inv (Fin 2) _ _ _ φ.right hiso)

/-- Positive nontrivial witness for `Arrow.leftFunc`-cocartesian morphisms in `Type 0`. -/
theorem Arrow.exists_nontrivial_isCocartesian_leftFunc :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Limits.HasPushouts C) (_ : Nontrivial C)
      (_ : Nontrivial (Arrow C)) (f g : Arrow C) (φ : f ⟶ g),
      ¬ IsIso φ.left ∧ (Arrow.leftFunc : Arrow C ⥤ C).IsCocartesian φ.left φ := by
  let e : Empty ⟶ Bool := TypeCat.ofHom Empty.elim
  let f : Arrow (Type 0) := Arrow.mk (𝟙 (Empty : Type 0))
  let g : Arrow (Type 0) := Arrow.mk (𝟙 (Bool : Type 0))
  let φ : f ⟶ g := Arrow.homMk e e (by dsimp [f, g]; simp)
  have hfiso : IsIso f.hom := inferInstanceAs (IsIso (𝟙 (Empty : Type 0)))
  have hgiso : IsIso g.hom := inferInstanceAs (IsIso (𝟙 (Bool : Type 0)))
  refine ⟨Type 0, inferInstance, inferInstance, nontrivial_type0, nontrivial_arrow_type0,
    f, g, φ, fun hiso ↦ Empty.elim ((@inv (Type 0) _ _ _ φ.left hiso) true), ?_⟩
  rw [Arrow.isCocartesian_leftFunc_iff_isPushout]
  exact IsPushout.of_horiz_isIso ⟨(Arrow.w φ).symm⟩

/-- Negative nontrivial witness for `Arrow.leftFunc`-cocartesian morphisms in `Type 0`. -/
theorem Arrow.exists_nontrivial_not_isCocartesian_leftFunc :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Limits.HasPushouts C) (_ : Nontrivial C)
      (_ : Nontrivial (Arrow C)) (f g : Arrow C) (φ : f ⟶ g),
      ¬ (Arrow.leftFunc : Arrow C ⥤ C).IsCocartesian φ.left φ := by
  let e : Empty ⟶ Bool := TypeCat.ofHom Empty.elim
  let φ : Arrow.mk (𝟙 (Empty : Type 0)) ⟶ Arrow.mk e := Arrow.homMk (𝟙 Empty) e rfl
  refine ⟨Type 0, inferInstance, inferInstance, nontrivial_type0, nontrivial_arrow_type0,
    _, _, φ, fun h ↦ ?_⟩
  rw [Arrow.isCocartesian_leftFunc_iff_isPushout] at h
  exact Empty.elim ((h.desc (𝟙 Empty) (𝟙 Empty) rfl) true)

/-- Positive nontrivial witness for `Arrow.rightFunc`-cocartesian morphisms in `Fin 2`. -/
theorem Arrow.exists_nontrivial_isCocartesian_rightFunc :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Arrow C))
      (f g : Arrow C) (φ : f ⟶ g),
      ¬ IsIso φ.right ∧ (Arrow.rightFunc : Arrow C ⥤ C).IsCocartesian φ.right φ := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let φ : Arrow.mk (𝟙 (0 : Fin 2)) ⟶ Arrow.mk u :=
    Arrow.homMk (𝟙 (0 : Fin 2)) u (Subsingleton.elim _ _)
  have hleft : IsIso φ.left := inferInstanceAs (IsIso (𝟙 (0 : Fin 2)))
  refine ⟨Fin 2, inferInstance, nontrivial_fin2, nontrivial_arrow_fin2, _, _, φ,
    fun hiso ↦ fin2_not_one_le_zero (@inv (Fin 2) _ _ _ φ.right hiso),
    (Arrow.isCocartesian_rightFunc_iff_isIso_left φ).mpr hleft⟩

/-- Negative nontrivial witness for `Arrow.rightFunc`-cocartesian morphisms in `Fin 2`. -/
theorem Arrow.exists_nontrivial_not_isCocartesian_rightFunc :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : Nontrivial (Arrow C))
      (f g : Arrow C) (φ : f ⟶ g),
      ¬ (Arrow.rightFunc : Arrow C ⥤ C).IsCocartesian φ.right φ := by
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let φ : Arrow.mk u ⟶ Arrow.mk (𝟙 (1 : Fin 2)) :=
    Arrow.homMk u (𝟙 (1 : Fin 2)) (Subsingleton.elim _ _)
  refine ⟨Fin 2, inferInstance, nontrivial_fin2, nontrivial_arrow_fin2, _, _, φ, fun h ↦ ?_⟩
  have hiso : IsIso φ.left := (Arrow.isCocartesian_rightFunc_iff_isIso_left φ).mp h
  exact fin2_not_one_le_zero (@inv (Fin 2) _ _ _ φ.left hiso)

/-- Positive nontrivial witness for `Over.forget`: over `Bool` in `Type 0`, `Over.forget Bool` is
a discrete fibration on a nontrivial category with a non-injective object assignment. -/
theorem Over.exists_nontrivial_isDiscreteFibration_forget :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C) (S : C)
      (_ : Nontrivial (Over S)),
      ¬ Function.Injective (Over.forget S).obj ∧ (Over.forget S).IsDiscreteFibration := by
  let f₁ : (Bool : Type 0) ⟶ Bool := TypeCat.ofHom (fun x : Bool ↦ x)
  let f₂ : (Bool : Type 0) ⟶ Bool := TypeCat.ofHom (fun _ : Bool ↦ true)
  have hne : Over.mk f₁ ≠ Over.mk f₂ := over_mk_ne_of_ne fun h ↦
    Bool.false_ne_true (congrArg (fun k : (Bool : Type 0) ⟶ Bool ↦ k false) h)
  exact ⟨Type 0, inferInstance, nontrivial_type0, Bool, ⟨Over.mk f₁, Over.mk f₂, hne⟩,
    ⟨fun hinj ↦ hne (hinj rfl), inferInstance⟩⟩

/-- Positive nontrivial witness for `Under.forget`: under `Bool` in `Type 0`, `Under.forget Bool`
is a discrete opfibration on a nontrivial category with a non-injective object assignment. -/
theorem Under.exists_nontrivial_isDiscreteOpfibration_forget :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Nontrivial C) (S : C)
      (_ : Nontrivial (Under S)),
      ¬ Function.Injective (Under.forget S).obj ∧ (Under.forget S).IsDiscreteOpfibration := by
  let f₁ : (Bool : Type 0) ⟶ Bool := TypeCat.ofHom (fun x : Bool ↦ x)
  let f₂ : (Bool : Type 0) ⟶ Bool := TypeCat.ofHom (fun _ : Bool ↦ true)
  have hne : Under.mk f₁ ≠ Under.mk f₂ := under_mk_ne_of_ne fun h ↦
    Bool.false_ne_true (congrArg (fun k : (Bool : Type 0) ⟶ Bool ↦ k false) h)
  exact ⟨Type 0, inferInstance, nontrivial_type0, Bool, ⟨Under.mk f₁, Under.mk f₂, hne⟩,
    ⟨fun hinj ↦ hne (hinj rfl), inferInstance⟩⟩

/-- Positive and negative nontrivial witnesses for
`CoGrothendieck.isStronglyCartesian_iff_isIso_fiber`. -/
theorem Pseudofunctor.CoGrothendieck.exists_nontrivial_isStronglyCartesian_and_not :
    ∃ (𝒮 : Type) (_ : SmallCategory 𝒮) (_ : Nontrivial 𝒮)
      (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) (X Y : ∫ᶜ F) (φ ψ : X ⟶ Y),
      (forget F).IsStronglyCartesian φ.base φ ∧ ¬ (forget F).IsCartesian ψ.base ψ := by
  let F : LocallyDiscrete (Fin 2)ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
    { obj := fun _ ↦ Cat.of (Type 0)
      map := fun _ ↦ 𝟙 (Cat.of (Type 0))
      map₂ := fun η ↦ eqToHom (by obtain rfl := obj_ext_of_isDiscrete η; rfl)
      map₂_id := fun _ ↦ by simp
      map₂_comp := fun _ _ ↦ by simp
      mapId := fun _ ↦ Iso.refl _
      mapComp := fun _ _ ↦ Iso.refl _
      map₂_whisker_left := fun _ _ _ η ↦ by obtain rfl := obj_ext_of_isDiscrete η; simp
      map₂_whisker_right := fun η _ ↦ by obtain rfl := obj_ext_of_isDiscrete η; simp
      map₂_associator := fun _ _ _ ↦ by ext x; simp
      map₂_left_unitor := fun _ ↦ by ext x; simp
      map₂_right_unitor := fun _ ↦ by ext x; simp }
  let u : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (Nat.zero_le 1)
  let X : ∫ᶜ F := ⟨(0 : Fin 2), Bool⟩
  let Y : ∫ᶜ F := ⟨(1 : Fin 2), Bool⟩
  let φ : X ⟶ Y := ⟨u, 𝟙 (Bool : Type 0)⟩
  let ψ : X ⟶ Y := ⟨u, TypeCat.ofHom (fun _ : Bool ↦ true)⟩
  have hφiso : IsIso φ.fiber := inferInstanceAs (IsIso (𝟙 (Bool : Type 0)))
  refine ⟨Fin 2, inferInstance, nontrivial_fin2, F, X, Y, φ, ψ,
    (isStronglyCartesian_iff_isIso_fiber φ).mpr hφiso, fun h ↦ ?_⟩
  have hiso : IsIso ψ.fiber := (isCartesian_iff_isIso_fiber ψ).mp h
  have hinv_hom : (@inv _ _ _ _ ψ.fiber hiso ≫ ψ.fiber : Bool ⟶ Bool) = 𝟙 (Bool : Type 0) :=
    @IsIso.inv_hom_id _ _ _ _ ψ.fiber hiso
  have hinv := congrArg (fun f : Bool ⟶ Bool ↦ f false) hinv_hom
  have hid := congrArg (fun f : Bool ⟶ Bool ↦ f true) hinv_hom
  have hsame : ((@inv _ _ _ _ ψ.fiber hiso ≫ ψ.fiber : Bool ⟶ Bool)) false =
      ((@inv _ _ _ _ ψ.fiber hiso ≫ ψ.fiber : Bool ⟶ Bool)) true := rfl
  exact Bool.false_ne_true (hinv.symm.trans (hsame.trans hid))

end Witnesses

end CategoryTheory
