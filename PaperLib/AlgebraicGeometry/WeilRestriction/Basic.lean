module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.NatIso

/-!
# Scheme-Theoretic Weil Restriction: Functor, Universal Property, and Limits

Given a morphism of schemes `g : S' ⟶ S` and an `S'`-scheme `X'`, the Weil restriction of `X'`
along `g` represents the contravariant functor `(Over S)ᵒᵖ ⥤ Type u` sending an `S`-scheme `T` to
`Hom_{S'}(T ×_S S', X')`. This module defines the Weil restriction presheaf, its representability
predicates, the chosen representing scheme `weilRestriction g X'` together with its universal
adjunction, counit, functoriality, fiber-product preservation, base-change compatibility, and the
affine test criterion for natural isomorphisms into `weilRestrictionPresheaf g X'`.

## Main declarations

* `AlgebraicGeometry.weilRestrictionPresheaf`, `AlgebraicGeometry.weilRestrictionPresheafMap`
* `AlgebraicGeometry.IsWeilRestriction`, `AlgebraicGeometry.HasWeilRestriction`,
  `AlgebraicGeometry.weilRestriction`
* `AlgebraicGeometry.weilRestrictionOverHomEquiv`, `AlgebraicGeometry.weilRestrictionHomEquiv`,
  `AlgebraicGeometry.weilRestrictionCounit`, `AlgebraicGeometry.weilRestrictionLift`,
  `AlgebraicGeometry.weilRestriction_hom_ext`
* `AlgebraicGeometry.weilRestrictionMap`, `AlgebraicGeometry.weilRestrictionCongrIso`,
  `AlgebraicGeometry.weilRestrictionIdIso`,
  `AlgebraicGeometry.weilRestrictionPullbackIso`, `AlgebraicGeometry.weilRestrictionBaseChangeIso`,
  `AlgebraicGeometry.weilRestrictionPrecompOfIsPullback`,
  `AlgebraicGeometry.weilRestrictionPrecomp`,
  `AlgebraicGeometry.weilRestrictionBasePullbackMap`,
  `AlgebraicGeometry.weilRestrictionSectionProj`,
  `AlgebraicGeometry.isIso_to_weilRestrictionPresheaf_of_isAffine`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {S' S : Scheme.{u}} (g : S' ⟶ S)

/-! ### 1. Weil Restriction Presheaf, Representability, and Universal Property -/

/-- **Weil restriction presheaf.** Given `g : S' ⟶ S` and an `S'`-scheme `X'`, this is the
contravariant functor `(Over S)ᵒᵖ ⥤ Type u` sending `T : Over S` to
`Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S'`, i.e. `S'`-morphisms `pullback T.hom g ⟶ X'`. -/
@[expose]
def weilRestrictionPresheaf (X' : Scheme.{u}) [X'.Over S'] : (Over S)ᵒᵖ ⥤ Type u :=
  (Over.pullback g).op ⋙ yoneda.obj (X'.asOver S')

/-- Definitional unfolding of `weilRestrictionPresheaf`. -/
theorem weilRestrictionPresheaf_def (X' : Scheme.{u}) [X'.Over S'] :
    weilRestrictionPresheaf g X' = (Over.pullback g).op ⋙ yoneda.obj (X'.asOver S') := by rfl

@[simp, grind =]
theorem weilRestrictionPresheaf_obj (X' : Scheme.{u}) [X'.Over S'] (T : Over S) :
    (weilRestrictionPresheaf g X').obj (op T) = (Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S') :=
  by rfl

@[simp, grind =]
theorem weilRestrictionPresheaf_map (X' : Scheme.{u}) [X'.Over S'] {T₁ T₂ : Over S}
    (h : T₁ ⟶ T₂) (φ : Over.mk (pullback.snd T₂.hom g) ⟶ X'.asOver S') :
    (weilRestrictionPresheaf g X').map h.op φ = (Over.pullback g).map h ≫ φ := by rfl

/-- **Covariant functoriality of `weilRestrictionPresheaf`.** -/
@[expose]
def weilRestrictionPresheafMap {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] :
    weilRestrictionPresheaf g X₁' ⟶ weilRestrictionPresheaf g X₂' :=
  Functor.whiskerLeft (Over.pullback g).op (yoneda.map (f'.asOver S'))

/-- Definitional unfolding of `weilRestrictionPresheafMap`. -/
theorem weilRestrictionPresheafMap_def {X₁' X₂' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S'] (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] :
    weilRestrictionPresheafMap g f' =
      Functor.whiskerLeft (Over.pullback g).op (yoneda.map (f'.asOver S')) := by rfl

@[simp, grind =]
theorem weilRestrictionPresheafMap_app {X₁' X₂' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S'] (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S']
    (T : Over S) (φ : Over.mk (pullback.snd T.hom g) ⟶ X₁'.asOver S') :
    (weilRestrictionPresheafMap g f').app (op T) φ = φ ≫ f'.asOver S' := by rfl

@[simp, grind =]
theorem weilRestrictionPresheafMap_id (X' : Scheme.{u}) [X'.Over S'] :
    weilRestrictionPresheafMap g (𝟙 X') = 𝟙 (weilRestrictionPresheaf g X') := by
  ext _ φ; exact Category.comp_id φ

@[simp, reassoc, grind =]
theorem weilRestrictionPresheafMap_comp {X₁' X₂' X₃' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S'] [Scheme.Over X₃' S']
    (f₁' : X₁' ⟶ X₂') (f₂' : X₂' ⟶ X₃') [Scheme.Hom.IsOver f₁' S'] [Scheme.Hom.IsOver f₂' S'] :
    weilRestrictionPresheafMap g (f₁' ≫ f₂') =
      weilRestrictionPresheafMap g f₁' ≫ weilRestrictionPresheafMap g f₂' := by
  ext _ φ; exact (Category.assoc φ (f₁'.asOver S') (f₂'.asOver S')).symm

/-- **Representability of the Weil restriction.** An `S`-scheme `X` is a Weil restriction of `X'`
along `g : S' ⟶ S` if `X.asOver S` represents `weilRestrictionPresheaf g X'`. -/
def IsWeilRestriction (X' : Scheme.{u}) [X'.Over S'] (X : Scheme.{u}) [X.Over S] : Prop :=
  Nonempty (yoneda.obj (X.asOver S) ≅ weilRestrictionPresheaf g X')

/-- Definitional unfolding of `IsWeilRestriction`. -/
theorem isWeilRestriction_def (X' : Scheme.{u}) [X'.Over S'] (X : Scheme.{u}) [X.Over S] :
    IsWeilRestriction g X' X ↔
      Nonempty (yoneda.obj (X.asOver S) ≅ weilRestrictionPresheaf g X') := Iff.rfl

/-- Characterization of `IsWeilRestriction` via `Functor.RepresentableBy`. -/
theorem isWeilRestriction_iff_representableBy (X' : Scheme.{u}) [X'.Over S']
    (X : Scheme.{u}) [X.Over S] :
    IsWeilRestriction g X' X ↔
      Nonempty ((weilRestrictionPresheaf g X').RepresentableBy (X.asOver S)) :=
  Functor.representableByEquiv.symm.nonempty_congr

/-- **Existence of the Weil restriction.** Predicate asserting that `weilRestrictionPresheaf g X'`
is representable by an `S`-scheme. -/
class HasWeilRestriction (X' : Scheme.{u}) [X'.Over S'] : Prop where
  exists_isWeilRestriction : ∃ (X : Scheme.{u}) (_ : X.Over S), IsWeilRestriction g X' X

/-- Unfolding equivalence for `HasWeilRestriction`. -/
theorem hasWeilRestriction_iff (X' : Scheme.{u}) [X'.Over S'] :
    HasWeilRestriction g X' ↔ ∃ (X : Scheme.{u}) (_ : X.Over S), IsWeilRestriction g X' X :=
  ⟨fun h ↦ h.exists_isWeilRestriction, fun h ↦ ⟨h⟩⟩

/-- Any explicit `IsWeilRestriction g X' X` witness yields `HasWeilRestriction g X'`. -/
theorem IsWeilRestriction.hasWeilRestriction {g : S' ⟶ S} {X' X : Scheme.{u}}
    [X'.Over S'] [X.Over S] (h : IsWeilRestriction g X' X) : HasWeilRestriction g X' :=
  ⟨⟨X, inferInstance, h⟩⟩

/-- `HasWeilRestriction g X'` holds iff `weilRestrictionPresheaf g X'` is representable. -/
theorem hasWeilRestriction_iff_isRepresentable (X' : Scheme.{u}) [X'.Over S'] :
    HasWeilRestriction g X' ↔ (weilRestrictionPresheaf g X').IsRepresentable := by
  refine ⟨fun ⟨X, _, ⟨e⟩⟩ ↦ ⟨X.asOver S, ⟨Functor.representableByEquiv.symm e⟩⟩, fun ⟨Y, ⟨r⟩⟩ ↦ ?_⟩
  let _ : Y.left.CanonicallyOver S := { hom := Y.hom }
  exact ⟨Y.left, inferInstance,
    ⟨Functor.representableByEquiv (r.ofIsoObj (Over.isoMk (Iso.refl _) (Category.id_comp _)))⟩⟩

/-- **Chosen Weil restriction scheme.** -/
@[expose]
def weilRestriction (X' : Scheme.{u}) [X'.Over S'] [h : HasWeilRestriction g X'] : Scheme.{u} :=
  h.exists_isWeilRestriction.choose

/-- Canonical `S`-scheme structure on `weilRestriction g X'`. -/
instance instCanonicallyOverWeilRestriction (X' : Scheme.{u}) [X'.Over S']
    [h : HasWeilRestriction g X'] : (weilRestriction g X').CanonicallyOver S where
  hom := h.exists_isWeilRestriction.choose_spec.choose.hom

/-- Chosen natural isomorphism `yoneda.obj ((weilRestriction g X').asOver S) ≅
weilRestrictionPresheaf g X'`. -/
def weilRestrictionIso (X' : Scheme.{u}) [X'.Over S'] [h : HasWeilRestriction g X'] :
    yoneda.obj ((weilRestriction g X').asOver S) ≅ weilRestrictionPresheaf g X' := by
  let X₀ := h.exists_isWeilRestriction.choose
  let _ : X₀.Over S := h.exists_isWeilRestriction.choose_spec.choose
  let e : (weilRestriction g X').asOver S ≅ X₀.asOver S :=
    Over.isoMk (Iso.refl (weilRestriction g X')) (Category.id_comp _)
  exact yoneda.mapIso e ≪≫ h.exists_isWeilRestriction.choose_spec.choose_spec.some

/-- Chosen `Functor.RepresentableBy` witness for `weilRestriction g X'`. -/
def weilRestrictionRepresentableBy (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    (weilRestrictionPresheaf g X').RepresentableBy ((weilRestriction g X').asOver S) :=
  Functor.representableByEquiv.symm (weilRestrictionIso g X')

/-- The chosen scheme `weilRestriction g X'` satisfies `IsWeilRestriction g X'`. -/
theorem isWeilRestriction_weilRestriction (X' : Scheme.{u}) [X'.Over S']
    [HasWeilRestriction g X'] : IsWeilRestriction g X' (weilRestriction g X') :=
  ⟨weilRestrictionIso g X'⟩

/-- **Universal adjunction equivalence in `Over S`.** -/
def weilRestrictionOverHomEquiv (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X']
    (T : Over S) :
    (T ⟶ (weilRestriction g X').asOver S) ≃
      (Over.mk (pullback.snd T.hom g) ⟶ X'.asOver S') :=
  (weilRestrictionRepresentableBy g X').homEquiv

/-- Definitional unfolding of `weilRestrictionOverHomEquiv`. -/
theorem weilRestrictionOverHomEquiv_def (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X']
    (T : Over S) :
    weilRestrictionOverHomEquiv g X' T = (weilRestrictionRepresentableBy g X').homEquiv := by rfl

/-- Naturality of `weilRestrictionOverHomEquiv` with respect to `h : T₁ ⟶ T₂` in `Over S`. -/
theorem weilRestrictionOverHomEquiv_comp {X' : Scheme.{u}} [X'.Over S'] [HasWeilRestriction g X']
    {T₁ T₂ : Over S} (h : T₁ ⟶ T₂) (f : T₂ ⟶ (weilRestriction g X').asOver S) :
    weilRestrictionOverHomEquiv g X' T₁ (h ≫ f) =
      (Over.pullback g).map h ≫ weilRestrictionOverHomEquiv g X' T₂ f :=
  (weilRestrictionRepresentableBy g X').homEquiv_comp h f

/-- Naturality of `(weilRestrictionOverHomEquiv g X' _).symm` with respect to `h : T₁ ⟶ T₂`. -/
theorem comp_weilRestrictionOverHomEquiv_symm {X' : Scheme.{u}} [X'.Over S']
    [HasWeilRestriction g X'] {T₁ T₂ : Over S} (h : T₁ ⟶ T₂)
    (φ : Over.mk (pullback.snd T₂.hom g) ⟶ X'.asOver S') :
    h ≫ (weilRestrictionOverHomEquiv g X' T₂).symm φ =
      (weilRestrictionOverHomEquiv g X' T₁).symm ((Over.pullback g).map h ≫ φ) :=
  (weilRestrictionRepresentableBy g X').comp_homEquiv_symm φ h

/-- **Universal counit of the Weil restriction.** -/
def weilRestrictionCounit (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    pullback (weilRestriction g X' ↘ S) g ⟶ X' :=
  (weilRestrictionOverHomEquiv g X' ((weilRestriction g X').asOver S) (𝟙 _)).left

/-- Definitional unfolding of `weilRestrictionCounit`. -/
theorem weilRestrictionCounit_def (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    weilRestrictionCounit g X' =
      (weilRestrictionOverHomEquiv g X' ((weilRestriction g X').asOver S) (𝟙 _)).left := by rfl

/-- `weilRestrictionCounit g X'` is an `S'`-morphism. -/
instance instIsOverWeilRestrictionCounit (X' : Scheme.{u}) [X'.Over S']
    [HasWeilRestriction g X'] : (weilRestrictionCounit g X').IsOver S' :=
  ⟨Over.w (weilRestrictionOverHomEquiv g X' ((weilRestriction g X').asOver S) (𝟙 _))⟩

@[simp, grind =]
theorem weilRestrictionOverHomEquiv_id (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    weilRestrictionOverHomEquiv g X' ((weilRestriction g X').asOver S) (𝟙 _) =
      (weilRestrictionCounit g X').asOver S' := Over.OverMorphism.ext rfl

@[simp]
theorem weilRestrictionIso_hom_app (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X']
    (T : Over S) (u : T ⟶ (weilRestriction g X').asOver S) :
    (weilRestrictionIso g X').hom.app (op T) u = weilRestrictionOverHomEquiv g X' T u := by
  rfl

/-- Canonical section of `weilRestrictionPresheaf g X'` over `(weilRestriction g X').asOver S`. -/
def weilRestrictionCounitSection (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    (weilRestrictionPresheaf g X').obj (op ((weilRestriction g X').asOver S)) :=
  weilRestrictionOverHomEquiv g X' ((weilRestriction g X').asOver S) (𝟙 _)

@[simp]
theorem weilRestrictionCounitSection_left (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    (weilRestrictionCounitSection g X').left = weilRestrictionCounit g X' := by
  rfl

@[simp]
theorem weilRestrictionPresheaf_map_counitSection (X' : Scheme.{u}) [X'.Over S']
    [HasWeilRestriction g X'] {T : Over S} (u : T ⟶ (weilRestriction g X').asOver S) :
    (weilRestrictionPresheaf g X').map u.op (weilRestrictionCounitSection g X') =
      weilRestrictionOverHomEquiv g X' T u := by
  have h := weilRestrictionOverHomEquiv_comp g u (𝟙 ((weilRestriction g X').asOver S))
  rw [Category.comp_id] at h
  exact h.symm

@[simp, grind =]
theorem weilRestrictionOverHomEquiv_apply_left (X' : Scheme.{u}) [X'.Over S']
    [HasWeilRestriction g X'] (T : Over S) (f : T ⟶ (weilRestriction g X').asOver S) :
    (weilRestrictionOverHomEquiv g X' T f).left =
      pullback.map T.hom g (weilRestriction g X' ↘ S) g
        (f.left : T.left ⟶ weilRestriction g X') (𝟙 S') (𝟙 S)
        ((Category.comp_id T.hom).trans (Over.w f : (f.left : T.left ⟶ _) ≫ _ = _).symm)
        (by simp) ≫ weilRestrictionCounit g X' := by
  refine (congrArg CommaMorphism.left
    ((weilRestrictionRepresentableBy g X').homEquiv_eq f)).trans ?_
  refine congrArg (· ≫ weilRestrictionCounit g X') (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _ :
      ((Over.pullback g).map f).left ≫ pullback.fst ((weilRestriction g X').asOver S).hom g = _
      ).trans (pullback.lift_fst _ _ _).symm
  · exact (pullback.lift_snd _ _ _ :
      ((Over.pullback g).map f).left ≫ pullback.snd ((weilRestriction g X').asOver S).hom g = _
      ).trans ((Category.comp_id _).symm.trans (pullback.lift_snd _ _ _).symm)

/-- **Universal adjunction equivalence for `S`-schemes.** -/
def weilRestrictionHomEquiv (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X']
    (T : Scheme.{u}) [T.Over S] :
    {f : T ⟶ weilRestriction g X' // f.IsOver S} ≃
      {f' : pullback (T ↘ S) g ⟶ X' // f'.IsOver S'} :=
  (Equiv.mk (fun f : {f : T ⟶ weilRestriction g X' // f.IsOver S} ↦
      @Scheme.Hom.asOver _ _ f.1 S _ _ f.2)
    (fun u ↦ ⟨u.left, ⟨Over.w u⟩⟩) (fun _ ↦ rfl) (fun _ ↦ Over.OverMorphism.ext rfl)).trans <|
    (weilRestrictionOverHomEquiv g X' (T.asOver S)).trans
      (Equiv.mk (fun u ↦ ⟨u.left, ⟨Over.w u⟩⟩)
        (fun f' : {f' : pullback (T ↘ S) g ⟶ X' // f'.IsOver S'} ↦
          @Scheme.Hom.asOver _ _ f'.1 S' _ _ f'.2)
        (fun _ ↦ Over.OverMorphism.ext rfl) (fun _ ↦ rfl))

@[simp, grind =]
theorem weilRestrictionHomEquiv_apply_coe {X' : Scheme.{u}} [X'.Over S']
    [HasWeilRestriction g X'] {T : Scheme.{u}} [T.Over S]
    (f : {f : T ⟶ weilRestriction g X' // f.IsOver S}) :
    (weilRestrictionHomEquiv g X' T f).1 =
      pullback.map (T ↘ S) g (weilRestriction g X' ↘ S) g f.1 (𝟙 S') (𝟙 S)
        (by simp [f.2.1]) (by simp) ≫ weilRestrictionCounit g X' :=
  weilRestrictionOverHomEquiv_apply_left g X' (T.asOver S) (@Scheme.Hom.asOver _ _ f.1 S _ _ f.2)

/-- **Universal lift into the Weil restriction.** -/
def weilRestrictionLift {X' T : Scheme.{u}} [X'.Over S'] [T.Over S] [HasWeilRestriction g X']
    (f' : pullback (T ↘ S) g ⟶ X') [hf' : f'.IsOver S'] : T ⟶ weilRestriction g X' :=
  ((weilRestrictionHomEquiv g X' T).symm ⟨f', hf'⟩).1

/-- Definitional unfolding of `weilRestrictionLift`. -/
theorem weilRestrictionLift_def {X' T : Scheme.{u}} [X'.Over S'] [T.Over S]
    [HasWeilRestriction g X'] (f' : pullback (T ↘ S) g ⟶ X') [hf' : f'.IsOver S'] :
    weilRestrictionLift g f' = ((weilRestrictionHomEquiv g X' T).symm ⟨f', hf'⟩).1 := by rfl

/-- `weilRestrictionLift g f'` is an `S`-morphism. -/
instance instIsOverWeilRestrictionLift {X' T : Scheme.{u}} [X'.Over S'] [T.Over S]
    [HasWeilRestriction g X'] (f' : pullback (T ↘ S) g ⟶ X') [hf' : f'.IsOver S'] :
    (weilRestrictionLift g f').IsOver S :=
  ((weilRestrictionHomEquiv g X' T).symm ⟨f', hf'⟩).2

@[simp, reassoc, grind =]
theorem pullback_map_weilRestrictionLift_counit {X' T : Scheme.{u}} [X'.Over S'] [T.Over S]
    [HasWeilRestriction g X'] (f' : pullback (T ↘ S) g ⟶ X') [hf' : f'.IsOver S'] :
    pullback.map (T ↘ S) g (weilRestriction g X' ↘ S) g (weilRestrictionLift g f') (𝟙 S') (𝟙 S)
      (by simp) (by simp) ≫ weilRestrictionCounit g X' = f' := by
  have happ := congrArg Subtype.val ((weilRestrictionHomEquiv g X' T).apply_symm_apply ⟨f', hf'⟩)
  rwa [weilRestrictionHomEquiv_apply_coe] at happ

/-- **Extensionality of `S`-morphisms into `weilRestriction g X'`.** -/
theorem weilRestriction_hom_ext {X' T : Scheme.{u}} [X'.Over S'] [T.Over S]
    [HasWeilRestriction g X'] {f₁ f₂ : T ⟶ weilRestriction g X'}
    [hf₁ : Scheme.Hom.IsOver f₁ S] [hf₂ : Scheme.Hom.IsOver f₂ S]
    (h : pullback.map (T ↘ S) g (weilRestriction g X' ↘ S) g f₁ (𝟙 S') (𝟙 S)
          (by simp) (by simp) ≫ weilRestrictionCounit g X' =
        pullback.map (T ↘ S) g (weilRestriction g X' ↘ S) g f₂ (𝟙 S') (𝟙 S)
          (by simp) (by simp) ≫ weilRestrictionCounit g X') :
    f₁ = f₂ :=
  congrArg Subtype.val <| (weilRestrictionHomEquiv g X' T).injective <| Subtype.ext <|
    (weilRestrictionHomEquiv_apply_coe g (f := ⟨f₁, hf₁⟩)).trans <|
      h.trans (weilRestrictionHomEquiv_apply_coe g (f := ⟨f₂, hf₂⟩)).symm

/-- Any `S`-scheme `X` with a `RepresentableBy` witness is canonically isomorphic over `S` to
`weilRestriction g X'`. -/
def IsWeilRestriction.isoWeilRestriction {X' X : Scheme.{u}} [X'.Over S'] [X.Over S]
    [HasWeilRestriction g X'] (r : (weilRestrictionPresheaf g X').RepresentableBy (X.asOver S)) :
    X.asOver S ≅ (weilRestriction g X').asOver S :=
  r.uniqueUpToIso (weilRestrictionRepresentableBy g X')

/-! ### 2. Functoriality, Terminal Object, and Fiber Products -/

/-- **Functoriality of the Weil restriction.** -/
def weilRestrictionMap {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] :
    weilRestriction g X₁' ⟶ weilRestriction g X₂' :=
  weilRestrictionLift g (weilRestrictionCounit g X₁' ≫ f')

/-- Definitional unfolding of `weilRestrictionMap`. -/
theorem weilRestrictionMap_def {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] :
    weilRestrictionMap g f' = weilRestrictionLift g (weilRestrictionCounit g X₁' ≫ f') := by rfl

/-- `weilRestrictionMap g f'` is an `S`-morphism. -/
instance instIsOverWeilRestrictionMap {X₁' X₂' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] : (weilRestrictionMap g f').IsOver S :=
  instIsOverWeilRestrictionLift g (weilRestrictionCounit g X₁' ≫ f')

@[simp, reassoc, grind =]
theorem pullback_map_weilRestrictionMap_counit {X₁' X₂' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] :
    pullback.map (weilRestriction g X₁' ↘ S) g (weilRestriction g X₂' ↘ S) g
      (weilRestrictionMap g f') (𝟙 S') (𝟙 S) (by simp) (by simp) ≫
        weilRestrictionCounit g X₂' = weilRestrictionCounit g X₁' ≫ f' :=
  pullback_map_weilRestrictionLift_counit g (weilRestrictionCounit g X₁' ≫ f')

@[simp, grind =]
theorem weilRestrictionOverHomEquiv_comp_map {X₁' X₂' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    (f' : X₁' ⟶ X₂') [Scheme.Hom.IsOver f' S'] {T : Over S}
    (u : T ⟶ (weilRestriction g X₁').asOver S) :
    weilRestrictionOverHomEquiv g X₂' T (u ≫ (weilRestrictionMap g f').asOver S) =
      weilRestrictionOverHomEquiv g X₁' T u ≫ f'.asOver S' := by
  apply Over.OverMorphism.ext
  let uL : T.left ⟶ weilRestriction g X₁' := u.left
  have hu : uL ≫ (weilRestriction g X₁' ↘ S) = T.hom := Over.w u
  simp only [weilRestrictionOverHomEquiv_apply_left, OverClass.asOverHom_left, Over.comp_left]
  have hm : pullback.map T.hom g (weilRestriction g X₂' ↘ S) g
      (uL ≫ weilRestrictionMap g f') (𝟙 S') (𝟙 S)
      (by rw [Category.assoc, comp_over (weilRestrictionMap g f') S, hu]; simp) (by simp) =
      pullback.map T.hom g (weilRestriction g X₁' ↘ S) g uL (𝟙 S') (𝟙 S)
        (by rw [hu]; simp) (by simp) ≫
      pullback.map (weilRestriction g X₁' ↘ S) g (weilRestriction g X₂' ↘ S) g
        (weilRestrictionMap g f') (𝟙 S') (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  change pullback.map T.hom g (weilRestriction g X₂' ↘ S) g (uL ≫ weilRestrictionMap g f')
      (𝟙 S') (𝟙 S) _ _ ≫ weilRestrictionCounit g X₂' =
    (pullback.map T.hom g (weilRestriction g X₁' ↘ S) g uL (𝟙 S') (𝟙 S) _ _ ≫
      weilRestrictionCounit g X₁') ≫ f'
  rw [hm, Category.assoc, pullback_map_weilRestrictionMap_counit, Category.assoc]

@[simp, grind =]
theorem weilRestrictionMap_id (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    weilRestrictionMap g (𝟙 X') = 𝟙 (weilRestriction g X') := by
  apply weilRestriction_hom_ext
  have hm : pullback.map (weilRestriction g X' ↘ S) g (weilRestriction g X' ↘ S) g
      (𝟙 (weilRestriction g X')) (𝟙 S') (𝟙 S) (by simp) (by simp) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  simp [hm]

@[simp, reassoc, grind =]
theorem weilRestrictionMap_comp {X₁' X₂' X₃' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S'] [Scheme.Over X₃' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂'] [HasWeilRestriction g X₃']
    (f₁' : X₁' ⟶ X₂') (f₂' : X₂' ⟶ X₃')
    [Scheme.Hom.IsOver f₁' S'] [Scheme.Hom.IsOver f₂' S'] :
    weilRestrictionMap g (f₁' ≫ f₂') =
      weilRestrictionMap g f₁' ≫ weilRestrictionMap g f₂' := by
  apply weilRestriction_hom_ext
  have hm : pullback.map (weilRestriction g X₁' ↘ S) g (weilRestriction g X₃' ↘ S) g
      (weilRestrictionMap g f₁' ≫ weilRestrictionMap g f₂') (𝟙 S') (𝟙 S) (by simp) (by simp) =
      pullback.map (weilRestriction g X₁' ↘ S) g (weilRestriction g X₂' ↘ S) g
        (weilRestrictionMap g f₁') (𝟙 S') (𝟙 S) (by simp) (by simp) ≫
      pullback.map (weilRestriction g X₂' ↘ S) g (weilRestriction g X₃' ↘ S) g
        (weilRestrictionMap g f₂') (𝟙 S') (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [pullback_map_weilRestrictionMap_counit, hm, Category.assoc,
    pullback_map_weilRestrictionMap_counit, pullback_map_weilRestrictionMap_counit_assoc]

private theorem weilRestrictionMap_congr {X₁' X₂' : Scheme.{u}}
    [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    {f₁' f₂' : X₁' ⟶ X₂'} [Scheme.Hom.IsOver f₁' S'] [Scheme.Hom.IsOver f₂' S']
    (h : f₁' = f₂') : weilRestrictionMap g f₁' = weilRestrictionMap g f₂' := by subst h; rfl

/-- **Isomorphism transport for `weilRestriction`.** -/
def weilRestrictionCongrIso {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S'] [Scheme.Over X₂' S']
    [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    (e' : X₁' ≅ X₂') [Scheme.Hom.IsOver e'.hom S'] :
    weilRestriction g X₁' ≅ weilRestriction g X₂' := by
  have _ : e'.inv.IsOver S' := ⟨by rw [Iso.inv_comp_eq, ← comp_over e'.hom S']⟩
  exact
    { hom := weilRestrictionMap g e'.hom
      inv := weilRestrictionMap g e'.inv
      hom_inv_id := (weilRestrictionMap_comp g e'.hom e'.inv).symm.trans
        ((weilRestrictionMap_congr g e'.hom_inv_id).trans (weilRestrictionMap_id g X₁'))
      inv_hom_id := (weilRestrictionMap_comp g e'.inv e'.hom).symm.trans
        ((weilRestrictionMap_congr g e'.inv_hom_id).trans (weilRestrictionMap_id g X₂')) }

/-- **Terminal-source representability.** `S` represents `weilRestrictionPresheaf g S'`. -/
def representableBySelf :
    (weilRestrictionPresheaf g S').RepresentableBy (S.asOver S) where
  homEquiv {T} :=
    { toFun := fun _ ↦ Over.homMk (pullback.snd T.hom g) (Category.comp_id _)
      invFun := fun _ ↦ Over.homMk T.hom (Category.comp_id _)
      left_inv := fun f ↦ Over.OverMorphism.ext
        ((Category.comp_id (f.left : T.left ⟶ S)).symm.trans (Over.w f)).symm
      right_inv := fun φ ↦ Over.OverMorphism.ext
        ((Category.comp_id (φ.left : pullback T.hom g ⟶ S')).symm.trans (Over.w φ)).symm }
  homEquiv_comp := fun f _ ↦ Over.OverMorphism.ext
    (show pullback.snd _ g = ((Over.pullback g).map f).left ≫ pullback.snd _ g by simp)

/-- `S` is a Weil restriction of `S'` along `g : S' ⟶ S`. -/
theorem isWeilRestriction_self : IsWeilRestriction g S' S :=
  (isWeilRestriction_iff_representableBy g S' S).2 ⟨representableBySelf g⟩

/-- The base `S'` always admits a Weil restriction along `g : S' ⟶ S`. -/
instance hasWeilRestriction_self : HasWeilRestriction g S' :=
  (isWeilRestriction_self g).hasWeilRestriction

/-- `weilRestriction g S'` is canonically isomorphic to `S`. -/
def weilRestrictionSelfIso : weilRestriction g S' ≅ S :=
  ((Over.forget S).mapIso
    ((representableBySelf g).uniqueUpToIso (weilRestrictionRepresentableBy g S'))).symm

/-- The structure morphism `weilRestriction g S' ↘ S` is an isomorphism. -/
instance isIso_weilRestriction_self_over : IsIso (weilRestriction g S' ↘ S) := by
  have hw : (weilRestrictionSelfIso g).hom ≫ 𝟙 S = (weilRestriction g S' ↘ S) :=
    Over.w ((representableBySelf g).uniqueUpToIso (weilRestrictionRepresentableBy g S')).inv
  rw [Category.comp_id] at hw; rw [← hw]; infer_instance

/-- **Identity-base representability.** -/
def representableByOfId (X : Scheme.{u}) [X.Over S] :
    (weilRestrictionPresheaf (𝟙 S) X).RepresentableBy (X.asOver S) where
  homEquiv {T} :=
    { toFun := fun f ↦
        let fL : T.left ⟶ X := f.left
        Over.homMk (pullback.fst T.hom (𝟙 S) ≫ fL) (by
          have hf : fL ≫ (X ↘ S) = T.hom := Over.w f
          change (pullback.fst T.hom (𝟙 S) ≫ fL) ≫ (X ↘ S) = pullback.snd T.hom (𝟙 S)
          rw [Category.assoc, hf, pullback.condition, Category.comp_id])
      invFun := fun φ ↦
        let φL : pullback T.hom (𝟙 S) ⟶ X := φ.left
        Over.homMk (pullback.lift (𝟙 T.left) T.hom (by simp) ≫ φL) (by
          have hφ : φL ≫ (X ↘ S) = pullback.snd T.hom (𝟙 S) := Over.w φ
          change (pullback.lift (𝟙 T.left) T.hom _ ≫ φL) ≫ (X ↘ S) = T.hom
          rw [Category.assoc, hφ, pullback.lift_snd])
      left_inv := fun _ ↦ Over.OverMorphism.ext (by
        change (pullback.lift (𝟙 T.left) T.hom _ ≫ pullback.fst T.hom (𝟙 S)) ≫ _ = _; simp)
      right_inv := fun φ ↦ Over.OverMorphism.ext (by
        let φL : pullback T.hom (𝟙 S) ⟶ X := φ.left
        have hEq : pullback.fst T.hom (𝟙 S) ≫ pullback.lift (𝟙 T.left) T.hom (by simp) = 𝟙 _ :=
          pullback.hom_ext (by simp) (by
            rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.condition,
              Category.comp_id])
        change pullback.fst T.hom (𝟙 S) ≫ pullback.lift (𝟙 T.left) T.hom _ ≫ φL = φL
        rw [← Category.assoc, hEq, Category.id_comp]) }
  homEquiv_comp := fun {T₁ T₂} h f ↦ Over.OverMorphism.ext (by
    let fL : T₂.left ⟶ X := f.left
    change pullback.fst T₁.hom (𝟙 S) ≫ (h.left ≫ fL) =
      ((Over.pullback (𝟙 S)).map h).left ≫ pullback.fst T₂.hom (𝟙 S) ≫ fL
    rw [← Category.assoc, ← Category.assoc]; congr 1; simp)

/-- Every `S`-scheme `X` is its own Weil restriction along `𝟙 S`. -/
theorem isWeilRestriction_id (X : Scheme.{u}) [X.Over S] : IsWeilRestriction (𝟙 S) X X :=
  (isWeilRestriction_iff_representableBy (𝟙 S) X X).2 ⟨representableByOfId X⟩

/-- Every `S`-scheme `X` admits a Weil restriction along `𝟙 S`. -/
instance hasWeilRestriction_id (X : Scheme.{u}) [X.Over S] : HasWeilRestriction (𝟙 S) X :=
  (isWeilRestriction_id X).hasWeilRestriction

section PullbackPreservation

variable {X₁' X₂' Z' : Scheme.{u}}
  [Scheme.Over X₁' S'] [Scheme.Over X₂' S'] [Scheme.Over Z' S']
  (p₁' : X₁' ⟶ Z') (p₂' : X₂' ⟶ Z')
  [Scheme.Hom.IsOver p₁' S'] [Scheme.Hom.IsOver p₂' S']
  [Scheme.Over (pullback p₁' p₂') S'] [Scheme.Hom.IsOver (pullback.fst p₁' p₂') S']

private def pullbackSourceEquiv [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] (T : Over S) :
    (T ⟶ Over.mk (pullback.fst (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') ≫
        (weilRestriction g X₁' ↘ S))) ≃
      {q : (T ⟶ (weilRestriction g X₁').asOver S) × (T ⟶ (weilRestriction g X₂').asOver S) //
        q.1 ≫ (weilRestrictionMap g p₁').asOver S =
          q.2 ≫ (weilRestrictionMap g p₂').asOver S} where
  toFun u :=
    let m₁ := weilRestrictionMap g p₁'; let m₂ := weilRestrictionMap g p₂'
    let uL : T.left ⟶ pullback m₁ m₂ := u.left
    have hu : uL ≫ pullback.fst m₁ m₂ ≫ (weilRestriction g X₁' ↘ S) = T.hom := Over.w u
    ⟨(Over.homMk (uL ≫ pullback.fst m₁ m₂)
        (show (uL ≫ pullback.fst m₁ m₂) ≫ (weilRestriction g X₁' ↘ S) = T.hom by
          rwa [Category.assoc]),
      Over.homMk (uL ≫ pullback.snd m₁ m₂)
        (show (uL ≫ pullback.snd m₁ m₂) ≫ (weilRestriction g X₂' ↘ S) = T.hom by
          have hcond : pullback.snd m₁ m₂ ≫ m₂ = pullback.fst m₁ m₂ ≫ m₁ := pullback.condition.symm
          rw [Category.assoc, ← comp_over m₂ S, reassoc_of% hcond, comp_over m₁ S, hu])),
      Over.OverMorphism.ext (show (uL ≫ pullback.fst m₁ m₂) ≫ m₁ = (uL ≫ pullback.snd m₁ m₂) ≫ m₂
        by rw [Category.assoc, Category.assoc, pullback.condition])⟩
  invFun q :=
    let m₁ := weilRestrictionMap g p₁'; let m₂ := weilRestrictionMap g p₂'
    let v₁ : T.left ⟶ weilRestriction g X₁' := q.1.1.left
    let v₂ : T.left ⟶ weilRestriction g X₂' := q.1.2.left
    have hv₁ : v₁ ≫ (weilRestriction g X₁' ↘ S) = T.hom := Over.w q.1.1
    have hcomm : v₁ ≫ m₁ = v₂ ≫ m₂ := congrArg CommaMorphism.left q.2
    Over.homMk (pullback.lift v₁ v₂ hcomm)
      (show pullback.lift v₁ v₂ hcomm ≫ pullback.fst m₁ m₂ ≫ (weilRestriction g X₁' ↘ S) = T.hom by
        rw [pullback.lift_fst_assoc, hv₁])
  left_inv u := Over.OverMorphism.ext <| by
    let uL : T.left ⟶ pullback (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') := u.left
    exact pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  right_inv _ := Subtype.ext <| Prod.ext
    (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
    (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

private def pullbackPairEquiv [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] (T : Over S) :
    {q : (T ⟶ (weilRestriction g X₁').asOver S) × (T ⟶ (weilRestriction g X₂').asOver S) //
        q.1 ≫ (weilRestrictionMap g p₁').asOver S =
          q.2 ≫ (weilRestrictionMap g p₂').asOver S} ≃
      {r : (Over.mk (pullback.snd T.hom g) ⟶ X₁'.asOver S') ×
          (Over.mk (pullback.snd T.hom g) ⟶ X₂'.asOver S') //
        r.1 ≫ p₁'.asOver S' = r.2 ≫ p₂'.asOver S'} where
  toFun q :=
    ⟨(weilRestrictionOverHomEquiv g X₁' T q.1.1, weilRestrictionOverHomEquiv g X₂' T q.1.2), by
      have hZ := congrArg (weilRestrictionOverHomEquiv g Z' T) q.2
      rwa [weilRestrictionOverHomEquiv_comp_map, weilRestrictionOverHomEquiv_comp_map] at hZ⟩
  invFun r :=
    ⟨((weilRestrictionOverHomEquiv g X₁' T).symm r.1.1,
      (weilRestrictionOverHomEquiv g X₂' T).symm r.1.2), by
      apply (weilRestrictionOverHomEquiv g Z' T).injective
      rw [weilRestrictionOverHomEquiv_comp_map, weilRestrictionOverHomEquiv_comp_map,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, r.2]⟩
  left_inv q := Subtype.ext <| Prod.ext
    ((weilRestrictionOverHomEquiv g X₁' T).symm_apply_apply q.1.1)
    ((weilRestrictionOverHomEquiv g X₂' T).symm_apply_apply q.1.2)
  right_inv r := Subtype.ext <| Prod.ext
    ((weilRestrictionOverHomEquiv g X₁' T).apply_symm_apply r.1.1)
    ((weilRestrictionOverHomEquiv g X₂' T).apply_symm_apply r.1.2)

private def pullbackTargetEquiv (T : Over S) :
    {r : (Over.mk (pullback.snd T.hom g) ⟶ X₁'.asOver S') ×
        (Over.mk (pullback.snd T.hom g) ⟶ X₂'.asOver S') //
      r.1 ≫ p₁'.asOver S' = r.2 ≫ p₂'.asOver S'} ≃
      (Over.mk (pullback.snd T.hom g) ⟶ (pullback p₁' p₂').asOver S') where
  toFun r :=
    let w₁ : pullback T.hom g ⟶ X₁' := r.1.1.left
    let w₂ : pullback T.hom g ⟶ X₂' := r.1.2.left
    have hw₁ : w₁ ≫ (X₁' ↘ S') = pullback.snd T.hom g := Over.w r.1.1
    have hcomm : w₁ ≫ p₁' = w₂ ≫ p₂' := congrArg CommaMorphism.left r.2
    Over.homMk (pullback.lift w₁ w₂ hcomm)
      (show pullback.lift w₁ w₂ hcomm ≫ (pullback p₁' p₂' ↘ S') = pullback.snd T.hom g by
        rw [← comp_over (pullback.fst p₁' p₂') S', pullback.lift_fst_assoc, hw₁])
  invFun φ :=
    let φL : pullback T.hom g ⟶ pullback p₁' p₂' := φ.left
    have hφ : φL ≫ (pullback p₁' p₂' ↘ S') = pullback.snd T.hom g := Over.w φ
    ⟨(Over.homMk (φL ≫ pullback.fst p₁' p₂')
        (show (φL ≫ pullback.fst p₁' p₂') ≫ (X₁' ↘ S') = pullback.snd T.hom g by
          rw [Category.assoc, comp_over (pullback.fst p₁' p₂') S', hφ]),
      Over.homMk (φL ≫ pullback.snd p₁' p₂')
        (show (φL ≫ pullback.snd p₁' p₂') ≫ (X₂' ↘ S') = pullback.snd T.hom g by
          have hcond : pullback.snd p₁' p₂' ≫ p₂' = pullback.fst p₁' p₂' ≫ p₁' :=
            pullback.condition.symm
          rw [Category.assoc, ← comp_over p₂' S', reassoc_of% hcond, comp_over p₁' S',
            comp_over (pullback.fst p₁' p₂') S', hφ])),
      Over.OverMorphism.ext
        (show (φL ≫ pullback.fst p₁' p₂') ≫ p₁' = (φL ≫ pullback.snd p₁' p₂') ≫ p₂' by
          rw [Category.assoc, Category.assoc, pullback.condition])⟩
  left_inv _ := Subtype.ext <| Prod.ext
    (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
    (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  right_inv φ := Over.OverMorphism.ext <| by
    let φL : pullback T.hom g ⟶ pullback p₁' p₂' := φ.left
    exact pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

private theorem pullbackTargetEquiv_left_fst (T : Over S)
    (r : {r : (Over.mk (pullback.snd T.hom g) ⟶ X₁'.asOver S') ×
        (Over.mk (pullback.snd T.hom g) ⟶ X₂'.asOver S') //
      r.1 ≫ p₁'.asOver S' = r.2 ≫ p₂'.asOver S'}) :
    (pullbackTargetEquiv g p₁' p₂' T r).left ≫ pullback.fst p₁' p₂' = r.1.1.left :=
  pullback.lift_fst _ _ _

private theorem pullbackTargetEquiv_left_snd (T : Over S)
    (r : {r : (Over.mk (pullback.snd T.hom g) ⟶ X₁'.asOver S') ×
        (Over.mk (pullback.snd T.hom g) ⟶ X₂'.asOver S') //
      r.1 ≫ p₁'.asOver S' = r.2 ≫ p₂'.asOver S'}) :
    (pullbackTargetEquiv g p₁' p₂' T r).left ≫ pullback.snd p₁' p₂' = r.1.2.left :=
  pullback.lift_snd _ _ _

/-- **Fiber-product representability for Weil restrictions.** -/
def representableByPullback [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] :
    (weilRestrictionPresheaf g (pullback p₁' p₂')).RepresentableBy
      (Over.mk (pullback.fst (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') ≫
        (weilRestriction g X₁' ↘ S))) where
  homEquiv {T} :=
    (pullbackSourceEquiv g p₁' p₂' T).trans <|
      (pullbackPairEquiv g p₁' p₂' T).trans (pullbackTargetEquiv g p₁' p₂' T)
  homEquiv_comp := fun {T₁ T₂} h u ↦ by
    let q₂ := pullbackSourceEquiv g p₁' p₂' T₂ u
    let q₁ := pullbackSourceEquiv g p₁' p₂' T₁ (h ≫ u)
    have hq₁ : q₁.1.1 = h ≫ q₂.1.1 := Over.OverMorphism.ext (Category.assoc _ _ _)
    have hq₂ : q₁.1.2 = h ≫ q₂.1.2 := Over.OverMorphism.ext (Category.assoc _ _ _)
    apply (pullbackTargetEquiv g p₁' p₂' T₁).symm.injective
    refine ((pullbackTargetEquiv g p₁' p₂' T₁).symm_apply_apply
      (pullbackPairEquiv g p₁' p₂' T₁ q₁)).trans (Subtype.ext (Prod.ext ?_ ?_))
    · refine (congrArg (weilRestrictionOverHomEquiv g X₁' T₁) hq₁).trans
        ((weilRestrictionOverHomEquiv_comp g h q₂.1.1).trans (Over.OverMorphism.ext ?_))
      exact ((Category.assoc _ _ _).trans
        (congrArg (((Over.pullback g).map h).left ≫ ·) (pullback.lift_fst _ _ _))).symm
    · refine (congrArg (weilRestrictionOverHomEquiv g X₂' T₁) hq₂).trans
        ((weilRestrictionOverHomEquiv_comp g h q₂.1.2).trans (Over.OverMorphism.ext ?_))
      exact ((Category.assoc _ _ _).trans
        (congrArg (((Over.pullback g).map h).left ≫ ·) (pullback.lift_snd _ _ _))).symm

/-- **Existence of Weil restrictions of fiber products.** -/
theorem hasWeilRestriction_pullback [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] : HasWeilRestriction g (pullback p₁' p₂') :=
  (hasWeilRestriction_iff_isRepresentable g (pullback p₁' p₂')).2
    ⟨_, ⟨representableByPullback g p₁' p₂'⟩⟩

/-- **Preservation of fiber products by `weilRestriction`.** -/
def weilRestrictionPullbackIso [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] [HasWeilRestriction g (pullback p₁' p₂')] :
    weilRestriction g (pullback p₁' p₂') ≅
      pullback (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') :=
  ((Over.forget S).mapIso ((representableByPullback g p₁' p₂').uniqueUpToIso
    (weilRestrictionRepresentableBy g (pullback p₁' p₂')))).symm

instance instIsOverWeilRestrictionPullbackIsoHomFst [HasWeilRestriction g X₁']
    [HasWeilRestriction g X₂'] [HasWeilRestriction g Z']
    [HasWeilRestriction g (pullback p₁' p₂')] :
    ((weilRestrictionPullbackIso g p₁' p₂').hom ≫
      pullback.fst (weilRestrictionMap g p₁') (weilRestrictionMap g p₂')).IsOver S := by
  have hw : (weilRestrictionPullbackIso g p₁' p₂').hom ≫
      (pullback.fst (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') ≫
        (weilRestriction g X₁' ↘ S)) = (weilRestriction g (pullback p₁' p₂') ↘ S) :=
    Over.w ((representableByPullback g p₁' p₂').uniqueUpToIso
      (weilRestrictionRepresentableBy g (pullback p₁' p₂'))).inv
  exact ⟨by rwa [← Category.assoc] at hw⟩

instance instIsOverWeilRestrictionPullbackIsoHomSnd [HasWeilRestriction g X₁']
    [HasWeilRestriction g X₂'] [HasWeilRestriction g Z']
    [HasWeilRestriction g (pullback p₁' p₂')] :
    ((weilRestrictionPullbackIso g p₁' p₂').hom ≫
      pullback.snd (weilRestrictionMap g p₁') (weilRestrictionMap g p₂')).IsOver S := by
  have hcond : pullback.snd (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') ≫
      weilRestrictionMap g p₂' =
      pullback.fst (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') ≫
        weilRestrictionMap g p₁' := pullback.condition.symm
  exact ⟨by
    rw [Category.assoc, ← comp_over (weilRestrictionMap g p₂') S, reassoc_of% hcond,
      comp_over (weilRestrictionMap g p₁') S, ← Category.assoc, comp_over _ S]⟩

@[simp, reassoc]
theorem weilRestrictionPullbackIso_hom_fst [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] [HasWeilRestriction g (pullback p₁' p₂')] :
    (weilRestrictionPullbackIso g p₁' p₂').hom ≫
        pullback.fst (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') =
      weilRestrictionMap g (pullback.fst p₁' p₂') := by
  let r := representableByPullback g p₁' p₂'
  let rW := weilRestrictionRepresentableBy g (pullback p₁' p₂')
  let TW := (weilRestriction g (pullback p₁' p₂')).asOver S
  let q := pullbackSourceEquiv g p₁' p₂' TW (r.uniqueUpToIso rW).inv
  have he := r.homEquiv.apply_symm_apply (rW.homEquiv (𝟙 TW))
  apply weilRestriction_hom_ext; rw [pullback_map_weilRestrictionMap_counit]
  exact (weilRestrictionOverHomEquiv_apply_left g X₁' TW q.1.1).symm.trans
    ((pullbackTargetEquiv_left_fst g p₁' p₂' TW _).symm.trans
      congr(($(congrArg CommaMorphism.left he)) ≫ pullback.fst p₁' p₂'))

@[simp, reassoc]
theorem weilRestrictionPullbackIso_hom_snd [HasWeilRestriction g X₁'] [HasWeilRestriction g X₂']
    [HasWeilRestriction g Z'] [HasWeilRestriction g (pullback p₁' p₂')]
    [(pullback.snd p₁' p₂').IsOver S'] :
    (weilRestrictionPullbackIso g p₁' p₂').hom ≫
        pullback.snd (weilRestrictionMap g p₁') (weilRestrictionMap g p₂') =
      weilRestrictionMap g (pullback.snd p₁' p₂') := by
  let r := representableByPullback g p₁' p₂'
  let rW := weilRestrictionRepresentableBy g (pullback p₁' p₂')
  let TW := (weilRestriction g (pullback p₁' p₂')).asOver S
  let q := pullbackSourceEquiv g p₁' p₂' TW (r.uniqueUpToIso rW).inv
  have he := r.homEquiv.apply_symm_apply (rW.homEquiv (𝟙 TW))
  apply weilRestriction_hom_ext; rw [pullback_map_weilRestrictionMap_counit]
  exact (weilRestrictionOverHomEquiv_apply_left g X₂' TW q.1.2).symm.trans
    ((pullbackTargetEquiv_left_snd g p₁' p₂' TW _).symm.trans
      congr(($(congrArg CommaMorphism.left he)) ≫ pullback.snd p₁' p₂'))

end PullbackPreservation

/-! ### 3. Commutation with Base Change -/

section BaseChange

variable {S₁ : Scheme.{u}} (h : S₁ ⟶ S)

private def overMkToAsOverEquiv {B A Z : Scheme.{u}} [Z.Over B] (a : A ⟶ B) :
    (Over.mk a ⟶ Z.asOver B) ≃ {f : A ⟶ Z // f ≫ (Z ↘ B) = a} where
  toFun u := ⟨u.left, Over.w u⟩
  invFun f := Over.homMk f.1 f.2
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

private def pullbackBaseChangeObjIso (T₁ : Over S₁) :
    pullback T₁.hom (pullback.snd g h) ≅ pullback (T₁.hom ≫ h) g :=
  pullbackSymmetry T₁.hom (pullback.snd g h) ≪≫
    pullbackLeftPullbackSndIso g h T₁.hom ≪≫
    pullbackSymmetry g (T₁.hom ≫ h)

@[reassoc (attr := simp)]
private theorem pullbackBaseChangeObjIso_hom_fst (T₁ : Over S₁) :
    (pullbackBaseChangeObjIso g h T₁).hom ≫ pullback.fst (T₁.hom ≫ h) g =
      pullback.fst T₁.hom (pullback.snd g h) := by
  simp [pullbackBaseChangeObjIso]

@[reassoc (attr := simp)]
private theorem pullbackBaseChangeObjIso_hom_snd (T₁ : Over S₁) :
    (pullbackBaseChangeObjIso g h T₁).hom ≫ pullback.snd (T₁.hom ≫ h) g =
      pullback.snd T₁.hom (pullback.snd g h) ≫ pullback.fst g h := by
  simp [pullbackBaseChangeObjIso]

@[reassoc (attr := simp)]
private theorem pullbackBaseChangeObjIso_inv_fst (T₁ : Over S₁) :
    (pullbackBaseChangeObjIso g h T₁).inv ≫ pullback.fst T₁.hom (pullback.snd g h) =
      pullback.fst (T₁.hom ≫ h) g := by
  rw [Iso.inv_comp_eq, pullbackBaseChangeObjIso_hom_fst]

@[reassoc (attr := simp)]
private theorem pullbackBaseChangeObjIso_inv_snd (T₁ : Over S₁) :
    (pullbackBaseChangeObjIso g h T₁).inv ≫ pullback.snd T₁.hom (pullback.snd g h) =
      pullback.lift (pullback.snd (T₁.hom ≫ h) g) (pullback.fst (T₁.hom ≫ h) g ≫ T₁.hom)
        (by rw [Category.assoc, ← pullback.condition]) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, Iso.inv_comp_eq, pullbackBaseChangeObjIso_hom_snd]
  · rw [pullback.lift_snd, Category.assoc, ← pullback.condition,
      pullbackBaseChangeObjIso_inv_fst_assoc]

private def baseChangeSectionToFun (X' : Scheme.{u}) [X'.Over S'] (T₁ : Over S₁)
    (ψ : {f : pullback T₁.hom (pullback.snd g h) ⟶ pullback (X' ↘ S') (pullback.fst g h) //
      f ≫ (pullback (X' ↘ S') (pullback.fst g h) ↘ pullback g h) =
        pullback.snd T₁.hom (pullback.snd g h)}) :
    {f : pullback (T₁.hom ≫ h) g ⟶ X' // f ≫ (X' ↘ S') = pullback.snd (T₁.hom ≫ h) g} :=
  ⟨(pullbackBaseChangeObjIso g h T₁).inv ≫ ψ.1 ≫ pullback.fst (X' ↘ S') (pullback.fst g h), by
    have hw : ψ.1 ≫ pullback.snd (X' ↘ S') (pullback.fst g h) =
        pullback.snd T₁.hom (pullback.snd g h) := ψ.2
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc ψ.1, hw,
      pullbackBaseChangeObjIso_inv_snd_assoc, pullback.lift_fst]⟩

private def baseChangeSectionInvFun (X' : Scheme.{u}) [X'.Over S'] (T₁ : Over S₁)
    (φ : {f : pullback (T₁.hom ≫ h) g ⟶ X' // f ≫ (X' ↘ S') = pullback.snd (T₁.hom ≫ h) g}) :
    {f : pullback T₁.hom (pullback.snd g h) ⟶ pullback (X' ↘ S') (pullback.fst g h) //
      f ≫ (pullback (X' ↘ S') (pullback.fst g h) ↘ pullback g h) =
        pullback.snd T₁.hom (pullback.snd g h)} :=
  ⟨pullback.lift ((pullbackBaseChangeObjIso g h T₁).hom ≫ φ.1)
      (pullback.snd T₁.hom (pullback.snd g h))
      (by rw [Category.assoc, φ.2, pullbackBaseChangeObjIso_hom_snd]),
    pullback.lift_snd _ _ _⟩

/-- Equivalence of `pullback g h`-sections on `pullback T₁.hom (pullback.snd g h)` with
`S'`-morphisms `pullback (T₁.hom ≫ h) g ⟶ X'`. -/
def baseChangeSectionEquiv (X' : Scheme.{u}) [X'.Over S'] (T₁ : Over S₁) :
    (Over.mk (pullback.snd T₁.hom (pullback.snd g h)) ⟶
        (pullback (X' ↘ S') (pullback.fst g h)).asOver (pullback g h)) ≃
      (Over.mk (pullback.snd (T₁.hom ≫ h) g) ⟶ X'.asOver S') :=
  (overMkToAsOverEquiv (pullback.snd T₁.hom (pullback.snd g h))).trans <|
    (Equiv.mk (baseChangeSectionToFun g h X' T₁) (baseChangeSectionInvFun g h X' T₁)
      (fun ψ ↦ Subtype.ext <| by
        have hw : ψ.1 ≫ pullback.snd (X' ↘ S') (pullback.fst g h) =
            pullback.snd T₁.hom (pullback.snd g h) := ψ.2
        exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans
          (Iso.hom_inv_id_assoc (pullbackBaseChangeObjIso g h T₁) _))
          ((pullback.lift_snd _ _ _).trans hw.symm))
      (fun φ ↦ Subtype.ext <| by
        change (pullbackBaseChangeObjIso g h T₁).inv ≫ pullback.lift _ _ _ ≫ _ = φ.1
        rw [pullback.lift_fst, Iso.inv_hom_id_assoc])).trans
    (overMkToAsOverEquiv (pullback.snd (T₁.hom ≫ h) g)).symm

/-- Naturality of `baseChangeSectionEquiv` in `T₁ : Over S₁`. -/
theorem baseChangeSectionEquiv_naturality (X' : Scheme.{u}) [X'.Over S'] {T₁ T₂ : Over S₁}
    (k : T₁ ⟶ T₂)
    (ψ : (weilRestrictionPresheaf (pullback.snd g h)
      (pullback (X' ↘ S') (pullback.fst g h))).obj (op T₂)) :
    baseChangeSectionEquiv g h X' T₁
        ((weilRestrictionPresheaf (pullback.snd g h)
          (pullback (X' ↘ S') (pullback.fst g h))).map k.op ψ) =
      (Over.pullback g).map
        (Over.homMk k.left (by dsimp; rw [← Category.assoc, Over.w k]) :
          Over.mk (T₁.hom ≫ h) ⟶ Over.mk (T₂.hom ≫ h)) ≫
        baseChangeSectionEquiv g h X' T₂ ψ := by
  let kS : Over.mk (T₁.hom ≫ h) ⟶ Over.mk (T₂.hom ≫ h) :=
    Over.homMk k.left (by dsimp; rw [← Category.assoc, Over.w k])
  apply Over.OverMorphism.ext
  have hpb :
      (pullbackBaseChangeObjIso g h T₁).inv ≫
          ((Over.pullback (pullback.snd g h)).map k).left =
        ((Over.pullback g).map kS).left ≫ (pullbackBaseChangeObjIso g h T₂).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext <;> simp [kS]
  let ψL : pullback T₂.hom (pullback.snd g h) ⟶ pullback (X' ↘ S') (pullback.fst g h) := ψ.left
  change (pullbackBaseChangeObjIso g h T₁).inv ≫
      (((Over.pullback (pullback.snd g h)).map k).left ≫ ψL) ≫
      pullback.fst (X' ↘ S') (pullback.fst g h) =
    ((Over.pullback g).map kS).left ≫ (pullbackBaseChangeObjIso g h T₂).inv ≫
      ψL ≫ pullback.fst (X' ↘ S') (pullback.fst g h)
  simp only [Category.assoc]
  rw [reassoc_of% hpb]

private def overPullbackTargetEquiv (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X']
    (T₁ : Over S₁) :
    (T₁ ⟶ (pullback (weilRestriction g X' ↘ S) h).asOver S₁) ≃
      (Over.mk (T₁.hom ≫ h) ⟶ (weilRestriction g X').asOver S) :=
  ({ toFun := fun u ↦
       let uL : T₁.left ⟶ pullback (weilRestriction g X' ↘ S) h := u.left
       have hw : uL ≫ pullback.snd (weilRestriction g X' ↘ S) h = T₁.hom := Over.w u
       ⟨uL ≫ pullback.fst (weilRestriction g X' ↘ S) h,
         by rw [Category.assoc, pullback.condition, ← Category.assoc, hw]⟩
     invFun := fun f ↦ Over.homMk (pullback.lift f.1 T₁.hom f.2) (pullback.lift_snd _ _ _)
     left_inv := fun u ↦ Over.OverMorphism.ext <| by
       let uL : T₁.left ⟶ pullback (weilRestriction g X' ↘ S) h := u.left
       have hw : uL ≫ pullback.snd (weilRestriction g X' ↘ S) h = T₁.hom := Over.w u
       exact pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans hw.symm)
     right_inv := fun f ↦ Subtype.ext (pullback.lift_fst _ _ _) } :
    (T₁ ⟶ (pullback (weilRestriction g X' ↘ S) h).asOver S₁) ≃
      {f : T₁.left ⟶ weilRestriction g X' //
        f ≫ (weilRestriction g X' ↘ S) = T₁.hom ≫ h}).trans
    (overMkToAsOverEquiv (T₁.hom ≫ h)).symm

/-- **Base-change representability.** If `X'` has Weil restriction `W` along `g : S' ⟶ S` and
`h : S₁ ⟶ S`, then `pullback (W ↘ S) h` represents the Weil restriction presheaf of
`pullback (X' ↘ S') (pullback.fst g h)` along `pullback.snd g h : pullback g h ⟶ S₁`. -/
def representableByBaseChange (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    (weilRestrictionPresheaf (pullback.snd g h)
      (pullback (X' ↘ S') (pullback.fst g h))).RepresentableBy
        ((pullback (weilRestriction g X' ↘ S) h).asOver S₁) where
  homEquiv {T₁} :=
    (overPullbackTargetEquiv g h X' T₁).trans <|
      (weilRestrictionOverHomEquiv g X' (Over.mk (T₁.hom ≫ h))).trans
        (baseChangeSectionEquiv g h X' T₁).symm
  homEquiv_comp := fun {T₁ T₂} k u ↦ Over.OverMorphism.ext <| by
    let kS : Over.mk (T₁.hom ≫ h) ⟶ Over.mk (T₂.hom ≫ h) :=
      Over.homMk k.left
        (by change k.left ≫ T₂.hom ≫ h = T₁.hom ≫ h; rw [← Category.assoc, Over.w k])
    have hkcomp : overPullbackTargetEquiv g h X' T₁ (k ≫ u) =
        kS ≫ overPullbackTargetEquiv g h X' T₂ u := Over.OverMorphism.ext (Category.assoc _ _ _)
    have hnat :
        (weilRestrictionOverHomEquiv g X' (Over.mk (T₁.hom ≫ h))
          (kS ≫ overPullbackTargetEquiv g h X' T₂ u)).left =
        ((Over.pullback g).map kS ≫
          weilRestrictionOverHomEquiv g X' (Over.mk (T₂.hom ≫ h))
            (overPullbackTargetEquiv g h X' T₂ u)).left :=
      congrArg Over.Hom.left
        (weilRestrictionOverHomEquiv_comp g kS (overPullbackTargetEquiv g h X' T₂ u))
    have hpb : (pullbackBaseChangeObjIso g h T₁).hom ≫ ((Over.pullback g).map kS).left =
        ((Over.pullback (pullback.snd g h)).map k).left ≫
          (pullbackBaseChangeObjIso g h T₂).hom := by apply pullback.hom_ext <;> simp [kS]
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
        (((Over.pullback (pullback.snd g h)).map k).left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      change (pullbackBaseChangeObjIso g h T₁).hom ≫
          (weilRestrictionOverHomEquiv g X' (Over.mk (T₁.hom ≫ h))
            (overPullbackTargetEquiv g h X' T₁ (k ≫ u))).left =
        ((Over.pullback (pullback.snd g h)).map k).left ≫
          (pullbackBaseChangeObjIso g h T₂).hom ≫
          (weilRestrictionOverHomEquiv g X' (Over.mk (T₂.hom ≫ h))
            (overPullbackTargetEquiv g h X' T₂ u)).left
      rw [hkcomp, hnat]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hpb).trans (Category.assoc _ _ _))
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ =
        (((Over.pullback (pullback.snd g h)).map k).left ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
      rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]; simp

/-- **Existence of Weil restrictions after arbitrary base change `h : S₁ ⟶ S`.** -/
theorem hasWeilRestriction_baseChange (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X'] :
    HasWeilRestriction (pullback.snd g h) (pullback (X' ↘ S') (pullback.fst g h)) :=
  ((isWeilRestriction_iff_representableBy (pullback.snd g h)
    (pullback (X' ↘ S') (pullback.fst g h)) (pullback (weilRestriction g X' ↘ S) h)).2
      ⟨representableByBaseChange g h X'⟩).hasWeilRestriction

/-- **Canonical base-change isomorphism for `weilRestriction`.** -/
def weilRestrictionBaseChangeIso (X' : Scheme.{u}) [X'.Over S'] [HasWeilRestriction g X']
    [HasWeilRestriction (pullback.snd g h) (pullback (X' ↘ S') (pullback.fst g h))] :
    weilRestriction (pullback.snd g h) (pullback (X' ↘ S') (pullback.fst g h)) ≅
      pullback (weilRestriction g X' ↘ S) h :=
  ((Over.forget S₁).mapIso ((representableByBaseChange g h X').uniqueUpToIso
    (weilRestrictionRepresentableBy (pullback.snd g h)
      (pullback (X' ↘ S') (pullback.fst g h))))).symm

@[simp, reassoc]
theorem weilRestrictionBaseChangeIso_hom_snd (X' : Scheme.{u}) [X'.Over S']
    [HasWeilRestriction g X']
    [HasWeilRestriction (pullback.snd g h) (pullback (X' ↘ S') (pullback.fst g h))] :
    (weilRestrictionBaseChangeIso g h X').hom ≫ pullback.snd (weilRestriction g X' ↘ S) h =
      (weilRestriction (pullback.snd g h) (pullback (X' ↘ S') (pullback.fst g h)) ↘ S₁) :=
  Over.w ((representableByBaseChange g h X').uniqueUpToIso
    (weilRestrictionRepresentableBy (pullback.snd g h)
      (pullback (X' ↘ S') (pullback.fst g h)))).inv

end BaseChange

/-! ### 4. Affine Test Criterion for Representability -/

/-- **Affine test criterion.** A natural transformation `η : yoneda.obj Y ⟶
weilRestrictionPresheaf g X'` in `(Over S)ᵒᵖ ⥤ Type u` is an isomorphism as soon as `η.app (op T)`
is bijective for every `T : Over S` with `IsAffine T.left`. -/
theorem isIso_to_weilRestrictionPresheaf_of_isAffine {Y : Over S} {X' : Scheme.{u}} [X'.Over S']
    (η : yoneda.obj Y ⟶ weilRestrictionPresheaf g X')
    (hAff : ∀ (T : Over S), IsAffine T.left → Function.Bijective (η.app (op T))) :
    IsIso η := by
  rw [NatTrans.isIso_iff_isIso_app]; intro ⟨T⟩; rw [isIso_iff_bijective]
  let 𝒰 := T.left.affineCover
  let Ti (i : 𝒰.I₀) : Over S := Over.mk (𝒰.f i ≫ T.hom)
  let ι (i : 𝒰.I₀) : Ti i ⟶ T := Over.homMk (𝒰.f i) rfl
  have hAffTi (i : 𝒰.I₀) : IsAffine (Ti i).left := inferInstanceAs (IsAffine (𝒰.X i))
  refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
  · apply Over.OverMorphism.ext; refine 𝒰.hom_ext _ _ fun i ↦ ?_
    have hi : ι i ≫ a = ι i ≫ b := (hAff (Ti i) (hAffTi i)).1 <|
      (NatTrans.naturality_apply η (ι i).op a).trans <|
        (congrArg ((weilRestrictionPresheaf g X').map (ι i).op) hab).trans
          (NatTrans.naturality_apply η (ι i).op b).symm
    exact congrArg CommaMorphism.left hi
  · choose a ha using fun i ↦ (hAff (Ti i) (hAffTi i)).2
      ((weilRestrictionPresheaf g X').map (ι i).op φ)
    have hcompat (i j : 𝒰.I₀) :
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ (a i).left =
          pullback.snd (𝒰.f i) (𝒰.f j) ≫ (a j).left := by
      let 𝒱 := (pullback (𝒰.f i) (𝒰.f j)).affineCover
      refine 𝒱.hom_ext _ _ fun k ↦ ?_
      let Tk : Over S := Over.mk (𝒱.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ T.hom)
      let p₁ : Tk ⟶ Ti i := Over.homMk (𝒱.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j))
        (by dsimp [Tk, Ti]; rw [Category.assoc])
      let p₂ : Tk ⟶ Ti j := Over.homMk (𝒱.f k ≫ pullback.snd (𝒰.f i) (𝒰.f j))
        (by dsimp [Tk, Ti]; rw [Category.assoc, pullback.condition_assoc])
      have hp : p₁ ≫ ι i = p₂ ≫ ι j := Over.OverMorphism.ext
        (show (𝒱.f k ≫ pullback.fst _ _) ≫ 𝒰.f i = (𝒱.f k ≫ pullback.snd _ _) ≫ 𝒰.f j by
          rw [Category.assoc, Category.assoc, pullback.condition])
      have hk : p₁ ≫ a i = p₂ ≫ a j := by
        apply (hAff Tk (inferInstanceAs (IsAffine (𝒱.X k)))).1
        have hnat₁ : η.app (op Tk) (p₁ ≫ a i) =
            (weilRestrictionPresheaf g X').map p₁.op (η.app (op (Ti i)) (a i)) :=
          NatTrans.naturality_apply η p₁.op (a i)
        have hnat₂ : η.app (op Tk) (p₂ ≫ a j) =
            (weilRestrictionPresheaf g X').map p₂.op (η.app (op (Ti j)) (a j)) :=
          NatTrans.naturality_apply η p₂.op (a j)
        rw [hnat₁, ha i, hnat₂, ha j]
        change ((Over.pullback g).map p₁ ≫ (Over.pullback g).map (ι i)) ≫ φ =
          ((Over.pullback g).map p₂ ≫ (Over.pullback g).map (ι j)) ≫ φ
        rw [← (Over.pullback g).map_comp, ← (Over.pullback g).map_comp, hp]
      simpa [p₁, p₂, Category.assoc] using congrArg CommaMorphism.left hk
    let aL : T.left ⟶ Y.left := 𝒰.glueMorphisms (fun i ↦ (a i).left) hcompat
    let aTot : T ⟶ Y := Over.homMk aL <| 𝒰.hom_ext _ _ fun i ↦ by
      rw [← Category.assoc, 𝒰.ι_glueMorphisms]; exact Over.w (a i)
    have haTot (i : 𝒰.I₀) : ι i ≫ aTot = a i :=
      Over.OverMorphism.ext (𝒰.ι_glueMorphisms (fun i ↦ (a i).left) hcompat i)
    refine ⟨aTot, Over.OverMorphism.ext ?_⟩
    refine (Scheme.Pullback.openCoverOfLeft 𝒰 T.hom g).hom_ext _ _ fun i ↦ ?_
    have hpull : (Scheme.Pullback.openCoverOfLeft 𝒰 T.hom g).f i =
        ((Over.pullback g).map (ι i)).left := by
      dsimp [Scheme.Pullback.openCoverOfLeft, ι]; apply pullback.hom_ext <;> simp [Ti]
    rw [hpull]
    have hnat : η.app (op (Ti i)) (ι i ≫ aTot) =
        (weilRestrictionPresheaf g X').map (ι i).op (η.app (op T) aTot) :=
      NatTrans.naturality_apply η (ι i).op aTot
    rw [haTot i, ha i] at hnat
    exact (congrArg CommaMorphism.left hnat).symm

/-! ### 5. Identity-Base Isomorphism and Contravariant Precomposition along Base Morphisms -/

section BasePrecomp

/-- **Identity-base isomorphism.** For any `S`-scheme `X`, `weilRestriction (𝟙 S) X` is canonically
isomorphic to `X` over `S`. -/
def weilRestrictionIdIso {S : Scheme.{u}} (X : Scheme.{u}) [X.Over S]
    [HasWeilRestriction (𝟙 S) X] :
    weilRestriction (𝟙 S) X ≅ X :=
  ((Over.forget S).mapIso
    ((@representableByOfId S X _).uniqueUpToIso (weilRestrictionRepresentableBy (𝟙 S) X))).symm

instance instIsOverWeilRestrictionIdIsoHom {S : Scheme.{u}} (X : Scheme.{u}) [X.Over S]
    [HasWeilRestriction (𝟙 S) X] :
    (weilRestrictionIdIso X (S := S)).hom.IsOver S :=
  ⟨Over.w ((@representableByOfId S X _).uniqueUpToIso
    (weilRestrictionRepresentableBy (𝟙 S) X)).inv⟩

instance instIsOverWeilRestrictionIdIsoInv {S : Scheme.{u}} (X : Scheme.{u}) [X.Over S]
    [HasWeilRestriction (𝟙 S) X] :
    (weilRestrictionIdIso X (S := S)).inv.IsOver S :=
  ⟨Over.w ((@representableByOfId S X _).uniqueUpToIso
    (weilRestrictionRepresentableBy (𝟙 S) X)).hom⟩

@[simp, reassoc]
theorem weilRestrictionIdIso_hom_counit {S : Scheme.{u}} (X : Scheme.{u}) [X.Over S]
    [HasWeilRestriction (𝟙 S) X] :
    pullback.fst (weilRestriction (𝟙 S) X ↘ S) (𝟙 S) ≫ (weilRestrictionIdIso X (S := S)).hom =
      weilRestrictionCounit (𝟙 S) X := by
  let r := @representableByOfId S X _
  let rW := weilRestrictionRepresentableBy (𝟙 S) X
  let TW := (weilRestriction (𝟙 S) X).asOver S
  exact congrArg CommaMorphism.left (r.homEquiv.apply_symm_apply (rW.homEquiv (𝟙 TW)))

@[simp, reassoc]
theorem weilRestrictionMap_id_base_comp_idIso_hom {S : Scheme.{u}} {X₁ X₂ : Scheme.{u}}
    [Scheme.Over X₁ S] [Scheme.Over X₂ S]
    [HasWeilRestriction (𝟙 S) X₁] [HasWeilRestriction (𝟙 S) X₂]
    (f : X₁ ⟶ X₂) [Scheme.Hom.IsOver f S] :
    weilRestrictionMap (𝟙 S) f ≫ (weilRestrictionIdIso X₂ (S := S)).hom =
      (weilRestrictionIdIso X₁ (S := S)).hom ≫ f := by
  have _ : IsIso (pullback.fst (weilRestriction (𝟙 S) X₁ ↘ S) (𝟙 S)) :=
    ⟨pullback.lift (𝟙 _) (weilRestriction (𝟙 S) X₁ ↘ S) (by simp),
      pullback.hom_ext (by simp)
        (by rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.condition,
          Category.comp_id]),
      by simp⟩
  rw [← cancel_epi (pullback.fst (weilRestriction (𝟙 S) X₁ ↘ S) (𝟙 S))]
  have hmap : pullback.fst (weilRestriction (𝟙 S) X₁ ↘ S) (𝟙 S) ≫ weilRestrictionMap (𝟙 S) f =
      pullback.map (weilRestriction (𝟙 S) X₁ ↘ S) (𝟙 S) (weilRestriction (𝟙 S) X₂ ↘ S) (𝟙 S)
        (weilRestrictionMap (𝟙 S) f) (𝟙 S) (𝟙 S) (by simp) (by simp) ≫
        pullback.fst (weilRestriction (𝟙 S) X₂ ↘ S) (𝟙 S) := by simp
  rw [reassoc_of% hmap, weilRestrictionIdIso_hom_counit, pullback_map_weilRestrictionMap_counit,
    ← Category.assoc, weilRestrictionIdIso_hom_counit]

private def precompPullbackLift {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₂ X₂'] {q : X₁' ⟶ X₂'}
    (hp : IsPullback q (X₁' ↘ S₁') (X₂' ↘ S₂') h) :
    pullback (weilRestriction g₂ X₂' ↘ S) g₁ ⟶ X₁' :=
  hp.lift
    (pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₂ X₂' ↘ S) g₂
      (𝟙 _) h (𝟙 S) (by simp) (by rw [Category.comp_id]; exact hh.symm) ≫
      weilRestrictionCounit g₂ X₂')
    (pullback.snd (weilRestriction g₂ X₂' ↘ S) g₁)
    (by
      rw [Category.assoc, comp_over (weilRestrictionCounit g₂ X₂') S₂']
      exact pullback.lift_snd _ _ _)

private instance instIsOverPrecompPullbackLift {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₂ X₂'] {q : X₁' ⟶ X₂'}
    (hp : IsPullback q (X₁' ↘ S₁') (X₂' ↘ S₂') h) :
    (precompPullbackLift g₁ g₂ h hh hp).IsOver S₁' :=
  ⟨hp.lift_snd _ _ _⟩

/-- **Contravariant functoriality of `weilRestriction` along an `S`-morphism of bases.**
Given `g₁ : S₁' ⟶ S`, `g₂ : S₂' ⟶ S`, `h : S₁' ⟶ S₂'` with `h ≫ g₂ = g₁`, and a pullback square
`hp : IsPullback q (X₁' ↘ S₁') (X₂' ↘ S₂') h`, this is the induced `S`-morphism
`weilRestriction g₂ X₂' ⟶ weilRestriction g₁ X₁'`. -/
def weilRestrictionPrecompOfIsPullback {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂']
    {q : X₁' ⟶ X₂'} (hp : IsPullback q (X₁' ↘ S₁') (X₂' ↘ S₂') h) :
    weilRestriction g₂ X₂' ⟶ weilRestriction g₁ X₁' :=
  weilRestrictionLift g₁ (precompPullbackLift g₁ g₂ h hh hp)

instance instIsOverWeilRestrictionPrecompOfIsPullback {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂']
    {q : X₁' ⟶ X₂'} (hp : IsPullback q (X₁' ↘ S₁') (X₂' ↘ S₂') h) :
    (weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hp).IsOver S :=
  instIsOverWeilRestrictionLift g₁ (precompPullbackLift g₁ g₂ h hh hp)

@[simp, reassoc]
theorem pullback_map_weilRestrictionPrecompOfIsPullback_counit_comp {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    {X₁' X₂' : Scheme.{u}} [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂']
    {q : X₁' ⟶ X₂'} (hp : IsPullback q (X₁' ↘ S₁') (X₂' ↘ S₂') h) :
    pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₁ X₁' ↘ S) g₁
        (weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hp) (𝟙 S₁') (𝟙 S) (by simp) (by simp) ≫
      weilRestrictionCounit g₁ X₁' ≫ q =
    pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₂ X₂' ↘ S) g₂
        (𝟙 _) h (𝟙 S) (by simp) (by rw [Category.comp_id]; exact hh.symm) ≫
      weilRestrictionCounit g₂ X₂' := by
  change (pullback.map _ g₁ _ g₁ (weilRestrictionLift g₁ (precompPullbackLift g₁ g₂ h hh hp))
      (𝟙 S₁') (𝟙 S) _ _ ≫ weilRestrictionCounit g₁ X₁') ≫ q = _
  rw [pullback_map_weilRestrictionLift_counit]; exact hp.lift_fst _ _ _

/-- Naturality of `weilRestrictionPrecompOfIsPullback` with respect to covariant morphisms. -/
@[reassoc]
theorem weilRestrictionMap_comp_weilRestrictionPrecompOfIsPullback {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    {X₁' X₂' Y₁' Y₂' : Scheme.{u}}
    [Scheme.Over X₁' S₁'] [Scheme.Over X₂' S₂'] [Scheme.Over Y₁' S₁'] [Scheme.Over Y₂' S₂']
    [HasWeilRestriction g₁ X₁'] [HasWeilRestriction g₂ X₂']
    [HasWeilRestriction g₁ Y₁'] [HasWeilRestriction g₂ Y₂']
    (f₁' : X₁' ⟶ Y₁') (f₂' : X₂' ⟶ Y₂')
    [Scheme.Hom.IsOver f₁' S₁'] [Scheme.Hom.IsOver f₂' S₂']
    {qX : X₁' ⟶ X₂'} {qY : Y₁' ⟶ Y₂'}
    (hpX : IsPullback qX (X₁' ↘ S₁') (X₂' ↘ S₂') h)
    (hpY : IsPullback qY (Y₁' ↘ S₁') (Y₂' ↘ S₂') h)
    (hcomm : f₁' ≫ qY = qX ≫ f₂') :
    weilRestrictionMap g₂ f₂' ≫ weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hpY =
      weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hpX ≫ weilRestrictionMap g₁ f₁' := by
  apply weilRestriction_hom_ext g₁; apply hpY.hom_ext
  · have hm₁ :
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₁ Y₁' ↘ S) g₁
          (weilRestrictionMap g₂ f₂' ≫ weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hpY)
          (𝟙 S₁') (𝟙 S) (by simp) (by simp) =
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₂ Y₂' ↘ S) g₁
          (weilRestrictionMap g₂ f₂') (𝟙 S₁') (𝟙 S) (by simp) (by simp) ≫
        pullback.map (weilRestriction g₂ Y₂' ↘ S) g₁ (weilRestriction g₁ Y₁' ↘ S) g₁
          (weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hpY) (𝟙 S₁') (𝟙 S)
          (by simp) (by simp) := by apply pullback.hom_ext <;> simp
    have hm₂ :
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₁ Y₁' ↘ S) g₁
          (weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hpX ≫ weilRestrictionMap g₁ f₁')
          (𝟙 S₁') (𝟙 S) (by simp) (by simp) =
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₁ X₁' ↘ S) g₁
          (weilRestrictionPrecompOfIsPullback g₁ g₂ h hh hpX) (𝟙 S₁') (𝟙 S) (by simp) (by simp) ≫
        pullback.map (weilRestriction g₁ X₁' ↘ S) g₁ (weilRestriction g₁ Y₁' ↘ S) g₁
          (weilRestrictionMap g₁ f₁') (𝟙 S₁') (𝟙 S) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    have hm₃ :
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₂ Y₂' ↘ S) g₁
          (weilRestrictionMap g₂ f₂') (𝟙 S₁') (𝟙 S) (by simp) (by simp) ≫
        pullback.map (weilRestriction g₂ Y₂' ↘ S) g₁ (weilRestriction g₂ Y₂' ↘ S) g₂
          (𝟙 _) h (𝟙 S) (by simp) (by rw [Category.comp_id]; exact hh.symm) =
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₁ (weilRestriction g₂ X₂' ↘ S) g₂
          (𝟙 _) h (𝟙 S) (by simp) (by rw [Category.comp_id]; exact hh.symm) ≫
        pullback.map (weilRestriction g₂ X₂' ↘ S) g₂ (weilRestriction g₂ Y₂' ↘ S) g₂
          (weilRestrictionMap g₂ f₂') (𝟙 S₂') (𝟙 S) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    rw [hm₁, Category.assoc, Category.assoc,
      pullback_map_weilRestrictionPrecompOfIsPullback_counit_comp, ← Category.assoc, hm₃,
      Category.assoc, pullback_map_weilRestrictionMap_counit, hm₂, Category.assoc, Category.assoc,
      reassoc_of% (pullback_map_weilRestrictionMap_counit g₁ f₁'), hcomm, ← Category.assoc,
      reassoc_of% (pullback_map_weilRestrictionPrecompOfIsPullback_counit_comp g₁ g₂ h hh hpX),
      Category.assoc]
  · rw [Category.assoc, comp_over (weilRestrictionCounit g₁ Y₁') S₁',
      Category.assoc, comp_over (weilRestrictionCounit g₁ Y₁') S₁']
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- **Contravariant precomposition of `weilRestriction` along `h : S₁' ⟶ S₂'` (`h ≫ g₂ = g₁`).** -/
def weilRestrictionPrecomp {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    (X₂' : Scheme.{u}) [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₂ X₂'] [HasWeilRestriction g₁ (pullback (X₂' ↘ S₂') h)] :
    weilRestriction g₂ X₂' ⟶ weilRestriction g₁ (pullback (X₂' ↘ S₂') h) :=
  weilRestrictionPrecompOfIsPullback g₁ g₂ h hh (IsPullback.of_hasPullback (X₂' ↘ S₂') h)

instance instIsOverWeilRestrictionPrecomp {S₁' S₂' S : Scheme.{u}}
    (g₁ : S₁' ⟶ S) (g₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂') (hh : h ≫ g₂ = g₁)
    (X₂' : Scheme.{u}) [Scheme.Over X₂' S₂']
    [HasWeilRestriction g₂ X₂'] [HasWeilRestriction g₁ (pullback (X₂' ↘ S₂') h)] :
    (weilRestrictionPrecomp g₁ g₂ h hh X₂').IsOver S :=
  instIsOverWeilRestrictionPrecompOfIsPullback g₁ g₂ h hh _

/-- **Jet/Greenberg transition morphism along `h : S₁' ⟶ S₂'` over `S`.**
Given two `S`-morphisms `p₁ : S₁' ⟶ S`, `p₂ : S₂' ⟶ S` with `h ≫ p₂ = p₁` (and Weil restriction
bases `g₁ : S₁' ⟶ S`, `g₂ : S₂' ⟶ S` with `h ≫ g₂ = g₁`), for any `S`-scheme `W` this gives the
canonical `S`-morphism
`weilRestriction g₂ (pullback (W ↘ S) p₂) ⟶ weilRestriction g₁ (pullback (W ↘ S) p₁)`. -/
def weilRestrictionBasePullbackMap {S₁' S₂' S : Scheme.{u}}
    (g₁ p₁ : S₁' ⟶ S) (g₂ p₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂')
    (hg : h ≫ g₂ = g₁) (hp : h ≫ p₂ = p₁)
    (W : Scheme.{u}) [W.Over S]
    [HasWeilRestriction g₁ (pullback (W ↘ S) p₁)]
    [HasWeilRestriction g₂ (pullback (W ↘ S) p₂)] :
    weilRestriction g₂ (pullback (W ↘ S) p₂) ⟶ weilRestriction g₁ (pullback (W ↘ S) p₁) :=
  weilRestrictionPrecompOfIsPullback g₁ g₂ h hg
    (q := pullback.map (W ↘ S) p₁ (W ↘ S) p₂ (𝟙 W) h (𝟙 S) (by simp)
      (by rw [Category.comp_id]; exact hp.symm))
    (by
      let q := pullback.map (W ↘ S) p₁ (W ↘ S) p₂ (𝟙 W) h (𝟙 S) (by simp)
        (by rw [Category.comp_id]; exact hp.symm)
      have hqf : q ≫ pullback.fst (W ↘ S) p₂ = pullback.fst (W ↘ S) p₁ := by
        dsimp [q]; rw [pullback.lift_fst, Category.comp_id]
      have hqs : q ≫ pullback.snd (W ↘ S) p₂ = pullback.snd (W ↘ S) p₁ ≫ h :=
        pullback.lift_snd _ _ _
      refine ⟨⟨hqs⟩, ⟨PullbackCone.IsLimit.mk _
        (fun c ↦
          have hc : c.fst ≫ pullback.snd (W ↘ S) p₂ = c.snd ≫ h := c.condition
          pullback.lift (c.fst ≫ pullback.fst (W ↘ S) p₂) c.snd
            (by rw [Category.assoc, pullback.condition, ← Category.assoc, hc, Category.assoc, hp]))
        (fun c ↦ by
          have hc : c.fst ≫ pullback.snd (W ↘ S) p₂ = c.snd ≫ h := c.condition
          apply pullback.hom_ext
          · rw [Category.assoc, hqf, pullback.lift_fst]
          · rw [Category.assoc, hqs, pullback.lift_snd_assoc, hc])
        (fun _ ↦ pullback.lift_snd _ _ _)
        (fun c m hm₁ hm₂ ↦ by
          have hm₂' : m ≫ pullback.snd (W ↘ S) p₁ = c.snd := hm₂
          apply pullback.hom_ext
          · rw [pullback.lift_fst, ← hm₁, Category.assoc, hqf]
          · rw [pullback.lift_snd, hm₂'])⟩⟩)

instance instIsOverWeilRestrictionBasePullbackMap {S₁' S₂' S : Scheme.{u}}
    (g₁ p₁ : S₁' ⟶ S) (g₂ p₂ : S₂' ⟶ S) (h : S₁' ⟶ S₂')
    (hg : h ≫ g₂ = g₁) (hp : h ≫ p₂ = p₁)
    (W : Scheme.{u}) [W.Over S]
    [HasWeilRestriction g₁ (pullback (W ↘ S) p₁)]
    [HasWeilRestriction g₂ (pullback (W ↘ S) p₂)] :
    (weilRestrictionBasePullbackMap g₁ p₁ g₂ p₂ h hg hp W).IsOver S :=
  instIsOverWeilRestrictionPrecompOfIsPullback g₁ g₂ h hg _

/-- **Projection `weilRestriction g (pullback (W ↘ S) p) ⟶ W` induced by a common section
`s : S ⟶ S'` (`s ≫ g = 𝟙 S`, `s ≫ p = 𝟙 S`).** -/
def weilRestrictionSectionProj {S' S : Scheme.{u}} (g p : S' ⟶ S) (s : S ⟶ S')
    (hg : s ≫ g = 𝟙 S) (hp : s ≫ p = 𝟙 S)
    (W : Scheme.{u}) [W.Over S] [HasWeilRestriction g (pullback (W ↘ S) p)] :
    weilRestriction g (pullback (W ↘ S) p) ⟶ W :=
  weilRestrictionPrecompOfIsPullback (𝟙 S) g s hg
    (X₁' := W) (X₂' := pullback (W ↘ S) p)
    (q := pullback.lift (𝟙 W) ((W ↘ S) ≫ s)
      (by rw [Category.id_comp, Category.assoc, hp, Category.comp_id]))
    (by
      let q := pullback.lift (𝟙 W) ((W ↘ S) ≫ s)
        (by rw [Category.id_comp, Category.assoc, hp, Category.comp_id])
      have hqf : q ≫ pullback.fst (W ↘ S) p = 𝟙 W := pullback.lift_fst _ _ _
      have hqs : q ≫ pullback.snd (W ↘ S) p = (W ↘ S) ≫ s := pullback.lift_snd _ _ _
      refine ⟨⟨hqs⟩, ⟨PullbackCone.IsLimit.mk _
        (fun c ↦ c.fst ≫ pullback.fst (W ↘ S) p)
        (fun c ↦ by
          have hc : c.fst ≫ pullback.snd (W ↘ S) p = c.snd ≫ s := c.condition
          apply pullback.hom_ext
          · rw [Category.assoc, hqf, Category.comp_id]
          · rw [Category.assoc, hqs, Category.assoc, pullback.condition_assoc,
              ← Category.assoc c.fst, hc, Category.assoc, ← Category.assoc s, hp, Category.id_comp])
        (fun c ↦ by
          have hc : c.fst ≫ pullback.snd (W ↘ S) p = c.snd ≫ s := c.condition
          rw [Category.assoc, pullback.condition, ← Category.assoc, hc,
            Category.assoc, hp, Category.comp_id])
        (fun c m hm₁ _ ↦ by
          have h1 : (m ≫ q) ≫ pullback.fst (W ↘ S) p = c.fst ≫ pullback.fst (W ↘ S) p :=
            congrArg (· ≫ pullback.fst (W ↘ S) p) hm₁
          rwa [Category.assoc, hqf, Category.comp_id] at h1)⟩⟩) ≫
    (weilRestrictionIdIso W (S := S)).hom

instance instIsOverWeilRestrictionSectionProj {S' S : Scheme.{u}} (g p : S' ⟶ S) (s : S ⟶ S')
    (hg : s ≫ g = 𝟙 S) (hp : s ≫ p = 𝟙 S)
    (W : Scheme.{u}) [W.Over S] [HasWeilRestriction g (pullback (W ↘ S) p)] :
    (weilRestrictionSectionProj g p s hg hp W).IsOver S := by
  unfold weilRestrictionSectionProj; infer_instance

end BasePrecomp

/-! ### 6. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness: `weilRestriction (𝟙 (Spec ℤ)) (Spec ℤ)` has a nontrivial carrier. -/
example : Nontrivial (weilRestriction (𝟙 (Spec (.of ℤ))) (Spec (.of ℤ))) := by
  let S := Spec (.of ℤ)
  have hbot : (⊥ : Ideal ℤ).IsPrime :=
    ⟨fun h ↦ one_ne_zero ((Submodule.mem_bot ℤ).1 (h ▸ Submodule.mem_top)),
      fun {a b} hab ↦ (mul_eq_zero.1 ((Submodule.mem_bot ℤ).1 hab)).imp
        (Submodule.mem_bot ℤ).2 (Submodule.mem_bot ℤ).2⟩
  have h2ne : Ideal.span {(2 : ℤ)} ≠ ⊤ := fun htop ↦ by
    have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem; omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : ℤ)}) h2ne
  let p₀ : S := (⟨⊥, hbot⟩ : PrimeSpectrum ℤ)
  let pm : S := (⟨m, hm_max.isPrime⟩ : PrimeSpectrum ℤ)
  let e := weilRestrictionIdIso S (S := S)
  refine ⟨e.inv p₀, e.inv pm, fun h ↦ ?_⟩
  have h1 : (e.inv ≫ e.hom) p₀ = (e.inv ≫ e.hom) pm := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  have heq : (p₀ : PrimeSpectrum ℤ) = pm := by
    rw [e.inv_hom_id] at h1
    exact h1
  have h2m : (2 : ℤ) ∈ (pm : PrimeSpectrum ℤ).asIdeal := hm_le (Ideal.subset_span rfl)
  rw [← congrArg PrimeSpectrum.asIdeal heq] at h2m
  exact absurd ((Submodule.mem_bot ℤ).1 h2m) (by decide)

end NonVacuity

end AlgebraicGeometry
