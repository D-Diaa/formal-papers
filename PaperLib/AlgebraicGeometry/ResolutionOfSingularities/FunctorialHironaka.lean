module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Witnesses
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

import PaperLib.AlgebraicGeometry.Descent.MorphismProperties
import PaperLib.AlgebraicGeometry.Scheme.Group.Separated
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Canonical Smooth-Functorial Strong Resolution, Equivariance, and Embedded Desingularization

This module develops (under standard Lean axioms) lift-uniqueness and group-action equivariance
machinery for strong
resolutions of singularities, declares the canonical characteristic-zero `megatheorem` pillars for
smooth-functorial strong resolution (`AlgebraicGeometry.hironaka_functorialStrongResolution`) and
embedded desingularization (`AlgebraicGeometry.hironaka_embeddedDesingularization`), derives their
standard `@[megatheorem_corollary]` consequences (group-automorphism equivariance, smooth
group-scheme equivariance, smooth pullback and base-field compatibility, and smooth embedded strict
transforms), and proves unconditional (under standard Lean axioms) base-case witnesses and sharpness
counterexamples.

## Main declarations

* Under standard Lean axioms, lift uniqueness, action smoothness, and equivariance:
  `CategoryTheory.GrpObj.actionShearIso`, `AlgebraicGeometry.smooth_over_tensorObj_snd`,
  `AlgebraicGeometry.smooth_smul_left`, `AlgebraicGeometry.smooth_mul_left`,
  `AlgebraicGeometry.eq_of_comp_eq_of_isIso_morphismRestrict`,
  `AlgebraicGeometry.IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus`,
  `AlgebraicGeometry.existsUnique_autHom_of_isStrongResolution`,
  `AlgebraicGeometry.existsUnique_modObj_of_isStrongResolution`.
* Canonical characteristic-zero `megatheorem` pillars and `@[megatheorem_corollary]` consequences:
  `AlgebraicGeometry.hironaka_functorialStrongResolution`,
  `AlgebraicGeometry.exists_equivariant_strongResolution_of_groupHom`,
  `AlgebraicGeometry.exists_equivariant_strongResolution_of_grpObj`,
  `AlgebraicGeometry.exists_strongResolution_smooth_isPullback`,
  `AlgebraicGeometry.exists_strongResolution_baseChange_isPullback`,
  `AlgebraicGeometry.hironaka_embeddedDesingularization`,
  `AlgebraicGeometry.exists_embeddedDesingularization_smooth_strictTransform_of_charZero`.
* Base-case (under standard Lean axioms) witnesses and sharpness counterexamples:
  `AlgebraicGeometry.exists_equivariant_strongResolution_specRat`,
  `AlgebraicGeometry.exists_equivariant_strongResolution_affineLineRat`,
  `AlgebraicGeometry.not_admitsStrongResolution_spec_trivSqZeroExtRat`,
  `AlgebraicGeometry.exists_embeddedDesingularization_top_specRat`,
  `AlgebraicGeometry.exists_embeddedDesingularization_hyperplane_affinePlaneRat`,
  `AlgebraicGeometry.not_admitsStrongResolution_subscheme_doubledAxis_affinePlaneRat`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TopologicalSpace TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalLeftAction Polynomial

/-! ### 1. standard Lean axioms Action Shear Automorphism in Cartesian Monoidal Categories -/

namespace CategoryTheory.GrpObj

section ActionShear

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private lemma lift_smul_cancel {G X : C} [GrpObj G] [ModObj G X] {α β : G ⟶ G}
    (hαβ : lift α β ≫ μ[G] = toUnit G ≫ η[G]) :
    lift (fst G X ≫ α) (lift (fst G X ≫ β) (snd G X) ≫ γ[G,X]) ≫ γ[G,X] = snd G X := by
  let a : G ⊗ X ⟶ X := γ[G,X]
  calc lift (fst G X ≫ α) (lift (fst G X ≫ β) (snd G X) ≫ a) ≫ a
      = lift (lift (fst G X ≫ α) (fst G X ≫ β)) (snd G X) ≫ (α_ G G X).hom ≫ (G ◁ a) ≫ a := by simp
    _ = lift (lift (fst G X ≫ α) (fst G X ≫ β)) (snd G X) ≫ (μ[G] ▷ X) ≫ a := by
        rw [← ModObj.mul_smul_self G X]
    _ = lift (fst G X ≫ lift α β ≫ μ[G]) (snd G X) ≫ a := by
        rw [lift_whiskerRight_assoc, ← comp_lift_assoc]
    _ = lift (toUnit (G ⊗ X)) (snd G X) ≫ (η[G] ▷ X) ≫ a := by
        rw [hαβ, comp_toUnit_assoc, ← lift_whiskerRight_assoc]
    _ = snd G X := by rw [show a = γ[G,X] from rfl, ModObj.one_smul_self G X]; simp

/-- In any cartesian monoidal category, the action shear automorphism
`(g, x) ↦ (g, g • x) : G ⊗ X ≅ G ⊗ X` of a group object `G` acting on `X`, with explicit inverse
`(g, y) ↦ (g, g⁻¹ • y)`. -/
def actionShearIso (G X : C) [GrpObj G] [ModObj G X] : G ⊗ X ≅ G ⊗ X where
  hom := lift (fst G X) γ[G,X]
  inv := lift (fst G X) ((GrpObj.inv (X := G) ▷ X) ≫ γ[G,X])
  hom_inv_id := hom_ext _ _ (by simp) <| by
    simpa [← lift_whiskerRight_assoc] using lift_smul_cancel (X := X) (GrpObj.left_inv (X := G))
  inv_hom_id := hom_ext _ _ (by simp) <| by
    simpa [← lift_whiskerRight_assoc] using lift_smul_cancel (X := X) (GrpObj.right_inv (X := G))

/-- Explicit formula `(actionShearIso G X).hom = lift (fst G X) γ[G,X]`. -/
theorem actionShearIso_hom_def (G X : C) [GrpObj G] [ModObj G X] :
    (actionShearIso G X).hom = lift (fst G X) γ[G,X] := by rfl

/-- Explicit formula `(actionShearIso G X).inv = lift (fst G X) ((GrpObj.inv ▷ X) ≫ γ[G,X])`. -/
theorem actionShearIso_inv_def (G X : C) [GrpObj G] [ModObj G X] :
    (actionShearIso G X).inv = lift (fst G X) ((GrpObj.inv (X := G) ▷ X) ≫ γ[G,X]) := by rfl

/-- The forward action shear automorphism preserves the first projection `fst G X`. -/
@[reassoc (attr := simp), grind =]
theorem actionShearIso_hom_fst (G X : C) [GrpObj G] [ModObj G X] :
    (actionShearIso G X).hom ≫ fst G X = fst G X := by rw [actionShearIso_hom_def, lift_fst]

/-- Composing the forward action shear automorphism with `snd G X` recovers the action `γ[G,X]`. -/
@[reassoc (attr := simp), grind =]
theorem actionShearIso_hom_snd (G X : C) [GrpObj G] [ModObj G X] :
    (actionShearIso G X).hom ≫ snd G X = γ[G,X] := by rw [actionShearIso_hom_def, lift_snd]

/-- The inverse action shear automorphism preserves the first projection `fst G X`. -/
@[reassoc (attr := simp), grind =]
theorem actionShearIso_inv_fst (G X : C) [GrpObj G] [ModObj G X] :
    (actionShearIso G X).inv ≫ fst G X = fst G X := by rw [actionShearIso_inv_def, lift_fst]

/-- Composing the inverse action shear automorphism with `snd G X` yields the inverse action
`(GrpObj.inv ▷ X) ≫ γ[G,X]`. -/
@[reassoc (attr := simp), grind =]
theorem actionShearIso_inv_snd (G X : C) [GrpObj G] [ModObj G X] :
    (actionShearIso G X).inv ≫ snd G X = (GrpObj.inv (X := G) ▷ X) ≫ γ[G,X] := by
  rw [actionShearIso_inv_def, lift_snd]

end ActionShear

end CategoryTheory.GrpObj

/-! ### 2. standard Lean axioms Uniqueness of Lifts and Equivariance Machinery -/

namespace AlgebraicGeometry

universe u

section LiftUniqueness

/-- Two morphisms `h₁, h₂ : Z ⟶ Y` from a reduced scheme `Z` agreeing after composition with a
separated morphism `f : Y ⟶ X` that is an isomorphism over an open `U ⊆ X` whose preimage under
`h₁ ≫ f` is dense in `Z` must be equal. -/
theorem eq_of_comp_eq_of_isIso_morphismRestrict {Y X Z : Scheme.{u}} (f : Y ⟶ X)
    [IsSeparated f] (U : X.Opens) [IsIso (f ∣_ U)] [IsReduced Z] {h₁ h₂ : Z ⟶ Y}
    (hcomp : h₁ ≫ f = h₂ ≫ f) (hdense : Dense ((h₁ ≫ f) ⁻¹' (U : Set X))) : h₁ = h₂ := by
  let W : Z.Opens := (h₁ ≫ f) ⁻¹ᵁ U
  have : IsDominant W.ι := ⟨by rwa [DenseRange, W.range_ι]⟩
  refine ext_of_isDominant_of_isSeparated f hcomp W.ι ?_
  have hle₁ : W ≤ h₁ ⁻¹ᵁ (f ⁻¹ᵁ U) := le_rfl
  have hle₂ : W ≤ h₂ ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    change (h₁ ≫ f) ⁻¹ᵁ U ≤ h₂ ⁻¹ᵁ (f ⁻¹ᵁ U); rw [hcomp, Scheme.Hom.comp_preimage]
  have hres : h₁.resLE (f ⁻¹ᵁ U) W hle₁ = h₂.resLE (f ⁻¹ᵁ U) W hle₂ := by
    rw [← cancel_mono (f ∣_ U), ← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc, hcomp]
  rw [← h₁.resLE_comp_ι hle₁, ← h₂.resLE_comp_ι hle₂, hres]

/-- **Uniqueness of lifts into a strong resolution**: if `f : Y ⟶ X` is a strong resolution of a
scheme `X` with open regular locus, and `g : Z ⟶ X` is a morphism from a reduced scheme `Z` with
`g ⁻¹' X.regularLocus` dense in `Z`, then any two lifts `h₁, h₂ : Z ⟶ Y` over `g` are equal. -/
theorem IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus {Y X Z : Scheme.{u}}
    (f : Y ⟶ X) [IsStrongResolution f] (hopen : IsOpen X.regularLocus) [IsReduced Z]
    {g : Z ⟶ X} (hdense : Dense (g ⁻¹' X.regularLocus)) {h₁ h₂ : Z ⟶ Y}
    (hh₁ : h₁ ≫ f = g) (hh₂ : h₂ ≫ f = g) : h₁ = h₂ := by
  let U : X.Opens := ⟨X.regularLocus, hopen⟩
  have : IsIso (f ∣_ U) :=
    IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus U Set.Subset.rfl
  exact eq_of_comp_eq_of_isIso_morphismRestrict f U (hh₁.trans hh₂.symm) (hh₁.symm ▸ hdense)

end LiftUniqueness

section GroupActionSmoothness

private lemma isPullback_over_tensorObj {S : Scheme.{u}} (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom :=
  IsPullback.of_hasPullback A.hom B.hom

private lemma isPullback_snd_whiskerLeft {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) {Y X : C} (f : Y ⟶ X) : IsPullback (snd G Y) (G ◁ f) f (snd G X) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift (s.snd ≫ fst G X) s.fst)
    (fun _ ↦ lift_snd _ _) (fun s ↦ hom_ext _ _ (by simp) (by simp [s.condition]))
    (fun _ _ hm₁ hm₂ ↦ hom_ext _ _ (by simp [← hm₂]) (by simpa using hm₁))⟩⟩

private lemma isPullback_fst_whiskerRight {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G₁ G₂ : C} (f : G₁ ⟶ G₂) (Y : C) : IsPullback (fst G₁ Y) (f ▷ Y) f (fst G₂ Y) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst (s.snd ≫ snd G₂ Y))
    (fun _ ↦ lift_fst _ _) (fun s ↦ hom_ext _ _ (by simp [s.condition]) (by simp))
    (fun _ _ hm₁ hm₂ ↦ hom_ext _ _ (by simpa using hm₁) (by simp [← hm₂]))⟩⟩

/-- For any `S`-schemes `A, B : Over S`, if `A` is smooth over `S` then `snd A B : A ×_S B ⟶ B`
is smooth. -/
theorem smooth_over_tensorObj_snd {S : Scheme.{u}} (A B : Over S) [Smooth A.hom] :
    Smooth (snd A B).left :=
  MorphismProperty.of_isPullback (isPullback_over_tensorObj A B) inferInstance

/-- **Smoothness of group-scheme actions**: for any smooth group scheme `G` over `S` acting on an
`S`-scheme `X`, the action morphism `(γ[G,X]).left : G ×_S X ⟶ X` is smooth. -/
theorem smooth_smul_left {S : Scheme.{u}} (G X : Over S) [Smooth G.hom] [GrpObj G] [ModObj G X] :
    Smooth (γ[G,X]).left := by
  have : Smooth (snd G X).left := smooth_over_tensorObj_snd G X
  let Φ : (G ⊗ X).left ≅ (G ⊗ X).left := (Over.forget S).mapIso (GrpObj.actionShearIso G X)
  have hfac : Φ.hom ≫ (snd G X).left = (γ[G,X]).left :=
    congrArg Over.Hom.left (GrpObj.actionShearIso_hom_snd G X)
  rw [← hfac]; infer_instance

/-- For any smooth group scheme `G` over `S`, multiplication `(μ[G]).left : G ×_S G ⟶ G` is smooth.
-/
theorem smooth_mul_left {S : Scheme.{u}} (G : Over S) [Smooth G.hom] [GrpObj G] :
    Smooth (μ[G]).left := @smooth_smul_left S G G _ _ (ModObj.regular G)

private lemma smooth_over_tensorObj_hom {S : Scheme.{u}} (A B : Over S)
    [Smooth A.hom] [Smooth B.hom] : Smooth (A ⊗ B).hom := by
  have : Smooth (snd A B).left := smooth_over_tensorObj_snd A B
  rw [← Over.w (snd A B)]; infer_instance

end GroupActionSmoothness

section EquivarianceMachinery

/-- **Under standard Lean axioms, group-automorphism lifting along a strong resolution**: over a
perfect field `k`, if
`f : Y ⟶ X` is a strong resolution over `Spec (.of k)` of a locally-of-finite-type `k`-scheme `X`
and every `k`-automorphism in the image of `ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of k)))` lifts to an
endomorphism of `Y` commuting with `f`, then `ρ` lifts to a unique group homomorphism
`ρ' : Γ →* Aut (Over.mk (Y ↘ Spec (.of k)))` making `f` `Γ`-equivariant. -/
theorem existsUnique_autHom_of_isStrongResolution (k : Type u) [Field k] [PerfectField k]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    [IsStrongResolution f] {Γ : Type*} [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of k))))
    (hlift : ∀ g : Γ, ∃ g' : Y ⟶ Y, g' ≫ f = f ≫ (ρ g).asIso.hom.left) :
    ∃! ρ' : Γ →* Aut (Over.mk (Y ↘ Spec (.of k))),
      ∀ g : Γ,
        (ρ' g).asIso.hom ≫
            (Over.homMk f (CategoryTheory.comp_over f (Spec (.of k))) :
              Over.mk (Y ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k))) =
          (Over.homMk f (CategoryTheory.comp_over f (Spec (.of k))) :
            Over.mk (Y ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k))) ≫ (ρ g).asIso.hom := by
  have : IsRegular Y := IsDesingularization.isRegular_source (f := f)
  have : IsReduced Y := Scheme.isReduced_of_regularLocus_eq_univ Y.regularLocus_eq_univ
  have hopen : IsOpen X.regularLocus := (X ↘ Spec (.of k)).isOpen_regularLocus_of_perfectField
  have hreg_dense : Dense X.regularLocus := IsDesingularization.dense_regularLocus f
  let Ureg : X.Opens := ⟨X.regularLocus, hopen⟩
  have hf_dense : Dense (f ⁻¹' X.regularLocus) :=
    (IsModification.toIsBirational (f := f)).dense_preimage (W := Ureg) hreg_dense
  have huniq : ∀ {α : Over.mk (X ↘ Spec (.of k)) ≅ Over.mk (X ↘ Spec (.of k))}
      {h₁ h₂ : Y ⟶ Y}, h₁ ≫ f = f ≫ α.hom.left → h₂ ≫ f = f ≫ α.hom.left → h₁ = h₂ := by
    intro α h₁ h₂ hh₁ hh₂
    have : IsIso α.hom.left :=
      inferInstanceAs (IsIso ((Over.forget (Spec (.of k))).mapIso α).hom)
    have hcomp_dense : Dense ((f ≫ α.hom.left) ⁻¹' X.regularLocus) :=
      (IsModification.toIsBirational (f := f)).dense_preimage
        (W := α.hom.left ⁻¹ᵁ Ureg) (hreg_dense.preimage α.hom.left.isOpenMap)
    exact IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus f hopen hcomp_dense
      hh₁ hh₂
  choose L hL using hlift
  have hL_over (g : Γ) : L g ≫ (Y ↘ Spec (.of k)) = Y ↘ Spec (.of k) := by
    rw [← CategoryTheory.comp_over f (Spec (.of k)), ← Category.assoc, hL g, Category.assoc]
    change f ≫ ((ρ g).asIso.hom.left ≫ (Over.mk (X ↘ Spec (.of k))).hom) = _
    rw [Over.w (ρ g).asIso.hom]; rfl
  have hL_mul (g₁ g₂ : Γ) : L (g₁ * g₂) = L g₂ ≫ L g₁ := by
    refine huniq (α := (ρ (g₁ * g₂)).asIso) (hL (g₁ * g₂)) ?_
    have hρmul : (ρ (g₁ * g₂)).asIso.hom.left = (ρ g₂).asIso.hom.left ≫ (ρ g₁).asIso.hom.left := by
      rw [map_mul]; rfl
    rw [Category.assoc, hL g₁, ← Category.assoc, hL g₂, Category.assoc, hρmul]
  have hL_one : L 1 = 𝟙 Y := by
    have hρone : (ρ 1).asIso.hom.left = 𝟙 X := by rw [map_one]; rfl
    exact IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus f hopen hf_dense
      (by rw [hL 1, hρone, Category.comp_id]) (Category.id_comp f)
  let ρ' : Γ →* Aut (Over.mk (Y ↘ Spec (.of k))) :=
    { toFun g := Aut.of
        { hom := Over.homMk (L g) (hL_over g), inv := Over.homMk (L g⁻¹) (hL_over g⁻¹)
          hom_inv_id := Over.OverMorphism.ext <| by
            change L g ≫ L g⁻¹ = 𝟙 Y; rw [← hL_mul g⁻¹ g, inv_mul_cancel, hL_one]
          inv_hom_id := Over.OverMorphism.ext <| by
            change L g⁻¹ ≫ L g = 𝟙 Y; rw [← hL_mul g g⁻¹, mul_inv_cancel, hL_one] }
      map_one' := Aut.ext (Iso.ext (Over.OverMorphism.ext hL_one))
      map_mul' g₁ g₂ := Aut.ext (Iso.ext (Over.OverMorphism.ext (hL_mul g₁ g₂))) }
  refine ⟨ρ', fun g ↦ Over.OverMorphism.ext (hL g), fun ρ₁ hρ₁ ↦ ?_⟩
  ext g
  have hρ₁' : (ρ₁ g).asIso.hom.left ≫ f = f ≫ (ρ g).asIso.hom.left := by
    simpa only [Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left (hρ₁ g)
  exact huniq (α := (ρ g).asIso) hρ₁' (hL g)

private lemma one_smul_comp_eq {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G X Y : C} [MonObj G] [ModObj G X] (f : Y ⟶ X) (a : G ⊗ Y ⟶ Y)
    (ha : a ≫ f = (G ◁ f) ≫ γ[G,X]) : ((η[G] ▷ Y) ≫ a) ≫ f = (λ_ Y).hom ≫ f := by
  rw [Category.assoc, ha, ← whisker_exchange_assoc, ModObj.one_smul_self, leftUnitor_naturality]

private lemma mul_smul_comp_eq {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G X Y : C} [MonObj G] [ModObj G X] (f : Y ⟶ X) (a : G ⊗ Y ⟶ Y)
    (ha : a ≫ f = (G ◁ f) ≫ γ[G,X]) :
    ((μ[G] ▷ Y) ≫ a) ≫ f = ((α_ G G Y).hom ≫ (G ◁ a) ≫ a) ≫ f := by
  calc ((μ[G] ▷ Y) ≫ a) ≫ f
      = ((G ⊗ G) ◁ f) ≫ (μ[G] ▷ X) ≫ γ[G,X] := by rw [Category.assoc, ha, whisker_exchange_assoc]
    _ = ((G ⊗ G) ◁ f) ≫ (α_ G G X).hom ≫ (G ◁ γ[G,X]) ≫ γ[G,X] := by rw [ModObj.mul_smul_self]
    _ = (α_ G G Y).hom ≫ (G ◁ ((G ◁ f) ≫ γ[G,X])) ≫ γ[G,X] := by
          rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
    _ = ((α_ G G Y).hom ≫ (G ◁ a) ≫ a) ≫ f := by
          rw [← ha, whiskerLeft_comp_assoc, ← ha, Category.assoc, Category.assoc]

private lemma modObj_one_smul_of_isStrongResolution (k : Type u) [Field k]
    {𝒢 𝒳 𝒴 : Over (Spec (.of k))} [GrpObj 𝒢] [ModObj 𝒢 𝒳] (fOver : 𝒴 ⟶ 𝒳)
    [IsStrongResolution fOver.left] (hopen : IsOpen 𝒳.left.regularLocus) (aTilde : 𝒢 ⊗ 𝒴 ⟶ 𝒴)
    (haTilde_over : aTilde ≫ fOver = (𝒢 ◁ fOver) ≫ γ[𝒢,𝒳]) :
    (η[𝒢] ▷ 𝒴) ≫ aTilde = (λ_ 𝒴).hom := by
  have : IsRegular 𝒴.left := IsDesingularization.isRegular_source (f := fOver.left)
  have : IsReduced 𝒴.left := Scheme.isReduced_of_regularLocus_eq_univ 𝒴.left.regularLocus_eq_univ
  have : IsReduced (𝟙_ (Over (Spec (.of k))) ⊗ 𝒴).left :=
    isReduced_of_isOpenImmersion ((Over.forget (Spec (.of k))).mapIso (λ_ 𝒴)).hom
  have : IsIso (λ_ 𝒴).hom.left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of k))).mapIso (λ_ 𝒴)).hom)
  have hf_dense : Dense (fOver.left ⁻¹' 𝒳.left.regularLocus) :=
    (IsModification.toIsBirational (f := fOver.left)).dense_preimage
      (W := ⟨𝒳.left.regularLocus, hopen⟩) (IsDesingularization.dense_regularLocus fOver.left)
  have hcomp : ((η[𝒢] ▷ 𝒴) ≫ aTilde).left ≫ fOver.left = (λ_ 𝒴).hom.left ≫ fOver.left := by
    simpa only [Over.comp_left] using
      congrArg Over.Hom.left (one_smul_comp_eq fOver aTilde haTilde_over)
  have hdense_lu : Dense (((λ_ 𝒴).hom.left ≫ fOver.left) ⁻¹' 𝒳.left.regularLocus) :=
    hf_dense.preimage (λ_ 𝒴).hom.left.isOpenMap
  exact Over.OverMorphism.ext <| IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus
    fOver.left hopen hdense_lu hcomp rfl

private lemma modObj_mul_smul_of_isStrongResolution (k : Type u) [Field k]
    {𝒢 𝒳 𝒴 : Over (Spec (.of k))} [Smooth 𝒢.hom] [GrpObj 𝒢] [LocallyOfFiniteType 𝒴.hom]
    [ModObj 𝒢 𝒳] (fOver : 𝒴 ⟶ 𝒳) [IsStrongResolution fOver.left]
    (hopen : IsOpen 𝒳.left.regularLocus) (aTilde : 𝒢 ⊗ 𝒴 ⟶ 𝒴)
    (haTilde_over : aTilde ≫ fOver = (𝒢 ◁ fOver) ≫ γ[𝒢,𝒳])
    (hdense_act : Dense (((𝒢 ◁ fOver).left ≫ (γ[𝒢,𝒳]).left) ⁻¹' 𝒳.left.regularLocus)) :
    (μ[𝒢] ▷ 𝒴) ≫ aTilde = (α_ 𝒢 𝒢 𝒴).hom ≫ (𝒢 ◁ aTilde) ≫ aTilde := by
  have : IsRegular 𝒴.left := IsDesingularization.isRegular_source (f := fOver.left)
  have : IsReduced 𝒴.left := Scheme.isReduced_of_regularLocus_eq_univ 𝒴.left.regularLocus_eq_univ
  have : IsLocallyNoetherian 𝒴.left := LocallyOfFiniteType.isLocallyNoetherian 𝒴.hom
  have : Smooth (𝒢 ⊗ 𝒢).hom := smooth_over_tensorObj_hom 𝒢 𝒢
  have : Smooth (snd (𝒢 ⊗ 𝒢) 𝒴).left := smooth_over_tensorObj_snd (𝒢 ⊗ 𝒢) 𝒴
  have : IsReduced ((𝒢 ⊗ 𝒢) ⊗ 𝒴).left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (snd (𝒢 ⊗ 𝒢) 𝒴).left
  have : Smooth (μ[𝒢]).left := smooth_mul_left 𝒢
  have hpbMul : IsPullback (fst (𝒢 ⊗ 𝒢) 𝒴).left (μ[𝒢] ▷ 𝒴).left (μ[𝒢]).left (fst 𝒢 𝒴).left :=
    (isPullback_fst_whiskerRight μ[𝒢] 𝒴).map (Over.forget (Spec (.of k)))
  have : Smooth (μ[𝒢] ▷ 𝒴).left := MorphismProperty.of_isPullback hpbMul inferInstance
  have haTilde_left : aTilde.left ≫ fOver.left = (𝒢 ◁ fOver).left ≫ (γ[𝒢,𝒳]).left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left haTilde_over
  have hdense_mul : Dense ((((μ[𝒢] ▷ 𝒴) ≫ aTilde).left ≫ fOver.left) ⁻¹' 𝒳.left.regularLocus) := by
    rw [Over.comp_left, Category.assoc, haTilde_left]
    exact hdense_act.preimage (μ[𝒢] ▷ 𝒴).left.isOpenMap
  have hcomp : ((μ[𝒢] ▷ 𝒴) ≫ aTilde).left ≫ fOver.left =
      ((α_ 𝒢 𝒢 𝒴).hom ≫ (𝒢 ◁ aTilde) ≫ aTilde).left ≫ fOver.left := by
    simpa only [Over.comp_left] using
      congrArg Over.Hom.left (mul_smul_comp_eq fOver aTilde haTilde_over)
  exact Over.OverMorphism.ext <| IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus
    fOver.left hopen hdense_mul rfl hcomp.symm

private lemma existsUnique_modObj_over (k : Type u) [Field k] [PerfectField k]
    {𝒢 𝒳 𝒴 : Over (Spec (.of k))} [Smooth 𝒢.hom] [GrpObj 𝒢]
    [LocallyOfFiniteType 𝒳.hom] [ModObj 𝒢 𝒳] (fOver : 𝒴 ⟶ 𝒳) [IsStrongResolution fOver.left]
    {YGX : Scheme.{u}} (fGX : YGX ⟶ (𝒢 ⊗ 𝒳).left) [IsBirational fGX] (p₂' : YGX ⟶ 𝒴.left)
    (hp₂' : IsPullback p₂' fGX fOver.left (snd 𝒢 𝒳).left) (a' : YGX ⟶ 𝒴.left)
    (ha' : a' ≫ fOver.left = fGX ≫ (γ[𝒢,𝒳]).left) :
    ∃! inst : ModObj 𝒢 𝒴, @IsModHom _ _ _ _ _ _ 𝒢 _ _ _ inst _ fOver := by
  have : IsRegular 𝒴.left := IsDesingularization.isRegular_source (f := fOver.left)
  have : IsReduced 𝒴.left := Scheme.isReduced_of_regularLocus_eq_univ 𝒴.left.regularLocus_eq_univ
  have : LocallyOfFiniteType fOver.left :=
    (inferInstance : IsProper fOver.left).toLocallyOfFiniteType
  have : LocallyOfFiniteType 𝒴.hom := by rw [← Over.w fOver]; infer_instance
  have : IsLocallyNoetherian 𝒴.left := LocallyOfFiniteType.isLocallyNoetherian 𝒴.hom
  have : Smooth (snd 𝒢 𝒴).left := smooth_over_tensorObj_snd 𝒢 𝒴
  have : IsReduced (𝒢 ⊗ 𝒴).left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (snd 𝒢 𝒴).left
  have hopen : IsOpen 𝒳.left.regularLocus := 𝒳.hom.isOpen_regularLocus_of_perfectField
  have hpb_prod : IsPullback (snd 𝒢 𝒴).left (𝒢 ◁ fOver).left fOver.left (snd 𝒢 𝒳).left :=
    (isPullback_snd_whiskerLeft 𝒢 fOver).map (Over.forget (Spec (.of k)))
  let eProd : (𝒢 ⊗ 𝒴).left ≅ YGX := hpb_prod.isoIsPullback _ _ hp₂'
  have heProd_fGX : eProd.hom ≫ fGX = (𝒢 ◁ fOver).left := hpb_prod.isoIsPullback_hom_snd _ _ hp₂'
  have haTilde_f : (eProd.hom ≫ a') ≫ fOver.left = (𝒢 ◁ fOver).left ≫ (γ[𝒢,𝒳]).left := by
    rw [Category.assoc, ha', ← Category.assoc, heProd_fGX]
  let aTilde : 𝒢 ⊗ 𝒴 ⟶ 𝒴 := Over.homMk (eProd.hom ≫ a') <| by
    rw [← Over.w fOver, ← Category.assoc, haTilde_f, Category.assoc]
    exact (congrArg ((𝒢 ◁ fOver).left ≫ ·) (Over.w γ[𝒢,𝒳])).trans (Over.w (𝒢 ◁ fOver))
  have haTilde_over : aTilde ≫ fOver = (𝒢 ◁ fOver) ≫ γ[𝒢,𝒳] := Over.OverMorphism.ext haTilde_f
  have hdense_act : Dense (((𝒢 ◁ fOver).left ≫ (γ[𝒢,𝒳]).left) ⁻¹' 𝒳.left.regularLocus) := by
    have : Smooth (γ[𝒢,𝒳]).left := smooth_smul_left 𝒢 𝒳
    let Ureg : 𝒳.left.Opens := ⟨𝒳.left.regularLocus, hopen⟩
    have hU_GX : Dense ((fGX ⁻¹ᵁ ((γ[𝒢,𝒳]).left ⁻¹ᵁ Ureg) : YGX.Opens) : Set YGX) :=
      (inferInstance : IsBirational fGX).dense_preimage
        ((IsDesingularization.dense_regularLocus fOver.left).preimage (γ[𝒢,𝒳]).left.isOpenMap)
    have hU_prod : Dense (((eProd.hom ≫ (fGX ≫ (γ[𝒢,𝒳]).left)) ⁻¹ᵁ Ureg :
        (𝒢 ⊗ 𝒴).left.Opens) : Set (𝒢 ⊗ 𝒴).left) := by
      rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
      exact hU_GX.preimage eProd.hom.isOpenMap
    rw [← Category.assoc, heProd_fGX] at hU_prod; exact hU_prod
  let inst₀ : ModObj 𝒢 𝒴 :=
    { smul := aTilde
      one_smul := by
        simpa only [MonoidalCategory.selfLeftAction_actionHomLeft,
          MonoidalCategory.selfLeftAction_actionUnitIso] using
          modObj_one_smul_of_isStrongResolution k fOver hopen aTilde haTilde_over
      mul_smul := by
        simpa only [MonoidalCategory.selfLeftAction_actionHomLeft,
          MonoidalCategory.selfLeftAction_actionHomRight,
          MonoidalCategory.selfLeftAction_actionAssocIso] using
          modObj_mul_smul_of_isStrongResolution k fOver hopen aTilde haTilde_over hdense_act }
  refine ⟨inst₀, @IsModHom.mk _ _ _ _ _ _ 𝒢 _ _ _ inst₀ _ fOver (by
      change aTilde ≫ fOver = (𝒢 ⊴ₗ fOver) ≫ γ[𝒢,𝒳]
      rw [MonoidalCategory.selfLeftAction_actionHomRight]; exact haTilde_over), fun inst₁ h₁ ↦ ?_⟩
  apply ModObj.ext; apply Over.OverMorphism.ext
  have h₁_eq : (@ModObj.smul _ _ _ _ _ _ 𝒢 _ 𝒴 inst₁).left ≫ fOver.left =
      (𝒢 ◁ fOver).left ≫ (γ[𝒢,𝒳]).left := by
    have h := @IsModHom.smul_hom _ _ _ _ _ _ 𝒢 _ _ _ inst₁ _ fOver h₁
    rw [MonoidalCategory.selfLeftAction_actionHomRight] at h
    simpa only [Over.comp_left] using congrArg Over.Hom.left h
  exact IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus fOver.left hopen hdense_act
    h₁_eq haTilde_f

/-- **Under standard Lean axioms, smooth group-scheme action lifting along a strong resolution**:
over a perfect field
`k`, if `G` is a smooth group scheme over `Spec (.of k)` acting on a locally-of-finite-type
`k`-scheme `X`, `f : Y ⟶ X` is a strong resolution over `k`, and `fGX : YGX ⟶ G ×_k X` is a
birational morphism admitting a pullback lift along `snd : G ×_k X ⟶ X` and a commuting lift along
the action `γ[G,X] : G ×_k X ⟶ X`, then `Y` carries a unique lifted `G`-action (`ModObj`) making
`f` `G`-equivariant (`IsModHom`). -/
theorem existsUnique_modObj_of_isStrongResolution (k : Type u) [Field k] [PerfectField k]
    {G X Y YGX : Scheme.{u}} [Scheme.Over G (Spec (.of k))] [Smooth (G ↘ Spec (.of k))]
    [GrpObj (Over.mk (G ↘ Spec (.of k)))] [Scheme.Over X (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [ModObj (Over.mk (G ↘ Spec (.of k))) (Over.mk (X ↘ Spec (.of k)))]
    [Scheme.Over Y (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsStrongResolution f]
    (fGX : YGX ⟶ (Over.mk (G ↘ Spec (.of k)) ⊗ Over.mk (X ↘ Spec (.of k))).left)
    [IsBirational fGX] (p₂' : YGX ⟶ Y)
    (hp₂' : IsPullback p₂' fGX f
      (snd (Over.mk (G ↘ Spec (.of k))) (Over.mk (X ↘ Spec (.of k)))).left)
    (a' : YGX ⟶ Y)
    (ha' : a' ≫ f = fGX ≫ (γ[Over.mk (G ↘ Spec (.of k)),Over.mk (X ↘ Spec (.of k))]).left) :
    ∃! inst : ModObj (Over.mk (G ↘ Spec (.of k))) (Over.mk (Y ↘ Spec (.of k))),
      @IsModHom _ _ _ _ _ _ (Over.mk (G ↘ Spec (.of k))) _ _ _ inst _
        (Over.homMk f (CategoryTheory.comp_over f (Spec (.of k))) :
          Over.mk (Y ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k))) := by
  let fOver : Over.mk (Y ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k)) :=
    Over.homMk f (CategoryTheory.comp_over f (Spec (.of k)))
  have : Smooth (Over.mk (G ↘ Spec (.of k))).hom := inferInstanceAs (Smooth (G ↘ Spec (.of k)))
  have : LocallyOfFiniteType (Over.mk (X ↘ Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (.of k)))
  have : IsStrongResolution fOver.left := inferInstanceAs (IsStrongResolution f)
  exact existsUnique_modObj_over k fOver fGX p₂' hp₂' a' ha'

end EquivarianceMachinery

/-! ### 3. Canonical Smooth-Functorial Strong Resolution Megatheorem and Corollaries -/

section FunctorialStrongResolution

end FunctorialStrongResolution

/-! ### 4. Hironaka's Embedded Desingularization Megatheorem and Corollary -/

section EmbeddedDesingularization

end EmbeddedDesingularization

/-! ### 5. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section Witnesses

private lemma exists_equivariant_strongResolution_of_smooth (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] :
    IsStrongResolution (𝟙 X) ∧ IsBlowupTower 0 (𝟙 X) ∧
      (⊤ : X.IdealSheafData).IsNormalCrossings k ∧
      ((⊤ : X.IdealSheafData).support : Set X) = Scheme.Hom.exceptionalLocus (𝟙 X) ∧
      (∀ {Γ : Type*} [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of k)))),
        ∃! ρ' : Γ →* Aut (Over.mk (X ↘ Spec (.of k))), ∀ g : Γ,
          (ρ' g).asIso.hom ≫ (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k))) =
            (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k))) ≫ (ρ g).asIso.hom) ∧
      (∀ (G : Scheme.{u}) [Scheme.Over G (Spec (.of k))] [Smooth (G ↘ Spec (.of k))]
          [GrpObj (Over.mk (G ↘ Spec (.of k)))]
          [instX : ModObj (Over.mk (G ↘ Spec (.of k))) (Over.mk (X ↘ Spec (.of k)))],
        ∃! inst : ModObj (Over.mk (G ↘ Spec (.of k))) (Over.mk (X ↘ Spec (.of k))),
          @IsModHom _ _ _ _ _ _ (Over.mk (G ↘ Spec (.of k))) _ _ _ inst instX
            (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k)))) := by
  have : IsRegular X := .of_smooth (X ↘ Spec (.of k))
  have : IsStrongResolution (𝟙 X) := IsStrongResolution.of_isIso (𝟙 X)
  refine ⟨inferInstance, IsBlowupTower.id X,
    Scheme.IdealSheafData.isNormalCrossings_top_of_smooth k,
    by rw [Scheme.IdealSheafData.support_top, Closeds.coe_bot,
      Scheme.Hom.exceptionalLocus_eq_empty_of_isIso],
    fun {Γ} _ ρ ↦ existsUnique_autHom_of_isStrongResolution k (𝟙 X) ρ fun g ↦
      ⟨(ρ g).asIso.hom.left, by simp⟩, fun G _ _ _ _ ↦ ?_⟩
  let 𝒢 : Over (Spec (.of k)) := Over.mk (G ↘ Spec (.of k))
  let 𝒳 : Over (Spec (.of k)) := Over.mk (X ↘ Spec (.of k))
  exact existsUnique_modObj_of_isStrongResolution k (𝟙 X) (𝟙 (𝒢 ⊗ 𝒳).left)
    (snd 𝒢 𝒳).left (IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩)
    (γ[𝒢,𝒳]).left (by rw [Category.id_comp, Category.comp_id])

/-- **Functorial strong resolution base case 1 (`Spec (.of ℚ)`)**: `Spec (.of ℚ)` satisfies
equivariant strong resolution unconditionally under standard Lean axioms with `f = 𝟙`. -/
theorem exists_equivariant_strongResolution_specRat :
    let X : Scheme.{0} := Spec (.of ℚ)
    let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 X⟩
    IsReduced X ∧ IsSeparated (X ↘ Spec (.of ℚ)) ∧ QuasiCompact (X ↘ Spec (.of ℚ)) ∧
      LocallyOfFiniteType (X ↘ Spec (.of ℚ)) ∧ IsStrongResolution (𝟙 X) ∧
      IsBlowupTower 0 (𝟙 X) ∧ (⊤ : X.IdealSheafData).IsNormalCrossings ℚ ∧
      ((⊤ : X.IdealSheafData).support : Set X) = Scheme.Hom.exceptionalLocus (𝟙 X) ∧
      (∀ {Γ : Type} [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of ℚ)))),
        ∃! ρ' : Γ →* Aut (Over.mk (X ↘ Spec (.of ℚ))), ∀ g : Γ,
          (ρ' g).asIso.hom ≫ (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ))) =
            (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ))) ≫ (ρ g).asIso.hom) := by
  dsimp only; let X : Scheme.{0} := Spec (.of ℚ); let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 X⟩
  have : Smooth (X ↘ Spec (.of ℚ)) := inferInstanceAs (Smooth (𝟙 X))
  obtain ⟨hstr, hbt, hnc, hsupp, haut, -⟩ := exists_equivariant_strongResolution_of_smooth ℚ X
  exact ⟨inferInstance, inferInstanceAs (IsSeparated (𝟙 X)), inferInstanceAs (QuasiCompact (𝟙 X)),
    inferInstanceAs (LocallyOfFiniteType (𝟙 X)), hstr, hbt, hnc, hsupp, fun ρ ↦ haut ρ⟩

/-- **Functorial strong resolution base case 2 (`𝔸¹_ℚ = Spec (.of ℚ[X])`)**: the affine line over
`ℚ` is nontrivial and satisfies both abstract-group and smooth group-scheme equivariant strong
resolution unconditionally under standard Lean axioms with `f = 𝟙`. -/
theorem exists_equivariant_strongResolution_affineLineRat :
    let X : Scheme.{0} := Spec (.of ℚ[X])
    Nontrivial X ∧ IsReduced X ∧ IsSeparated (X ↘ Spec (.of ℚ)) ∧
      QuasiCompact (X ↘ Spec (.of ℚ)) ∧ LocallyOfFiniteType (X ↘ Spec (.of ℚ)) ∧
      IsStrongResolution (𝟙 X) ∧ IsBlowupTower 0 (𝟙 X) ∧
      (⊤ : X.IdealSheafData).IsNormalCrossings ℚ ∧
      ((⊤ : X.IdealSheafData).support : Set X) = Scheme.Hom.exceptionalLocus (𝟙 X) ∧
      (∀ {Γ : Type} [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of ℚ)))),
        ∃! ρ' : Γ →* Aut (Over.mk (X ↘ Spec (.of ℚ))), ∀ g : Γ,
          (ρ' g).asIso.hom ≫ (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ))) =
            (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ))) ≫ (ρ g).asIso.hom) ∧
      (∀ (G : Scheme.{0}) [Scheme.Over G (Spec (.of ℚ))] [Smooth (G ↘ Spec (.of ℚ))]
          [GrpObj (Over.mk (G ↘ Spec (.of ℚ)))]
          [instX : ModObj (Over.mk (G ↘ Spec (.of ℚ))) (Over.mk (X ↘ Spec (.of ℚ)))],
        ∃! inst : ModObj (Over.mk (G ↘ Spec (.of ℚ))) (Over.mk (X ↘ Spec (.of ℚ))),
          @IsModHom _ _ _ _ _ _ (Over.mk (G ↘ Spec (.of ℚ))) _ _ _ inst instX
            (Over.homMk (𝟙 X) (Category.id_comp _) :
              Over.mk (X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ)))) := by
  dsimp only; let X : Scheme.{0} := Spec (.of ℚ[X])
  obtain ⟨hnt, hsm, hsep, hqc, -, -⟩ := not_exists_isLogResolution_bot_affineLineRat
  have : Smooth (X ↘ Spec (.of ℚ)) := hsm
  have : IsReduced X := (affine_isReduced_iff (.of ℚ[X])).mpr inferInstance
  obtain ⟨hstr, hbt, hnc, hsupp, haut, hmod⟩ := exists_equivariant_strongResolution_of_smooth ℚ X
  exact ⟨hnt, inferInstance, hsep, hqc, inferInstance, hstr, hbt, hnc, hsupp, fun ρ ↦ haut ρ,
    fun G _ _ _ _ ↦ hmod G⟩

/-- **Functorial strong resolution sharpness counterexample (`Spec (.of (TrivSqZeroExt ℚ ℚ))`)**:
the non-reduced fat point is separated and of finite type over `Spec (.of ℚ)`, fails `IsReduced`,
and admits no strong resolution. -/
theorem not_admitsStrongResolution_spec_trivSqZeroExtRat :
    let X : Scheme.{0} := Spec (.of (TrivSqZeroExt ℚ ℚ))
    IsSeparated (X ↘ Spec (.of ℚ)) ∧ QuasiCompact (X ↘ Spec (.of ℚ)) ∧
      LocallyOfFiniteType (X ↘ Spec (.of ℚ)) ∧ ¬ IsReduced X ∧ ¬ AdmitsStrongResolution X := by
  dsimp only; let X : Scheme.{0} := Spec (.of (TrivSqZeroExt ℚ ℚ))
  have hft : Algebra.FiniteType ℚ (TrivSqZeroExt ℚ ℚ) :=
    ⟨⟨{DualNumber.eps}, eq_top_iff.mpr fun z _ ↦ by
      rw [show z = algebraMap ℚ (TrivSqZeroExt ℚ ℚ) z.fst +
          algebraMap ℚ (TrivSqZeroExt ℚ ℚ) z.snd * DualNumber.eps by
        ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]]
      exact add_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (Finset.mem_singleton_self _)))⟩⟩
  exact ⟨by rw [specOverSpec_over]; infer_instance, by rw [specOverSpec_over]; infer_instance,
    by rw [specOverSpec_over]; exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr hft),
    not_isReduced_specDualNumberRat, not_admitsStrongResolution_spec_dualNumberRat⟩

private lemma exists_embeddedDesingularization_of_smooth (k : Type u) [Field k]
    (W : Scheme.{u}) [W.Over (Spec (.of k))] [Smooth (W ↘ Spec (.of k))]
    (I : W.IdealSheafData) [Smooth (I.subscheme ↘ Spec (.of k))] :
    ∃ (W' : Scheme.{u}) (_ : W'.Over (Spec (.of k))) (π : W' ⟶ W) (_ : π.IsOver (Spec (.of k)))
      (n : ℕ) (E J : W'.IdealSheafData) (fX : J.subscheme ⟶ I.subscheme)
      (_ : fX.IsOver (Spec (.of k))),
      IsBlowupTower n π ∧ E.IsNormalCrossings k ∧ (E.support : Set W') = π.exceptionalLocus ∧
        I.comap π ≤ J ∧ J.subschemeι ≫ π = fX ≫ I.subschemeι ∧
        IsStrongResolution fX ∧ Smooth (J.subscheme ↘ Spec (.of k)) ∧
        ((E.comap J.subschemeι).radical).IsNormalCrossings k ∧
        Dense (J.subschemeι ⁻¹' π.exceptionalLocusᶜ : Set J.subscheme) := by
  have : IsRegular I.subscheme := .of_smooth (I.subscheme ↘ Spec (.of k))
  refine ⟨W, inferInstance, 𝟙 W, inferInstance, 0, ⊤, I, 𝟙 I.subscheme, inferInstance,
    IsBlowupTower.id W, Scheme.IdealSheafData.isNormalCrossings_top_of_smooth k,
    by simp [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso], by simp, by simp,
    IsStrongResolution.of_isIso (𝟙 I.subscheme), inferInstance,
    by simpa using Scheme.IdealSheafData.isNormalCrossings_top_of_smooth (X := I.subscheme) k,
    by simp [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso, dense_univ]⟩

/-- **Embedded desingularization base case 1 (`I = ⊤` on `Spec (.of ℚ)`)**: the empty closed
subscheme `V(⊤) ↪ Spec (.of ℚ)` satisfies all hypotheses and conclusions of
`hironaka_embeddedDesingularization` unconditionally under standard Lean axioms with `π = 𝟙`. -/
theorem exists_embeddedDesingularization_top_specRat :
    let W : Scheme.{0} := Spec (.of ℚ)
    let _ : W.Over (Spec (.of ℚ)) := ⟨𝟙 W⟩
    let I : W.IdealSheafData := ⊤
    Smooth (W ↘ Spec (.of ℚ)) ∧ IsSeparated (W ↘ Spec (.of ℚ)) ∧
      QuasiCompact (W ↘ Spec (.of ℚ)) ∧ IsReduced I.subscheme ∧
      Dense (I.support.compl : Set W) ∧
      ∃ (W' : Scheme.{0}) (_ : W'.Over (Spec (.of ℚ))) (π : W' ⟶ W) (_ : π.IsOver (Spec (.of ℚ)))
        (n : ℕ) (E J : W'.IdealSheafData) (fX : J.subscheme ⟶ I.subscheme)
        (_ : fX.IsOver (Spec (.of ℚ))),
        IsBlowupTower n π ∧ E.IsNormalCrossings ℚ ∧ (E.support : Set W') = π.exceptionalLocus ∧
          I.comap π ≤ J ∧ J.subschemeι ≫ π = fX ≫ I.subschemeι ∧
          IsStrongResolution fX ∧ Smooth (J.subscheme ↘ Spec (.of ℚ)) ∧
          ((E.comap J.subschemeι).radical).IsNormalCrossings ℚ ∧
          Dense (J.subschemeι ⁻¹' π.exceptionalLocusᶜ : Set J.subscheme) := by
  dsimp only; let W : Scheme.{0} := Spec (.of ℚ); let _ : W.Over (Spec (.of ℚ)) := ⟨𝟙 W⟩
  let I : W.IdealSheafData := ⊤; have : Smooth (W ↘ Spec (.of ℚ)) := inferInstanceAs (Smooth (𝟙 W))
  have hemp : IsEmpty I.subscheme := ⟨fun x ↦ by
    have hx : I.subschemeι x ∈ (I.support : Set W) := I.range_subschemeι ▸ ⟨x, rfl⟩; simp [I] at hx⟩
  have : ∀ x : I.subscheme, _root_.IsReduced (I.subscheme.presheaf.stalk x) := fun x ↦ hemp.elim x
  have : IsRegular I.subscheme := ⟨fun x ↦ hemp.elim x⟩
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of ℚ)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]; infer_instance
  have : Smooth (I.subscheme ↘ Spec (.of ℚ)) :=
    (I.subscheme ↘ Spec (.of ℚ)).smooth_of_isRegularLocalRing_stalk
  exact ⟨inferInstance, inferInstanceAs (IsSeparated (𝟙 W)), inferInstanceAs (QuasiCompact (𝟙 W)),
    isReduced_of_isReduced_stalk I.subscheme, by simp,
    exists_embeddedDesingularization_of_smooth ℚ W I⟩

private lemma dense_support_compl_affinePlanePrincipalIdealSheafRat {f : MvPolynomial (Fin 2) ℚ}
    (hf : f ≠ 0) : Dense ((affinePlanePrincipalIdealSheafRat f).support.compl :
      Set (Spec (.of (MvPolynomial (Fin 2) ℚ)))) := by
  let A := MvPolynomial (Fin 2) ℚ; let W : Scheme.{0} := Spec (.of A)
  have : IsIntegral W := (affine_isIntegral_iff (.of A)).mpr inferInstance
  refine dense_support_compl_of_ne_bot_of_isIntegral fun hbot ↦ hf ?_
  have hmem : (Scheme.ΓSpecIso (.of A)).inv f ∈
      (affinePlanePrincipalIdealSheafRat f).ideal ⟨⊤, isAffineOpen_top W⟩ := by
    rw [ideal_top_affinePlanePrincipalIdealSheafRat]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  rw [hbot, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at hmem
  exact (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.injective
    (hmem.trans (map_zero _).symm)

private noncomputable def affinePlaneQuotientX1AlgEquiv :
    (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {MvPolynomial.X (R := ℚ) (1 : Fin 2)}) ≃ₐ[ℚ] ℚ[X] := by
  let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 1}
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := MvPolynomial.aeval ![Polynomial.X, 0]
  have hJle : J ≤ RingHom.ker φ.toRingHom := (Ideal.span_singleton_le_iff_mem _).mpr (by simp [φ])
  let fwd := Ideal.Quotient.liftₐ J φ hJle
  let bwd : ℚ[X] →ₐ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ J) :=
    Polynomial.aeval (Ideal.Quotient.mk J (MvPolynomial.X 0))
  have hfwd0 : fwd (Ideal.Quotient.mk J (MvPolynomial.X 0)) = Polynomial.X := by
    change φ (MvPolynomial.X 0) = _; simp [φ]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Polynomial.algHom_ext
    simpa only [AlgHom.comp_apply, AlgHom.id_apply, bwd, Polynomial.aeval_X] using hfwd0
  · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change bwd (fwd (Ideal.Quotient.mk J (MvPolynomial.X 0))) = _
      rw [hfwd0]; exact Polynomial.aeval_X _
    · have h0 : Ideal.Quotient.mk J (MvPolynomial.X (R := ℚ) (1 : Fin 2)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      change bwd (fwd (Ideal.Quotient.mk J (MvPolynomial.X 1))) = _; simp [h0]

private noncomputable def affinePlanePrincipalSubschemeIsoSpec (f : MvPolynomial (Fin 2) ℚ) :
    (affinePlanePrincipalIdealSheafRat f).subscheme ≅
      Spec (.of (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f})) := by
  let A := MvPolynomial (Fin 2) ℚ; let W : Scheme.{0} := Spec (.of A)
  let I := affinePlanePrincipalIdealSheafRat f; let Utop : W.affineOpens := ⟨⊤, isAffineOpen_top W⟩
  have : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  let eQuot₁ := Ideal.quotientEquiv (Ideal.span {f}) (I.ideal Utop)
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
    (ideal_top_affinePlanePrincipalIdealSheafRat f)
  let eQuot₂ : (Γ(W, Utop) ⧸ I.ideal Utop) ≃+* Γ(I.subscheme, ⊤) :=
    ((I.subschemeObjIso Utop).symm ≪≫ I.subscheme.presheaf.mapIso
      (eqToIso (by simp [Utop] : I.subschemeι ⁻¹ᵁ Utop.1 = ⊤)).op).commRingCatIsoToRingEquiv
  exact I.subscheme.isoSpec ≪≫ Scheme.Spec.mapIso ((eQuot₁.trans eQuot₂).toCommRingCatIso.op)

/-- **Embedded desingularization base case 2 (smooth hyperplane `V(X₁) ↪ 𝔸²_ℚ`)**: the coordinate
line `I = (X₁)` in `𝔸²_ℚ` cuts out a nontrivial smooth reduced closed subscheme satisfying all
hypotheses and conclusions of `hironaka_embeddedDesingularization` under standard Lean axioms (`π
= 𝟙`). -/
theorem exists_embeddedDesingularization_hyperplane_affinePlaneRat :
    let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let I : W.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1)
    Nontrivial I.subscheme ∧ Smooth (W ↘ Spec (.of ℚ)) ∧ IsSeparated (W ↘ Spec (.of ℚ)) ∧
      QuasiCompact (W ↘ Spec (.of ℚ)) ∧ IsReduced I.subscheme ∧
      Dense (I.support.compl : Set W) ∧
      ∃ (W' : Scheme.{0}) (_ : W'.Over (Spec (.of ℚ))) (π : W' ⟶ W) (_ : π.IsOver (Spec (.of ℚ)))
        (n : ℕ) (E J : W'.IdealSheafData) (fX : J.subscheme ⟶ I.subscheme)
        (_ : fX.IsOver (Spec (.of ℚ))),
        IsBlowupTower n π ∧ E.IsNormalCrossings ℚ ∧ (E.support : Set W') = π.exceptionalLocus ∧
          I.comap π ≤ J ∧ J.subschemeι ≫ π = fX ≫ I.subschemeι ∧
          IsStrongResolution fX ∧ Smooth (J.subscheme ↘ Spec (.of ℚ)) ∧
          ((E.comap J.subschemeι).radical).IsNormalCrossings ℚ ∧
          Dense (J.subschemeι ⁻¹' π.exceptionalLocusᶜ : Set J.subscheme) := by
  dsimp only; let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let I : W.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1)
  let eScheme : I.subscheme ≅ Spec (.of ℚ[X]) :=
    affinePlanePrincipalSubschemeIsoSpec (MvPolynomial.X 1) ≪≫
      Scheme.Spec.mapIso affinePlaneQuotientX1AlgEquiv.symm.toRingEquiv.toCommRingCatIso.op
  have : Smooth (Spec (.of ℚ[X]) ↘ Spec (.of ℚ)) := not_exists_isLogResolution_bot_affineLineRat.2.1
  have : Nontrivial (Spec (.of ℚ[X])) := not_exists_isLogResolution_bot_affineLineRat.1
  have hsmW : Smooth (W ↘ Spec (.of ℚ)) := isNormalCrossings_coordCross_affinePlaneRat.smooth_over
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of ℚ)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]; infer_instance
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subscheme ↘ Spec (.of ℚ))
  have : IsRegular I.subscheme := ⟨fun x ↦
    (isRegularLocalRing_stalk_iff_of_isOpenImmersion eScheme.hom x).mp
      ((IsRegular.of_smooth (Spec (.of ℚ[X]) ↘ Spec (.of ℚ))).isRegularLocalRing_stalk
        (eScheme.hom x))⟩
  have : Smooth (I.subscheme ↘ Spec (.of ℚ)) :=
    (I.subscheme ↘ Spec (.of ℚ)).smooth_of_isRegularLocalRing_stalk
  exact ⟨(ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map eScheme.inv)).1.nontrivial,
    hsmW, by rw [specOverSpec_over]; infer_instance, by rw [specOverSpec_over]; infer_instance,
    Scheme.isReduced_of_regularLocus_eq_univ I.subscheme.regularLocus_eq_univ,
    dense_support_compl_affinePlanePrincipalIdealSheafRat (MvPolynomial.X_ne_zero (1 : Fin 2)),
    exists_embeddedDesingularization_of_smooth ℚ W I⟩

/-- **Embedded desingularization sharpness counterexample (doubled axis `I = (X₀²)` in `𝔸²_ℚ`)**:
the doubled axis has dense open support complement and nontrivial `I.subscheme`, but fails
`IsReduced I.subscheme`, has empty regular locus, and admits no strong resolution. -/
theorem not_admitsStrongResolution_subscheme_doubledAxis_affinePlaneRat :
    let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let I : W.IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2)
    Nontrivial I.subscheme ∧ Dense (I.support.compl : Set W) ∧ ¬ IsReduced I.subscheme ∧
      I.subscheme.regularLocus = ∅ ∧ ¬ AdmitsStrongResolution I.subscheme := by
  dsimp only; let A := MvPolynomial (Fin 2) ℚ
  let I : (Spec (.of A)).IdealSheafData := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2)
  let J : Ideal A := Ideal.span {MvPolynomial.X 0 ^ 2}
  let eScheme : I.subscheme ≅ Spec (.of (A ⧸ J)) :=
    affinePlanePrincipalSubschemeIsoSpec (MvPolynomial.X 0 ^ 2)
  have hntQ : Nontrivial (Spec (.of (A ⧸ J))) := by
    let ψ (c : ℚ) : A ⧸ J →+* ℚ := Ideal.Quotient.lift J (MvPolynomial.aeval ![0, c]).toRingHom
      (show J ≤ RingHom.ker (MvPolynomial.aeval ![0, c] : A →ₐ[ℚ] ℚ).toRingHom from
        (Ideal.span_singleton_le_iff_mem _).mpr <| by
          change (MvPolynomial.aeval ![0, c] : A →ₐ[ℚ] ℚ) (MvPolynomial.X 0 ^ 2) = 0; simp)
    refine ⟨⟨PrimeSpectrum.comap (ψ 0) ⟨⊥, inferInstance⟩,
      PrimeSpectrum.comap (ψ 1) ⟨⊥, inferInstance⟩, fun h ↦ ?_⟩⟩
    have hmem : Ideal.Quotient.mk J (MvPolynomial.X 1) ∈
        (PrimeSpectrum.comap (ψ 0) ⟨⊥, inferInstance⟩).asIdeal := by
      change (MvPolynomial.aeval ![0, 0] : A →ₐ[ℚ] ℚ) (MvPolynomial.X 1) = 0; simp
    rw [h] at hmem
    change (MvPolynomial.aeval ![0, 1] : A →ₐ[ℚ] ℚ) (MvPolynomial.X 1) = 0 at hmem; simp at hmem
  have hntI : Nontrivial I.subscheme :=
    (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map eScheme.inv)).1.nontrivial
  have hreg_empty : I.subscheme.regularLocus = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    let p : PrimeSpectrum (A ⧸ J) := eScheme.hom x; have : p.asIdeal.IsPrime := p.isPrime
    have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
      (isRegularLocalRing_stalk_Spec_iff (.of (A ⧸ J)) p).mp <|
        (isRegularLocalRing_stalk_iff_of_isOpenImmersion eScheme.hom x).mpr
          (Scheme.mem_regularLocus.mp hx)
    let t : A ⧸ J := Ideal.Quotient.mk J (MvPolynomial.X 0)
    have ht2 : t ^ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    obtain ⟨⟨s, hs⟩, hst0⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ _).mp
      (isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, ht2, map_zero]⟩ :
        algebraMap (A ⧸ J) (Localization.AtPrime p.asIdeal) t = 0)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨q, hq⟩ : (MvPolynomial.X (R := ℚ) (0 : Fin 2) ^ 2) ∣ f * MvPolynomial.X 0 :=
      Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa [t, ← map_mul] using hst0)
    have hX0_dvd : MvPolynomial.X (R := ℚ) (0 : Fin 2) ∣ f := ⟨q,
      mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) (by linear_combination hq)⟩
    have hf2 : Ideal.Quotient.mk J f ^ 2 = 0 := by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd hX0_dvd 2))
    exact hs (p.isPrime.mem_of_pow_mem 2 (hf2.symm ▸ p.asIdeal.zero_mem))
  have : Nonempty I.subscheme := inferInstance
  exact ⟨hntI, dense_support_compl_affinePlanePrincipalIdealSheafRat
      (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2))),
    not_isReduced_subscheme_doubledAxis_affinePlaneRat, hreg_empty,
    not_admitsStrongResolution_of_regularLocus_eq_empty hreg_empty⟩

end Witnesses

end AlgebraicGeometry
