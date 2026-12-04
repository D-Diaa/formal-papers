module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.OpenLocality
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-!
# Two-Chart Künneth Theorem for Quasi-Coherent Sheaves

This module proves the two-affine-cover Künneth theorem for the cohomology and Euler characteristic
of a pullback `p₁^* M` along the first projection `p₁ : Z ⟶ X` of a fiber product
`Z = X ×_{Spec k} Y`, where `X` is quasi-compact with affine diagonal over a field `k` and `Y` is
covered by two affine opens `W₀, W₁` with affine intersection `W₀ ⊓ W₁`.

## Main declarations

* `AlgebraicGeometry.isAffineHom_ι_of_twoAffineCover`: on a scheme covered by two affine opens with
  affine intersection, the inclusions of `W₀`, `W₁`, and `W₀ ⊓ W₁` are affine morphisms.
* `AlgebraicGeometry.isAffineOpen_preimage_inf_of_isPullback`: in `Z = X ×_{Spec k} Y`, the
  product `p₁⁻¹ V ⊓ p₂⁻¹ W` of affine opens `V ⊆ X` and `W ⊆ Y` is affine.
* `AlgebraicGeometry.hasFiniteCohom_and_eulerChar_pullback_fst_of_twoAffineCover`: finiteness of
  cohomology and the Euler-characteristic product formula
  `χ(Z, p₁^* M) = χ(Y, 𝒪_Y) * χ(X, M)`.
* `AlgebraicGeometry.hasFiniteCohom_pullback_fst_of_twoAffineCover` and
  `AlgebraicGeometry.eulerChar_pullback_fst_of_twoAffineCover`: convenient projections of the main
  theorem.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry Opposite
open TensorProduct Scheme.Modules TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace AlgebraicGeometry

universe u

section TwoChartKunnethTheorem

variable (k : Type u) [Field k]

/-- On a scheme covered by two affine opens with affine intersection, the inclusion of each open
and of their intersection is an affine morphism. -/
theorem isAffineHom_ι_of_twoAffineCover {Y : Scheme.{u}} {W₀ W₁ : Y.Opens}
    (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁) (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁))
    (hcov : W₀ ⊔ W₁ = ⊤) :
    IsAffineHom W₀.ι ∧ IsAffineHom W₁.ι ∧ IsAffineHom (W₀ ⊓ W₁).ι := by
  have mkAff : ∀ {W : Y.Opens}, IsAffineOpen (W ⊓ W₀) → IsAffineOpen (W ⊓ W₁) →
      IsAffineHom W.ι := fun {W} h0 h1 ↦
    isAffineHom_of_forall_exists_isAffineOpen W.ι fun x ↦ by
      have hx : x ∈ (W₀ ⊔ W₁ : Y.Opens) := by rw [hcov]; trivial
      rcases hx with hx₀ | hx₁
      · exact ⟨W₀, hx₀, hW₀, (W.ι.isAffineOpen_iff_of_isOpenImmersion).1 (by
          simpa [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm] using h0)⟩
      · exact ⟨W₁, hx₁, hW₁, (W.ι.isAffineOpen_iff_of_isOpenImmersion).1 (by
          simpa [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm] using h1)⟩
  refine ⟨mkAff (by simpa using hW₀) hW₀₁,
    mkAff (by simpa [inf_comm] using hW₀₁) (by simpa using hW₁),
    mkAff (by simpa [inf_comm, inf_assoc] using hW₀₁) (by simpa [inf_assoc] using hW₀₁)⟩

/-- In a pullback square `Z = X ×_{Spec k} Y`, the intersection `p₁⁻¹ V ∩ p₂⁻¹ W` of preimages of
affine opens `V ⊆ X` and `W ⊆ Y` is affine. -/
theorem isAffineOpen_preimage_inf_of_isPullback {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {V : X.Opens} (hV : IsAffineOpen V) {W : Y.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ W) := by
  have hpb := Scheme.Hom.isPullback_resLE H (US := (⊤ : (Spec (.of k)).Opens))
    (UT := W) (UX := V) (UY := p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ W) (by simp) (by simp) rfl
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  have : IsAffine (⊤ : (Spec (.of k)).Opens).toScheme := isAffineOpen_top (Spec (.of k))
  have : IsAffine (Limits.pullback ((X ↘ Spec (.of k)).resLE ⊤ V (by simp))
      ((Y ↘ Spec (.of k)).resLE ⊤ W (by simp))) := inferInstance
  exact IsAffine.of_isIso hpb.isoPullback.hom

private lemma openPushRestrict_preimage_eq {X Y Z : Scheme.{u}} {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (V : X.Opens) (W : Y.Opens) :
    (p₂ ⁻¹ᵁ W).ι ''ᵁ ((p₂ ⁻¹ᵁ W).ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V)) = p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

private lemma baseRing_appLE_eq {A B : Scheme.{u}} [Scheme.Over A (Spec (.of k))]
    [Scheme.Over B (Spec (.of k))] (f : A ⟶ B) [Scheme.Hom.IsOver f (Spec (.of k))]
    {U : B.Opens} {V : A.Opens} (h : V ≤ f ⁻¹ᵁ U) (c : k) :
    f.appLE U V h ((B.baseRingToStructurePresheaf k).app (op U) c) =
      (A.baseRingToStructurePresheaf k).app (op V) c := by
  have hhom : (B.baseRingToStructurePresheaf k).app (op U) ≫ f.appLE U V h =
      (A.baseRingToStructurePresheaf k).app (op V) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
    have hcomp : (B ↘ Spec (.of k)).appLE ⊤ U le_top ≫ f.appLE U V h =
        (f ≫ B ↘ Spec (.of k)).appLE ⊤ V le_top :=
      Scheme.Hom.appLE_comp_appLE f (B ↘ Spec (.of k)) ⊤ U V le_top h
    have hw : (f ≫ B ↘ Spec (.of k)).appLE ⊤ V le_top =
        (A ↘ Spec (.of k)).appLE ⊤ V le_top := by
      rw [HomIsOver.comp_over]
    rw [hcomp, hw]
  exact ConcreteCategory.congr_hom hhom c

private def openPushRestrictCast {Z : Scheme.{u}} (N : Z.Modules) (U V : Z.Opens)
    (hEq : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V ⊓ U) (s : Γ(N, V ⊓ U)) :
    Γ(openPushRestrict U N, V) :=
  N.presheaf.map (eqToHom hEq).op s

private lemma openPushRestrictCast_add {Z : Scheme.{u}} (N : Z.Modules) (U V : Z.Opens)
    (hEq : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V ⊓ U) (s₁ s₂ : Γ(N, V ⊓ U)) :
    openPushRestrictCast N U V hEq (s₁ + s₂) =
      openPushRestrictCast N U V hEq s₁ + openPushRestrictCast N U V hEq s₂ :=
  map_add (N.presheaf.map (eqToHom hEq).op).hom s₁ s₂

private lemma openPushRestrictCast_smul {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of k))]
    (N : Z.Modules) (U V : Z.Opens) (hEq : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V ⊓ U)
    (c : k) (s : Γ(N, V ⊓ U)) :
    let _ := sectionsBaseModule k (openPushRestrict U N) V
    openPushRestrictCast N U V hEq ((Z.baseRingToStructurePresheaf k).app (op (V ⊓ U)) c • s) =
      c • openPushRestrictCast N U V hEq s := by
  let _ := sectionsBaseModule k (openPushRestrict U N) V
  have hle : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) ≤ V := Set.image_preimage_subset U.ι V.1
  have hU : (U.ι.app V ≫ (U.ι.appIso (U.ι ⁻¹ᵁ V)).inv)
      ((Z.baseRingToStructurePresheaf k).app (op V) c) =
      Z.presheaf.map (homOfLE hle).op
        ((Z.baseRingToStructurePresheaf k).app (op V) c) :=
    ConcreteCategory.congr_hom (U.ι.app_appIso_inv V) _
  change N.presheaf.map (eqToHom hEq).op
      ((Z.baseRingToStructurePresheaf k).app (op (V ⊓ U)) c • s) =
    ((U.ι.app V ≫ (U.ι.appIso (U.ι ⁻¹ᵁ V)).inv)
      ((Z.baseRingToStructurePresheaf k).app (op V) c)) •
      N.presheaf.map (eqToHom hEq).op s
  rw [N.map_smul, hU]
  congr 1
  have h1 := ConcreteCategory.congr_hom
    ((Z.baseRingToStructurePresheaf k).naturality (eqToHom hEq).op) c
  have h2 := ConcreteCategory.congr_hom
    ((Z.baseRingToStructurePresheaf k).naturality (homOfLE hle).op) c
  exact h1.symm.trans h2

/-- Componentwise `k`-linear map
`Γ(Y, W) ⊗_k Γ(M, V) ⟶ Γ(openPushRestrict (p₂⁻¹ W) (p₁^* M), p₁⁻¹ V)`
defined uniformly for all opens `V ⊆ X` and `W ⊆ Y`. -/
@[irreducible]
private def openPushRestrictSectionsApp {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (M : X.Modules) (V : X.Opens) (W : Y.Opens) :
    (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W)) ⊗
        (((sectionsBasePresheafFunctor k).obj M).obj (op V)) ⟶
      ((sectionsBasePresheafFunctor k).obj
        (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M))).obj
        (op (p₁ ⁻¹ᵁ V)) :=
  let N := (Scheme.Modules.pullback p₁).obj M
  let U := p₂ ⁻¹ᵁ W
  let UV := p₁ ⁻¹ᵁ V ⊓ U
  let hUV : U.ι ''ᵁ (U.ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V)) = UV := openPushRestrict_preimage_eq V W
  let _ := sectionsBaseModule k (𝟙_ Y.Modules) W
  let _ := sectionsBaseModule k M V
  let _ := sectionsBaseModule k (openPushRestrict U N) (p₁ ⁻¹ᵁ V)
  let bil : Γ(𝟙_ Y.Modules, W) →ₗ[k]
      Γ(M, V) →ₗ[k] Γ(openPushRestrict U N, p₁ ⁻¹ᵁ V) :=
    { toFun := fun r ↦
        { toFun := fun m ↦
            openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
              (p₂.appLE W UV inf_le_right r • p₁.pullbackSectionsLE M V UV inf_le_left m)
          map_add' m₁ m₂ := by
            rw [map_add, smul_add, openPushRestrictCast_add]
          map_smul' c m := by
            simp only [RingHom.id_apply]
            have h1 : p₁.pullbackSectionsLE M V UV inf_le_left
                ((X.baseRingToStructurePresheaf k).app (op V) c • m) =
                (Z.baseRingToStructurePresheaf k).app (op UV) c •
                  p₁.pullbackSectionsLE M V UV inf_le_left m := by
              rw [map_smulₛₗ, baseRing_appLE_eq k p₁ inf_le_left c]
            change openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
                (p₂.appLE W UV inf_le_right r •
                  p₁.pullbackSectionsLE M V UV inf_le_left
                    ((X.baseRingToStructurePresheaf k).app (op V) c • m)) =
              c • openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
                (p₂.appLE W UV inf_le_right r • p₁.pullbackSectionsLE M V UV inf_le_left m)
            rw [h1, smul_comm, openPushRestrictCast_smul k N U (p₁ ⁻¹ᵁ V) hUV c] }
      map_add' r₁ r₂ := LinearMap.ext fun m ↦ by
        have hadd : p₂.appLE W UV inf_le_right (r₁ + r₂) =
            p₂.appLE W UV inf_le_right r₁ + p₂.appLE W UV inf_le_right r₂ :=
          map_add (p₂.appLE W UV inf_le_right).hom r₁ r₂
        change openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
            (p₂.appLE W UV inf_le_right (r₁ + r₂) • p₁.pullbackSectionsLE M V UV inf_le_left m) =
          openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
              (p₂.appLE W UV inf_le_right r₁ • p₁.pullbackSectionsLE M V UV inf_le_left m) +
            openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
              (p₂.appLE W UV inf_le_right r₂ • p₁.pullbackSectionsLE M V UV inf_le_left m)
        rw [hadd, add_smul, openPushRestrictCast_add]
      map_smul' c r := LinearMap.ext fun m ↦ by
        simp only [RingHom.id_apply]
        let r' : Γ(Y, W) := r
        have h1 : p₂.appLE W UV inf_le_right
            ((Y.baseRingToStructurePresheaf k).app (op W) c * r') =
            (Z.baseRingToStructurePresheaf k).app (op UV) c * p₂.appLE W UV inf_le_right r' := by
          rw [map_mul, baseRing_appLE_eq k p₂ inf_le_right c]
        change openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
            (p₂.appLE W UV inf_le_right
              ((Y.baseRingToStructurePresheaf k).app (op W) c * r') •
                p₁.pullbackSectionsLE M V UV inf_le_left m) =
          c • openPushRestrictCast N U (p₁ ⁻¹ᵁ V) hUV
            (p₂.appLE W UV inf_le_right r' • p₁.pullbackSectionsLE M V UV inf_le_left m)
        rw [h1, mul_smul, openPushRestrictCast_smul k N U (p₁ ⁻¹ᵁ V) hUV c] }
  ModuleCat.ofHom (TensorProduct.lift bil)

private lemma openPushRestrictSectionsApp_tmul {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (M : X.Modules) (V : X.Opens) (W : Y.Opens)
    (r : ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W))
    (m : ((sectionsBasePresheafFunctor k).obj M).obj (op V)) :
    openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W (r ⊗ₜ[k] m) =
      ((Scheme.Modules.pullback p₁).obj M).presheaf.map
        (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V W)).op
        (p₂.appLE W (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ W) inf_le_right r •
          p₁.pullbackSectionsLE M V (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ W) inf_le_left m) := by
  unfold openPushRestrictSectionsApp
  rfl

/-- Morphism of presheaves of `k`-modules
`Γ(Y, W) ⊗_k Γ(M, -) ⟶ Γ(openPushRestrict (p₂⁻¹ W) (p₁^* M), p₁⁻¹ -)`. -/
private def openPushRestrictSectionsMap {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (M : X.Modules) (W : Y.Opens) :
    (sectionsBasePresheafFunctor k).obj M ⋙
        (curriedTensor (ModuleCat.{u} k)).obj
          (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W)) ⟶
      (Opens.map p₁.base).op ⋙
        (sectionsBasePresheafFunctor k).obj
          (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M)) where
  app V := openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V.unop W
  naturality V V' i := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r m
    let r' : Γ(Y, W) := r
    let m' : Γ(M, V.unop) := m
    let N := (Scheme.Modules.pullback p₁).obj M
    have hL :
        ((((curriedTensor (ModuleCat.{u} k)).obj
              (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W))).map
            (((sectionsBasePresheafFunctor k).obj M).map i) ≫
          openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V'.unop W) : _ ⟶ _)
          (r ⊗ₜ[k] m) =
        N.presheaf.map
          (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V'.unop W)).op
          (p₂.appLE W (p₁ ⁻¹ᵁ V'.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_right r' •
            p₁.pullbackSectionsLE M V'.unop (p₁ ⁻¹ᵁ V'.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_left
              (M.presheaf.map i m')) := by
      rw [ModuleCat.comp_apply]
      have hw : (((curriedTensor (ModuleCat.{u} k)).obj
            (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W))).map
          (((sectionsBasePresheafFunctor k).obj M).map i)) (r ⊗ₜ[k] m) =
          r ⊗ₜ[k] (((sectionsBasePresheafFunctor k).obj M).map i m) :=
        ModuleCat.MonoidalCategory.whiskerLeft_apply _ _ r m
      rw [hw, openPushRestrictSectionsApp_tmul]
      rfl
    have hle : (p₂ ⁻¹ᵁ W).ι ''ᵁ ((p₂ ⁻¹ᵁ W).ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V'.unop)) ≤
        (p₂ ⁻¹ᵁ W).ι ''ᵁ ((p₂ ⁻¹ᵁ W).ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V.unop)) := by
      rw [openPushRestrict_preimage_eq, openPushRestrict_preimage_eq]
      exact inf_le_inf_right _ (p₁.preimage_mono i.unop.le)
    have hR :
        ((openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V.unop W ≫
          ((sectionsBasePresheafFunctor k).obj (openPushRestrict (p₂ ⁻¹ᵁ W) N)).map
            ((Opens.map p₁.base).op.map i)) : _ ⟶ _) (r ⊗ₜ[k] m) =
        N.presheaf.map (homOfLE hle).op
          (N.presheaf.map
            (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V.unop W)).op
            (p₂.appLE W (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_right r' •
              p₁.pullbackSectionsLE M V.unop (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_left m')) := by
      rw [ModuleCat.comp_apply, openPushRestrictSectionsApp_tmul]
      rfl
    have hmid :
        N.presheaf.map
          (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V'.unop W)).op
          (p₂.appLE W (p₁ ⁻¹ᵁ V'.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_right r' •
            p₁.pullbackSectionsLE M V'.unop (p₁ ⁻¹ᵁ V'.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_left
              (M.presheaf.map i m')) =
        N.presheaf.map (homOfLE hle).op
          (N.presheaf.map
            (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V.unop W)).op
            (p₂.appLE W (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_right r' •
              p₁.pullbackSectionsLE M V.unop (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_left m')) := by
      rw [← N.presheaf.map_comp_apply, ← op_comp, N.map_smul, N.map_smul]
      congr 1
      · simp only [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
      · rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
          ← Quiver.Hom.op_unop i, ← Scheme.Hom.pullbackSections_restrict]
        dsimp only [N]
        rw [← ((Scheme.Modules.pullback p₁).obj M).presheaf.map_comp_apply,
          ← ((Scheme.Modules.pullback p₁).obj M).presheaf.map_comp_apply,
          ← ((Scheme.Modules.pullback p₁).obj M).presheaf.map_comp_apply]
        rfl
    exact (hL.trans hmid).trans hR.symm

/-- Naturality of `openPushRestrictSectionsMap` under restriction `W' ≤ W` on `Y`. -/
private lemma openPushRestrictSectionsMap_resY {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (M : X.Modules) {W' W : Y.Opens} (hW'W : W' ≤ W) :
    Functor.whiskerLeft ((sectionsBasePresheafFunctor k).obj M)
        ((curriedTensor (ModuleCat.{u} k)).map
          (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
            (homOfLE hW'W).op)) ≫
        openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W' =
      openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W ≫
        Functor.whiskerLeft (Opens.map p₁.base).op
          ((sectionsBasePresheafFunctor k).map
            (openPushRestrictRes (p₂.preimage_mono hW'W)
              ((Scheme.Modules.pullback p₁).obj M))) := by
  ext V : 2
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r m
  let r' : Γ(Y, W) := r
  let m' : Γ(M, V.unop) := m
  let N := (Scheme.Modules.pullback p₁).obj M
  have hL :
      ((((curriedTensor (ModuleCat.{u} k)).map
            (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map (homOfLE hW'W).op)).app
          (((sectionsBasePresheafFunctor k).obj M).obj V) ≫
        openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V.unop W') : _ ⟶ _)
        (r ⊗ₜ[k] m) =
      N.presheaf.map
        (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V.unop W')).op
        (p₂.appLE W' (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W') inf_le_right
            (Y.presheaf.map (homOfLE hW'W).op r') •
          p₁.pullbackSectionsLE M V.unop (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W') inf_le_left m') := by
    rw [ModuleCat.comp_apply]
    have hw : (((curriedTensor (ModuleCat.{u} k)).map
          (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map (homOfLE hW'W).op)).app
        (((sectionsBasePresheafFunctor k).obj M).obj V)) (r ⊗ₜ[k] m) =
        (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map (homOfLE hW'W).op r) ⊗ₜ[k] m :=
      ModuleCat.MonoidalCategory.whiskerRight_apply _ _ r m
    rw [hw, openPushRestrictSectionsApp_tmul]
    rfl
  have hle : (p₂ ⁻¹ᵁ W').ι ''ᵁ ((p₂ ⁻¹ᵁ W').ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V.unop)) ≤
      (p₂ ⁻¹ᵁ W).ι ''ᵁ ((p₂ ⁻¹ᵁ W).ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V.unop)) := by
    rw [openPushRestrict_preimage_eq, openPushRestrict_preimage_eq]
    exact inf_le_inf_left _ (p₂.preimage_mono hW'W)
  have hR :
      ((openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V.unop W ≫
        ((sectionsBasePresheafFunctor k).map
          (openPushRestrictRes (p₂.preimage_mono hW'W) N)).app (op (p₁ ⁻¹ᵁ V.unop))) : _ ⟶ _)
        (r ⊗ₜ[k] m) =
      N.presheaf.map (homOfLE hle).op
        (N.presheaf.map
          (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V.unop W)).op
          (p₂.appLE W (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_right r' •
            p₁.pullbackSectionsLE M V.unop (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_left m')) := by
    rw [ModuleCat.comp_apply, openPushRestrictSectionsApp_tmul]
    exact ConcreteCategory.congr_hom
      (openPushRestrictRes_app (p₂.preimage_mono hW'W) N (p₁ ⁻¹ᵁ V.unop)) _
  have hmid :
      N.presheaf.map
        (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V.unop W')).op
        (p₂.appLE W' (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W') inf_le_right
            (Y.presheaf.map (homOfLE hW'W).op r') •
          p₁.pullbackSectionsLE M V.unop (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W') inf_le_left m') =
      N.presheaf.map (homOfLE hle).op
        (N.presheaf.map
          (eqToHom (openPushRestrict_preimage_eq (p₁ := p₁) (p₂ := p₂) V.unop W)).op
          (p₂.appLE W (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_right r' •
            p₁.pullbackSectionsLE M V.unop (p₁ ⁻¹ᵁ V.unop ⊓ p₂ ⁻¹ᵁ W) inf_le_left m')) := by
    rw [← N.presheaf.map_comp_apply, ← op_comp, N.map_smul, N.map_smul]
    congr 1
    · simp only [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    · rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← N.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply]
      rfl
  exact (hL.trans hmid).trans hR.symm

/-- On affine opens `V ⊆ X` and `W ⊆ Y`, `openPushRestrictSectionsApp` is an isomorphism. -/
private lemma isIso_openPushRestrictSectionsApp {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    (M : X.Modules) [M.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)
    {W : Y.Opens} (hW : IsAffineOpen W) :
    IsIso (openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W) := by
  let N := (Scheme.Modules.pullback p₁).obj M
  let U := p₂ ⁻¹ᵁ W
  let UV := p₁ ⁻¹ᵁ V ⊓ U
  let hUV : U.ι ''ᵁ (U.ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V)) = UV := openPushRestrict_preimage_eq V W
  let M_Y := ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W)
  let M_X := ((sectionsBasePresheafFunctor k).obj M).obj (op V)
  let toMY : Γ(Y, W) → M_Y := id
  let toMX : Γ(M, V) → M_X := id
  let _ := sectionsBaseModule k (𝟙_ Y.Modules) W
  let _ : Module k Γ(Y, W) := sectionsBaseModule k (𝟙_ Y.Modules) W
  let _ := sectionsBaseModule k M V
  let _ := sectionsBaseModule k (openPushRestrict U N) (p₁ ⁻¹ᵁ V)
  let R₀ := Γ(Spec (.of k), ⊤)
  let eK : k ≃+* R₀ := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have hWtop : W ≤ (Y ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) := le_top
  have hVtop : V ≤ (X ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) := le_top
  let _ : Algebra R₀ Γ(Y, W) := ((Y ↘ Spec (.of k)).appLE ⊤ W hWtop).hom.toAlgebra
  let _ : Algebra R₀ Γ(X, V) := ((X ↘ Spec (.of k)).appLE ⊤ V hVtop).hom.toAlgebra
  let _ : Algebra Γ(Y, W) Γ(Z, UV) := (p₂.appLE W UV inf_le_right).hom.toAlgebra
  let _ : Module R₀ Γ(M, V) := Module.compHom _ (algebraMap R₀ Γ(X, V))
  let _ : Module Γ(Y, W) Γ(N, UV) := Module.compHom _ (algebraMap Γ(Y, W) Γ(Z, UV))
  let _ : Module R₀ Γ(N, UV) := Module.compHom _ (algebraMap R₀ Γ(Y, W))
  have _ : IsScalarTower R₀ Γ(X, V) Γ(M, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower Γ(Y, W) Γ(Z, UV) Γ(N, UV) := .of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower R₀ Γ(Y, W) Γ(N, UV) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hbc : IsBaseChange Γ(Y, W) (Scheme.Hom.pullbackSectionsLEBaseLinear p₁ M H.toCommSq
      (W := (⊤ : (Spec (.of k)).Opens)) (W' := W) hWtop (UX := V) hVtop
      (UY := UV) inf_le_left inf_le_right) :=
    Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear p₁ M H (isAffineOpen_top _) hW hWtop
      hVtop hV rfl
  have hY_smul (c : k) (r : Γ(Y, W)) :
      (Y.baseRingToStructurePresheaf k).app (op W) c * r = eK c • r := by
    change ((Y.baseRingToStructurePresheaf k).app (op W)).hom c * r =
      ((Y ↘ Spec (.of k)).appLE ⊤ W hWtop).hom ((Scheme.ΓSpecIso (.of k)).inv c) * r
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    rfl
  have hM_smul (c : k) (m : Γ(M, V)) :
      (X.baseRingToStructurePresheaf k).app (op V) c • m = eK c • m := by
    change ((X.baseRingToStructurePresheaf k).app (op V)).hom c • m =
      ((X ↘ Spec (.of k)).appLE ⊤ V hVtop).hom ((Scheme.ΓSpecIso (.of k)).inv c) • m
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    rfl
  let T := (M_Y : Type u) ⊗[k] (M_X : Type u)
  let _ : Module R₀ T := Module.compHom T eK.symm.toRingHom
  let bwdT : Γ(Y, W) ⊗[R₀] Γ(M, V) →+ T :=
    (TensorProduct.lift
      { toFun := fun (r : Γ(Y, W)) ↦
          { toFun := fun (m : Γ(M, V)) ↦ toMY r ⊗ₜ[k] toMX m
            map_add' m₁ m₂ := tmul_add _ _ _
            map_smul' c m := by
              have hc : toMX (c • m) = (eK.symm c : k) • toMX m := by
                change c • m = (X.baseRingToStructurePresheaf k).app (op V) (eK.symm c) • m
                rw [hM_smul, eK.apply_symm_apply]
              change toMY r ⊗ₜ[k] toMX (c • m) =
                (eK.symm c : k) • (toMY r ⊗ₜ[k] toMX m)
              rw [hc, TensorProduct.tmul_smul] }
        map_add' r₁ r₂ := LinearMap.ext fun m ↦ add_tmul _ _ _
        map_smul' c r := LinearMap.ext fun m ↦ by
          have hr : toMY (c • r) = (eK.symm c : k) • toMY r := by
            change c • r = (Y.baseRingToStructurePresheaf k).app (op W) (eK.symm c) * r
            rw [hY_smul, eK.apply_symm_apply]
          change toMY (c • r) ⊗ₜ[k] toMX m =
            (eK.symm c : k) • (toMY r ⊗ₜ[k] toMX m)
          rw [hr, TensorProduct.smul_tmul'] }).toAddMonoidHom
  let toN : ((sectionsBasePresheafFunctor k).obj (openPushRestrict U N)).obj (op (p₁ ⁻¹ᵁ V)) →+
      Γ(N, U.ι ''ᵁ (U.ι ⁻¹ᵁ (p₁ ⁻¹ᵁ V))) := AddMonoidHom.id _
  let invMap : ((sectionsBasePresheafFunctor k).obj (openPushRestrict U N)).obj (op (p₁ ⁻¹ᵁ V)) →+
      T :=
    bwdT.comp (hbc.equiv.symm.toAddMonoidHom.comp
      ((N.presheaf.map (eqToHom hUV.symm).op).hom.comp toN))
  have htmul (r : Γ(Y, W)) (m : Γ(M, V)) :
      p₂.appLE W UV inf_le_right r • p₁.pullbackSectionsLE M V UV inf_le_left m =
        hbc.equiv (r ⊗ₜ[R₀] m) := by
    rw [hbc.equiv_tmul, Scheme.Hom.pullbackSectionsLEBaseLinear_apply]
    rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun x ↦ ?_, fun s ↦ ?_⟩
  · induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [(openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W).hom.map_add,
        invMap.map_add, ha, hb]
    | tmul r m =>
      let r' : Γ(Y, W) := r
      let m' : Γ(M, V) := m
      change bwdT (hbc.equiv.symm (N.presheaf.map (eqToHom hUV.symm).op
          (openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W (r ⊗ₜ[k] m)))) = r ⊗ₜ[k] m
      rw [openPushRestrictSectionsApp_tmul, ← N.presheaf.map_comp_apply]
      have hid : (eqToHom hUV).op ≫ (eqToHom hUV.symm).op = 𝟙 _ := Subsingleton.elim _ _
      rw [hid, N.presheaf.map_id, ConcreteCategory.id_apply]
      change bwdT (hbc.equiv.symm
          (p₂.appLE W UV inf_le_right r' • p₁.pullbackSectionsLE M V UV inf_le_left m')) =
        toMY r' ⊗ₜ[k] toMX m'
      rw [htmul r' m', hbc.equiv.symm_apply_apply]
      rfl
  · let y : Γ(N, UV) := N.presheaf.map (eqToHom hUV.symm).op (toN s)
    obtain ⟨z, hz⟩ := hbc.equiv.surjective y
    have hinv : N.presheaf.map (eqToHom hUV).op y = toN s := by
      dsimp only [y]
      rw [← N.presheaf.map_comp_apply]
      have hid : (eqToHom hUV.symm).op ≫ (eqToHom hUV).op = 𝟙 _ := Subsingleton.elim _ _
      rw [hid, N.presheaf.map_id, ConcreteCategory.id_apply]
    change openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W (bwdT (hbc.equiv.symm y)) =
      toN s
    rw [← hinv, ← hz, hbc.equiv.symm_apply_apply]
    clear hz hinv y s
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [bwdT.map_add, (openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W).hom.map_add,
        hbc.equiv.map_add, (N.presheaf.map (eqToHom hUV).op).hom.map_add, ha, hb]
      rfl
    | tmul r m =>
      change openPushRestrictSectionsApp k (p₁ := p₁) (p₂ := p₂) M V W (toMY r ⊗ₜ[k] toMX m) =
        N.presheaf.map (eqToHom hUV).op (hbc.equiv (r ⊗ₜ[R₀] m))
      rw [openPushRestrictSectionsApp_tmul, ← htmul r m]
      rfl

private lemma isIso_cechComplexFunctor_map_openPushRestrictSectionsMap {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (M : X.Modules) [M.IsQuasicoherent] {W : Y.Opens} (hW : IsAffineOpen W) :
    IsIso ((cechComplexFunctor U).map
      (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W)) := by
  have (n : ℕ) :
      IsIso (((cechComplexFunctor U).map
        (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W)).f n) := by
    let φ (a : Fin (n + 1) → ι) :=
      (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W).app (op (∏ᶜ fun j ↦ U (a j)))
    have (a : Fin (n + 1) → ι) : IsIso (φ a) :=
      isIso_openPushRestrictSectionsApp k H M
        (CompleteLattice.finite_product_of_forall_finset_inf U hU a) hW
    have e : ((cechComplexFunctor U).map
          (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W)).f n =
        Limits.Pi.map φ :=
      Pi.hom_ext _ _ fun a ↦ (cechComplexFunctor_map_f_π U _ _ n a).trans (Pi.map_π φ a).symm
    rw [e]
    exact Pi.map_isIso φ
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Commutation isomorphism `V ⊗_k Č(U, P) ≅ Č(U, V ⊗_k P)` for a `k`-module `V`. -/
@[irreducible]
private def lTensorCechMapIso {ι : Type u} [Finite ι] {C : Type*} [Category* C]
    [HasFiniteProducts C] (U : ι → C) (V : ModuleCat.{u} k) (P : Cᵒᵖ ⥤ ModuleCat.{u} k) :
    (((curriedTensor (ModuleCat.{u} k)).obj V).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj P) ≅
      (cechComplexFunctor U).obj (P ⋙ (curriedTensor (ModuleCat.{u} k)).obj V) :=
  have : Module.Flat k V := Module.Flat.of_free
  (cechComplexFunctorMapIso U ((curriedTensor (ModuleCat.{u} k)).obj V)).app P

/-- Projection formula for `lTensorCechMapIso`. -/
private lemma lTensorCechMapIso_hom_f_π {ι : Type u} [Finite ι] {C : Type*} [Category* C]
    [HasFiniteProducts C] (U : ι → C) (V : ModuleCat.{u} k) (P : Cᵒᵖ ⥤ ModuleCat.{u} k)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    (lTensorCechMapIso k U V P).hom.f n ≫ Pi.π _ a =
      ((curriedTensor (ModuleCat.{u} k)).obj V).map
        (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a) := by
  unfold lTensorCechMapIso
  exact cechComplexFunctorMapIso_hom_app_f_π U _ P n a

/-- Naturality of `lTensorCechMapIso` in a morphism `φ : V ⟶ V'` of `k`-modules. -/
private lemma lTensorCechMapIso_naturality {ι : Type u} [Finite ι] {C : Type*} [Category* C]
    [HasFiniteProducts C] (U : ι → C) {V V' : ModuleCat.{u} k} (φ : V ⟶ V')
    (P : Cᵒᵖ ⥤ ModuleCat.{u} k) :
    (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} k)).map φ) _).app
        ((cechComplexFunctor U).obj P) ≫ (lTensorCechMapIso k U V' P).hom =
      (lTensorCechMapIso k U V P).hom ≫
        (cechComplexFunctor U).map
          (Functor.whiskerLeft P ((curriedTensor (ModuleCat.{u} k)).map φ)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ Pi.hom_ext _ _ fun a ↦ ?_
  have hG := lTensorCechMapIso_hom_f_π k U V' P n a
  have hF := lTensorCechMapIso_hom_f_π k U V P n a
  have hM := cechComplexFunctor_map_f_π U (P ⋙ (curriedTensor (ModuleCat.{u} k)).obj V)
    (Functor.whiskerLeft P ((curriedTensor (ModuleCat.{u} k)).map φ)) n a
  have hτ := (((curriedTensor (ModuleCat.{u} k)).map φ).naturality
    (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a)).symm
  exact ((HomologicalComplex.comp_f _ _ n =≫ _).trans <|
    (Category.assoc _ _ _).trans <| (_ ≫= hG).trans hτ).trans <|
    (hF.symm =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= hM.symm).trans <| (Category.assoc _ _ _).symm.trans
      ((HomologicalComplex.comp_f _ _ n).symm =≫ _)

/-- Isomorphism between `Γ(Y, W) ⊗_k Č(U_X, M)` and `Č(p₁⁻¹ U_X, (p₂⁻¹ W)_* (p₁^* M)|_{p₂⁻¹ W})`
in `CochainComplex (ModuleCat.{u} k) ℕ`. -/
@[irreducible]
private def lTensorCechIso {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (M : X.Modules) [M.IsQuasicoherent] {W : Y.Opens} (hW : IsAffineOpen W) :
    (((curriedTensor (ModuleCat.{u} k)).obj
        (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W))).mapHomologicalComplex
        _).obj ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor k).obj M)) ≅
      (cechComplexFunctor fun i ↦ p₁ ⁻¹ᵁ U i).obj
        ((sectionsBasePresheafFunctor k).obj
          (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M))) :=
  have := isIso_cechComplexFunctor_map_openPushRestrictSectionsMap k H U hU M hW
  lTensorCechMapIso k U (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W))
      ((sectionsBasePresheafFunctor k).obj M) ≪≫
    asIso ((cechComplexFunctor U).map
      (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W)) ≪≫
    (cechComplexCompIso (Opens.map p₁.base) U _
      fun _ _ ↦ inferInstance).symm

/-- Compatibility of `lTensorCechIso` with restricting `W' ≤ W` on `Y`. -/
private lemma lTensorCechIso_naturality_res {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (M : X.Modules) [M.IsQuasicoherent] {W' W : Y.Opens} (hW'W : W' ≤ W)
    (hW' : IsAffineOpen W') (hW : IsAffineOpen W) :
    (NatTrans.mapHomologicalComplex
          ((curriedTensor (ModuleCat.{u} k)).map
            (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
              (homOfLE hW'W).op)) _).app
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor k).obj M)) ≫
      (lTensorCechIso k H U hU M hW').hom =
      (lTensorCechIso k H U hU M hW).hom ≫
        (cechComplexFunctor fun i ↦ p₁ ⁻¹ᵁ U i).map
          ((sectionsBasePresheafFunctor k).map
            (openPushRestrictRes (p₂.preimage_mono hW'W)
              ((Scheme.Modules.pullback p₁).obj M))) := by
  have h1 := lTensorCechMapIso_naturality k U
    (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map (homOfLE hW'W).op)
    ((sectionsBasePresheafFunctor k).obj M)
  have h2 :
      (cechComplexFunctor U).map
          (Functor.whiskerLeft ((sectionsBasePresheafFunctor k).obj M)
            ((curriedTensor (ModuleCat.{u} k)).map
              (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map (homOfLE hW'W).op))) ≫
        (cechComplexFunctor U).map
          (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W') =
      (cechComplexFunctor U).map
          (openPushRestrictSectionsMap k (p₁ := p₁) (p₂ := p₂) M W) ≫
        (cechComplexFunctor U).map
          (Functor.whiskerLeft (Opens.map p₁.base).op
            ((sectionsBasePresheafFunctor k).map
              (openPushRestrictRes (p₂.preimage_mono hW'W)
                ((Scheme.Modules.pullback p₁).obj M)))) := by
    have h := congrArg (cechComplexFunctor U).map
      (openPushRestrictSectionsMap_resY k (p₁ := p₁) (p₂ := p₂) M hW'W)
    exact ((Functor.map_comp _ _ _).symm.trans h).trans (Functor.map_comp _ _ _)
  have h3 := cechComplexFunctor_map_comp_cechComplexCompIso_hom (Opens.map p₁.base) U _
    (fun _ _ ↦ inferInstance)
    ((sectionsBasePresheafFunctor k).map
      (openPushRestrictRes (p₂.preimage_mono hW'W) ((Scheme.Modules.pullback p₁).obj M)))
  have h3inv :
      (cechComplexFunctor U).map
          (Functor.whiskerLeft (Opens.map p₁.base).op
            ((sectionsBasePresheafFunctor k).map
              (openPushRestrictRes (p₂.preimage_mono hW'W)
                ((Scheme.Modules.pullback p₁).obj M)))) ≫
        (cechComplexCompIso (Opens.map p₁.base) U
          ((sectionsBasePresheafFunctor k).obj
            (openPushRestrict (p₂ ⁻¹ᵁ W') ((Scheme.Modules.pullback p₁).obj M)))
          fun _ _ ↦ inferInstance).inv =
      (cechComplexCompIso (Opens.map p₁.base) U
          ((sectionsBasePresheafFunctor k).obj
            (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M)))
          fun _ _ ↦ inferInstance).inv ≫
        (cechComplexFunctor fun i ↦ p₁ ⁻¹ᵁ U i).map
          ((sectionsBasePresheafFunctor k).map
            (openPushRestrictRes (p₂.preimage_mono hW'W)
              ((Scheme.Modules.pullback p₁).obj M))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h3, Iso.inv_hom_id_assoc]
  unfold lTensorCechIso
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3inv]

/-- Leray acyclicity of `openPushRestrict (p₂⁻¹ W) (p₁^* M)` on preimages of affine intersections
from `X`. -/
private lemma subsingleton_cohomologyOn_openPushRestrict {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} (U_X : ι → X.Opens)
    (hU_X : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U_X))
    {W : Y.Opens} (hW : IsAffineOpen W) [IsAffineHom (p₂ ⁻¹ᵁ W).ι]
    (s : Finset ι) (hs : s.Nonempty) (q : ℕ) :
    Subsingleton (cohomologyOn
      (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M))
      (q + 1) (s.inf fun i ↦ p₁ ⁻¹ᵁ U_X i)) := by
  let N := (Scheme.Modules.pullback p₁).obj M
  have hVs : IsAffineOpen (s.inf U_X) := hU_X s hs
  have hinf : (s.inf fun i ↦ p₁ ⁻¹ᵁ U_X i) = p₁ ⁻¹ᵁ s.inf U_X :=
    (p₁.preimage_finset_inf s U_X).symm
  rw [hinf]
  let V := p₁ ⁻¹ᵁ s.inf U_X
  let UW := p₂ ⁻¹ᵁ W
  have hUcov : p₂ ⁻¹ᵁ W₀ ⊔ p₂ ⁻¹ᵁ W₁ = ⊤ := p₂.preimage_sup_eq_top hWcov
  have eOpen := cohomologyOnOpensRangeIso V.ι (openPushRestrict UW N) (q + 1)
  rw [Scheme.Opens.opensRange_ι] at eOpen
  have ePush := (restrictPushforwardIso UW.ι V).app (N.restrict UW.ι)
  let f : (UW.ι ⁻¹ᵁ V).toScheme ⟶ V.toScheme := UW.ι ∣_ V
  have _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict UW.ι V).flip inferInstance
  have hAffSrc : IsAffine (UW.ι ⁻¹ᵁ V).toScheme :=
    (UW.ι.isAffineOpen_iff_of_isOpenImmersion).1 (by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
      exact isAffineOpen_preimage_inf_of_isPullback k H hVs hW)
  have hV_aff : ∀ {W' : Y.Opens}, IsAffineOpen W' → IsAffineOpen (V.ι ⁻¹ᵁ (p₂ ⁻¹ᵁ W')) :=
    fun {W'} hW' ↦ (V.ι.isAffineOpen_iff_of_isOpenImmersion).1 (by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact isAffineOpen_preimage_inf_of_isPullback k H hVs hW')
  have hV_cov : V.ι ⁻¹ᵁ (p₂ ⁻¹ᵁ W₀) ⊔ V.ι ⁻¹ᵁ (p₂ ⁻¹ᵁ W₁) = ⊤ := V.ι.preimage_sup_eq_top hUcov
  have hsub := subsingleton_cohomology_pushforward_succ_of_isAffine_of_twoAffineCover f
    (hV_aff hW₀) (hV_aff hW₁) (by simpa only [← Scheme.Hom.preimage_inf] using hV_aff hW₀₁)
    hV_cov ((N.restrict UW.ι).restrict (UW.ι ⁻¹ᵁ V).ι) q
  have hsub' : Subsingleton (Cohomology ((openPushRestrict UW N).restrict V.ι) (q + 1)) :=
    (cohomologyBaseLinearEquivOfIso k ePush (q + 1)).toEquiv.subsingleton_congr.mpr hsub
  exact eOpen.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsub'

/-- Commutation isomorphism `V ⊗_k H^q(C) ≅ H^q(V ⊗_k C)` for a `k`-module `V`. -/
@[irreducible]
private def lTensorHomologyIso (V : ModuleCat.{u} k)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (q : ℕ) :
    ((curriedTensor (ModuleCat.{u} k)).obj V).obj (C.homology q) ≅
      ((((curriedTensor (ModuleCat.{u} k)).obj V).mapHomologicalComplex _).obj C).homology q :=
  have : Module.Flat k V := Module.Flat.of_free
  ((C.sc q).mapHomologyIso ((curriedTensor (ModuleCat.{u} k)).obj V)).symm

/-- Naturality of `lTensorHomologyIso` in a morphism `φ : V ⟶ V'` of `k`-modules. -/
private lemma lTensorHomologyIso_naturality {V V' : ModuleCat.{u} k} (φ : V ⟶ V')
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (q : ℕ) :
    (lTensorHomologyIso k V C q).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} k)).map φ) _).app C) q =
      ((curriedTensor (ModuleCat.{u} k)).map φ).app (C.homology q) ≫
        (lTensorHomologyIso k V' C q).hom := by
  have : Module.Flat k V := Module.Flat.of_free
  have : Module.Flat k V' := Module.Flat.of_free
  unfold lTensorHomologyIso
  exact (Iso.eq_comp_inv _).2
    ((Category.assoc _ _ _).trans
      (NatTrans.app_homology ((curriedTensor (ModuleCat.{u} k)).map φ) (C.sc q)).symm)

/-- The `k`-linear equivalence `Γ(Y, W) ⊗_k H^q(X, M) ≃ H^q(Z, openPushRestrict (p₂⁻¹ W) (p₁^* M))`
obtained from the Leray Čech comparison. -/
@[irreducible]
private def openCechTensorEquiv {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} [Finite ι] (U_X : ι → X.Opens)
    (hU_X : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U_X)) (hcov_X : ⨆ i, U_X i = ⊤)
    (W : Y.Opens) (hW : IsAffineOpen W) [IsAffineHom (p₂ ⁻¹ᵁ W).ι] (q : ℕ) :
    (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W)) ⊗[k]
        Cohomology M q ≃ₗ[k]
      Cohomology (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M)) q :=
  (TensorProduct.congr
      (LinearEquiv.refl k (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W)))
      (homologyCechComplexLinearEquiv U_X hU_X hcov_X M q).symm) ≪≫ₗ
    (lTensorHomologyIso k (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W))
      ((cechComplexFunctor U_X).obj ((sectionsBasePresheafFunctor k).obj M)) q).toLinearEquiv ≪≫ₗ
    (HomologicalComplex.homologyMapIso (lTensorCechIso k H U_X hU_X M hW) q).toLinearEquiv ≪≫ₗ
    homologyCechComplexLinearEquivOfLeray (fun i ↦ p₁ ⁻¹ᵁ U_X i) (p₁.iSup_preimage_eq_top hcov_X)
      (openPushRestrict (p₂ ⁻¹ᵁ W) ((Scheme.Modules.pullback p₁).obj M))
      (subsingleton_cohomologyOn_openPushRestrict k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hW) q

/-- Naturality of `openCechTensorEquiv` under open restriction `W' ≤ W` on `Y`. -/
private lemma openCechTensorEquiv_naturality {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} [Finite ι] (U_X : ι → X.Opens)
    (hU_X : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U_X)) (hcov_X : ⨆ i, U_X i = ⊤)
    {W' W : Y.Opens} (hW'W : W' ≤ W) (hW' : IsAffineOpen W') (hW : IsAffineOpen W)
    [IsAffineHom (p₂ ⁻¹ᵁ W').ι] [IsAffineHom (p₂ ⁻¹ᵁ W).ι] (q : ℕ)
    (x : (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W)) ⊗[k]
        Cohomology M q) :
    cohomologyMapBaseLinear k Z
        (openPushRestrictRes (p₂.preimage_mono hW'W) ((Scheme.Modules.pullback p₁).obj M)) q
        (openCechTensorEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X W hW q x) =
      openCechTensorEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X W' hW' q
        (LinearMap.rTensor (Cohomology M q)
          (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
            (homOfLE hW'W).op).hom x) := by
  let P_Y := (sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)
  let C := (cechComplexFunctor U_X).obj ((sectionsBasePresheafFunctor k).obj M)
  let N := (Scheme.Modules.pullback p₁).obj M
  let V_Z : ι → Z.Opens := fun i ↦ p₁ ⁻¹ᵁ U_X i
  unfold openCechTensorEquiv
  simp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  rw [← homologyCechComplexLinearEquivOfLeray_naturality V_Z (p₁.iSup_preimage_eq_top hcov_X)
    (subsingleton_cohomologyOn_openPushRestrict k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hW)
    (subsingleton_cohomologyOn_openPushRestrict k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hW')
    (openPushRestrictRes (p₂.preimage_mono hW'W) N) q]
  congr 1
  have heA : (((curriedTensor (ModuleCat.{u} k)).map (P_Y.map (homOfLE hW'W).op)).app
        (C.homology q))
        (TensorProduct.congr (LinearEquiv.refl k (P_Y.obj (op W)))
          (homologyCechComplexLinearEquiv U_X hU_X hcov_X M q).symm x) =
      TensorProduct.congr (LinearEquiv.refl k (P_Y.obj (op W')))
        (homologyCechComplexLinearEquiv U_X hU_X hcov_X M q).symm
        (LinearMap.rTensor (Cohomology M q) (P_Y.map (homOfLE hW'W).op).hom x) := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul r c =>
      rw [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearEquiv.refl_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      exact ModuleCat.MonoidalCategory.whiskerRight_apply (P_Y.map (homOfLE hW'W).op)
        (C.homology q) r _
  have hnatC := ((HomologicalComplex.homologyMap_comp _ _ q).symm.trans
      (congrArg (HomologicalComplex.homologyMap · q)
        (lTensorCechIso_naturality_res k H U_X hU_X M hW'W hW' hW))).trans
      (HomologicalComplex.homologyMap_comp _ _ q)
  have hnatT := lTensorHomologyIso_naturality k (P_Y.map (homOfLE hW'W).op) C q
  have hsq : ((lTensorHomologyIso k (P_Y.obj (op W)) C q).hom ≫
          (HomologicalComplex.homologyMapIso (lTensorCechIso k H U_X hU_X M hW) q).hom) ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor V_Z).map
          ((sectionsBasePresheafFunctor k).map
            (openPushRestrictRes (p₂.preimage_mono hW'W) N))) q =
      ((curriedTensor (ModuleCat.{u} k)).map (P_Y.map (homOfLE hW'W).op)).app (C.homology q) ≫
        ((lTensorHomologyIso k (P_Y.obj (op W')) C q).hom ≫
          (HomologicalComplex.homologyMapIso (lTensorCechIso k H U_X hU_X M hW') q).hom) :=
    (Category.assoc _ _ _).trans <| (_ ≫= hnatC.symm).trans <|
      (Category.assoc _ _ _).symm.trans <| (hnatT =≫ _).trans (Category.assoc _ _ _)
  have hstep := ConcreteCategory.congr_hom hsq
    (TensorProduct.congr (LinearEquiv.refl k (P_Y.obj (op W)))
      (homologyCechComplexLinearEquiv U_X hU_X hcov_X M q).symm x)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply] at hstep
  exact hstep.trans (congrArg
    (fun z ↦ (HomologicalComplex.homologyMapIso (lTensorCechIso k H U_X hU_X M hW') q).hom
      ((lTensorHomologyIso k (P_Y.obj (op W')) C q).hom z)) heA)

private lemma exists_twoAffineCover_diff_equivs {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] {W₀ W₁ : Y.Opens}
    (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁) (hWcov : W₀ ⊔ W₁ = ⊤) :
    ∃ d_Y : ((((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₀)) ×
        (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₁))) →ₗ[k]
      (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op (W₀ ⊓ W₁))),
      (∀ r₀ r₁, d_Y (r₀, r₁) =
        ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
            (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op r₀ -
          ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
            (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op r₁) ∧
      Nonempty (LinearMap.ker d_Y ≃ₗ[k] Cohomology (𝟙_ Y.Modules) 0) ∧
      Nonempty (((((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op (W₀ ⊓ W₁))) ⧸
        LinearMap.range d_Y) ≃ₗ[k] Cohomology (𝟙_ Y.Modules) 1) := by
  let 𝒪Y : Y.Modules := 𝟙_ Y.Modules
  let P_Y := (sectionsBasePresheafFunctor k).obj 𝒪Y
  let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let _ := sectionsBaseModule k 𝒪Y W₀
  let _ := sectionsBaseModule k 𝒪Y W₁
  let _ := sectionsBaseModule k 𝒪Y (W₀ ⊓ W₁)
  have _ : IsScalarTower k Γ(Y, ⊤) Γ(𝒪Y, W₀) := isScalarTower_sections k 𝒪Y W₀
  have _ : IsScalarTower k Γ(Y, ⊤) Γ(𝒪Y, W₁) := isScalarTower_sections k 𝒪Y W₁
  have _ : IsScalarTower k Γ(Y, ⊤) Γ(𝒪Y, W₀ ⊓ W₁) := isScalarTower_sections k 𝒪Y (W₀ ⊓ W₁)
  have _ : IsScalarTower k Γ(Y, ⊤) (Cohomology 𝒪Y 0) := isScalarTower_cohomology k Y 𝒪Y 0
  have _ : IsScalarTower k Γ(Y, ⊤) (Cohomology 𝒪Y 1) := isScalarTower_cohomology k Y 𝒪Y 1
  let d_Y : (P_Y.obj (op W₀) × P_Y.obj (op W₁)) →ₗ[k] P_Y.obj (op (W₀ ⊓ W₁)) :=
    (mayerVietorisSectionsDifferenceLinear 𝒪Y W₀ W₁).restrictScalars k
  let rY : Cohomology 𝒪Y 0 →ₗ[k] P_Y.obj (op W₀) × P_Y.obj (op W₁) :=
    ((mayerVietorisSectionsRestrictionLinear 𝒪Y W₀ W₁).comp
      (cohomologyZeroLinearEquiv 𝒪Y).toLinearMap).restrictScalars k
  have hinj : Function.Injective rY :=
    mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective 𝒪Y W₀ W₁ hWcov
  have hex : Function.Exact rY d_Y :=
    exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv 𝒪Y W₀ W₁ hWcov
  refine ⟨d_Y, fun r₀ r₁ ↦ ?_,
    ⟨(LinearEquiv.ofEq _ _ hex.linearMap_ker_eq).trans (LinearEquiv.ofInjective rY hinj).symm⟩,
    ⟨(sectionsQuotientLinearEquivCohomologyOne 𝒪Y W₀ W₁ hWcov
      (subsingleton_cohomologyOn_succ_of_isAffineOpen 𝒪Y hW₀ 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen 𝒪Y hW₁ 0)).restrictScalars k⟩⟩
  let s₀ : Γ(𝒪Y, W₀) := r₀
  let s₁ : Γ(𝒪Y, W₁) := r₁
  exact (mayerVietorisSectionsDifferenceLinear_apply 𝒪Y W₀ W₁ s₀ s₁).trans
    (mayerVietorisSectionsDifference_apply 𝒪Y W₀ W₁ s₀ s₁)

private lemma openMayerVietoris_X₁_eq {Z : Scheme.{u}} (U₀ U₁ : Z.Opens) (N : Z.Modules) :
    N = (openMayerVietorisComplex U₀ U₁ N).X₁ :=
  rfl

private lemma openMayerVietoris_X₂_eq {Z : Scheme.{u}} (U₀ U₁ : Z.Opens) (N : Z.Modules) :
    (openPushRestrict U₀ N ⊞ openPushRestrict U₁ N) = (openMayerVietorisComplex U₀ U₁ N).X₂ :=
  rfl

private lemma openMayerVietoris_X₃_eq {Y Z : Scheme.{u}} (p₂ : Z ⟶ Y) (W₀ W₁ : Y.Opens)
    (N : Z.Modules) :
    openPushRestrict (p₂ ⁻¹ᵁ (W₀ ⊓ W₁)) N =
      (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N).X₃ :=
  rfl

private lemma inl_comp_openMayerVietoris_g {Y Z : Scheme.{u}} (p₂ : Z ⟶ Y) (W₀ W₁ : Y.Opens)
    (N : Z.Modules) :
    biprod.inl ≫ (eqToIso (openMayerVietoris_X₂_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N)).hom ≫
        (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N).g =
      openPushRestrictRes (p₂.preimage_mono (inf_le_left : W₀ ⊓ W₁ ≤ W₀)) N ≫
        (eqToIso (openMayerVietoris_X₃_eq p₂ W₀ W₁ N)).hom :=
  (congrArg (biprod.inl ≫ ·) (Category.id_comp _)).trans <|
    (biprod.inl_desc _ _).trans (Category.comp_id _).symm

private lemma inr_comp_openMayerVietoris_g {Y Z : Scheme.{u}} (p₂ : Z ⟶ Y) (W₀ W₁ : Y.Opens)
    (N : Z.Modules) :
    biprod.inr ≫ (eqToIso (openMayerVietoris_X₂_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N)).hom ≫
        (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N).g =
      (-openPushRestrictRes (p₂.preimage_mono (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) N) ≫
        (eqToIso (openMayerVietoris_X₃_eq p₂ W₀ W₁ N)).hom :=
  (congrArg (biprod.inr ≫ ·) (Category.id_comp _)).trans <|
    (biprod.inr_desc _ _).trans (Category.comp_id _).symm

@[irreducible]
private def openCechBiprodEquiv {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    [IsAffineHom (p₂ ⁻¹ᵁ W₀).ι] [IsAffineHom (p₂ ⁻¹ᵁ W₁).ι]
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} [Finite ι] (U_X : ι → X.Opens)
    (hU_X : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U_X)) (hcov_X : ⨆ i, U_X i = ⊤)
    (q : ℕ) :
    ((((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₀) ×
        ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₁)) ⊗[k]
      Cohomology M q) ≃ₗ[k]
    Cohomology
      (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁)
        ((Scheme.Modules.pullback p₁).obj M)).X₂ q :=
  TensorProduct.prodLeft k k
      (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₀))
      (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₁))
      (Cohomology M q) ≪≫ₗ
    LinearEquiv.prodCongr
      (openCechTensorEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X W₀ hW₀ q)
      (openCechTensorEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X W₁ hW₁ q) ≪≫ₗ
    (Scheme.Modules.cohomologyBiprodLinearEquiv k
      (openPushRestrict (p₂ ⁻¹ᵁ W₀) ((Scheme.Modules.pullback p₁).obj M))
      (openPushRestrict (p₂ ⁻¹ᵁ W₁) ((Scheme.Modules.pullback p₁).obj M)) q).symm ≪≫ₗ
    cohomologyBaseLinearEquivOfIso k
      (eqToIso (openMayerVietoris_X₂_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁)
        ((Scheme.Modules.pullback p₁).obj M))) q

@[irreducible]
private def openCechInterEquiv {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    [IsAffineHom (p₂ ⁻¹ᵁ (W₀ ⊓ W₁)).ι]
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} [Finite ι] (U_X : ι → X.Opens)
    (hU_X : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U_X)) (hcov_X : ⨆ i, U_X i = ⊤)
    (q : ℕ) :
    (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op (W₀ ⊓ W₁)) ⊗[k]
      Cohomology M q) ≃ₗ[k]
    Cohomology
      (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁)
        ((Scheme.Modules.pullback p₁).obj M)).X₃ q :=
  openCechTensorEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X (W₀ ⊓ W₁) hW₀₁ q ≪≫ₗ
    cohomologyBaseLinearEquivOfIso k
      (eqToIso (openMayerVietoris_X₃_eq p₂ W₀ W₁ ((Scheme.Modules.pullback p₁).obj M))) q

private lemma cohomologyMap_openMayerVietoris_g_biprod {Y Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] (p₂ : Z ⟶ Y) (W₀ W₁ : Y.Opens) (N : Z.Modules) (q : ℕ)
    (x₀ : Cohomology (openPushRestrict (p₂ ⁻¹ᵁ W₀) N) q)
    (x₁ : Cohomology (openPushRestrict (p₂ ⁻¹ᵁ W₁) N) q) :
    cohomologyMapBaseLinear k Z (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N).g q
        (cohomologyBaseLinearEquivOfIso k
          (eqToIso (openMayerVietoris_X₂_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N)) q
          ((Scheme.Modules.cohomologyBiprodLinearEquiv k
            (openPushRestrict (p₂ ⁻¹ᵁ W₀) N) (openPushRestrict (p₂ ⁻¹ᵁ W₁) N) q).symm
            (x₀, x₁))) =
      cohomologyBaseLinearEquivOfIso k (eqToIso (openMayerVietoris_X₃_eq p₂ W₀ W₁ N)) q
        (cohomologyMapBaseLinear k Z
            (openPushRestrictRes (p₂.preimage_mono (inf_le_left : W₀ ⊓ W₁ ≤ W₀)) N) q x₀ -
          cohomologyMapBaseLinear k Z
            (openPushRestrictRes (p₂.preimage_mono (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) N) q x₁) := by
  simp only [Scheme.Modules.cohomologyBiprodLinearEquiv_symm_apply,
    cohomologyBaseLinearEquivOfIso_apply]
  have hL₀ :
      cohomologyMapBaseLinear k Z (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N).g q
        (cohomologyMapBaseLinear k Z
          (eqToIso (openMayerVietoris_X₂_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N)).hom q
          (cohomologyMapBaseLinear k Z biprod.inl q x₀)) =
      cohomologyMapBaseLinear k Z (eqToIso (openMayerVietoris_X₃_eq p₂ W₀ W₁ N)).hom q
        (cohomologyMapBaseLinear k Z
          (openPushRestrictRes (p₂.preimage_mono (inf_le_left : W₀ ⊓ W₁ ≤ W₀)) N) q x₀) := by
    rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
      ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
      inl_comp_openMayerVietoris_g p₂ W₀ W₁ N,
      cohomologyMapBaseLinear_comp, LinearMap.comp_apply]
  have hL₁ :
      cohomologyMapBaseLinear k Z (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N).g q
        (cohomologyMapBaseLinear k Z
          (eqToIso (openMayerVietoris_X₂_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁) N)).hom q
          (cohomologyMapBaseLinear k Z biprod.inr q x₁)) =
      cohomologyMapBaseLinear k Z (eqToIso (openMayerVietoris_X₃_eq p₂ W₀ W₁ N)).hom q
        (cohomologyMapBaseLinear k Z
          (-openPushRestrictRes (p₂.preimage_mono (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) N) q x₁) := by
    rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
      ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
      inr_comp_openMayerVietoris_g p₂ W₀ W₁ N,
      cohomologyMapBaseLinear_comp, LinearMap.comp_apply]
  have hneg : cohomologyMapBaseLinear k Z
        (-openPushRestrictRes (p₂.preimage_mono (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) N) q x₁ =
      -cohomologyMapBaseLinear k Z
        (openPushRestrictRes (p₂.preimage_mono (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) N) q x₁ := by
    apply eq_neg_of_add_eq_zero_left
    rw [← LinearMap.add_apply, ← cohomologyMapBaseLinear_add, neg_add_cancel,
      cohomologyMapBaseLinear_zero, LinearMap.zero_apply]
  rw [map_add, map_add, hL₀, hL₁, ← map_add]
  congr 1
  rw [hneg, ← sub_eq_add_neg]

private lemma cohomologyMap_gMV_openCechBiprodEquiv {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    [IsAffineHom (p₂ ⁻¹ᵁ W₀).ι] [IsAffineHom (p₂ ⁻¹ᵁ W₁).ι] [IsAffineHom (p₂ ⁻¹ᵁ (W₀ ⊓ W₁)).ι]
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} [Finite ι] (U_X : ι → X.Opens)
    (hU_X : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U_X)) (hcov_X : ⨆ i, U_X i = ⊤)
    {d_Y : ((((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₀)) ×
        (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₁))) →ₗ[k]
      (((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op (W₀ ⊓ W₁)))}
    (hd_Y : ∀ r₀ r₁, d_Y (r₀, r₁) =
      ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
          (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op r₀ -
        ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).map
          (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op r₁)
    (q : ℕ)
    (x : ((((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₀) ×
        ((sectionsBasePresheafFunctor k).obj (𝟙_ Y.Modules)).obj (op W₁)) ⊗[k]
      Cohomology M q)) :
    cohomologyMapBaseLinear k Z
        (openMayerVietorisComplex (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁)
          ((Scheme.Modules.pullback p₁).obj M)).g q
        (openCechBiprodEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X q x) =
      openCechInterEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X q
        (LinearMap.rTensor (Cohomology M q) d_Y x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul p c =>
    rcases p with ⟨r₀, r₁⟩
    unfold openCechBiprodEquiv openCechInterEquiv
    simp only [LinearEquiv.trans_apply, TensorProduct.prodLeft_tmul, LinearEquiv.prodCongr_apply,
      LinearMap.rTensor_tmul]
    rw [cohomologyMap_openMayerVietoris_g_biprod k p₂ W₀ W₁
      ((Scheme.Modules.pullback p₁).obj M) q]
    congr 1
    rw [openCechTensorEquiv_naturality k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X
        (inf_le_left : W₀ ⊓ W₁ ≤ W₀) hW₀₁ hW₀ q (r₀ ⊗ₜ[k] c),
      openCechTensorEquiv_naturality k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X
        (inf_le_right : W₀ ⊓ W₁ ≤ W₁) hW₀₁ hW₁ q (r₁ ⊗ₜ[k] c),
      ← map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← sub_tmul, hd_Y]

private lemma exists_shortExact_cohomology_maps {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of k))]
    {S : ShortComplex Z.Modules} (hS : S.ShortExact) :
    ∃ (fMap : ∀ q, Cohomology S.X₁ q →ₗ[k] Cohomology S.X₂ q)
      (gMap : ∀ q, Cohomology S.X₂ q →ₗ[k] Cohomology S.X₃ q)
      (δMap : ∀ q, Cohomology S.X₃ q →ₗ[k] Cohomology S.X₁ (q + 1)),
      Function.Injective (fMap 0) ∧
      (∀ q, Function.Exact (fMap q) (gMap q)) ∧
      (∀ q, Function.Exact (gMap q) (δMap q)) ∧
      (∀ q, Function.Exact (δMap q) (fMap (q + 1))) ∧
      ∀ q, gMap q = cohomologyMapBaseLinear k Z S.g q := by
  refine ⟨fun q ↦ cohomologyMapBaseLinear k Z S.f q,
    fun q ↦ cohomologyMapBaseLinear k Z S.g q,
    fun q ↦ cohomologyδBaseLinear k Z hS q (q + 1) rfl,
    ?_, fun q ↦ ?_, fun q ↦ exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k Z hS q,
    fun q ↦ ?_, fun _ ↦ rfl⟩
  · have := hS.mono_f
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  · rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyMap_cohomologyMap hS q
  · rw [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyδ_cohomologyMap hS q (q + 1) rfl

private lemma kunneth_finrank_of_longExact
    {A B HY₀ HY₁ : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup HY₀] [Module k HY₀] [AddCommGroup HY₁] [Module k HY₁]
    [FiniteDimensional k HY₀] [FiniteDimensional k HY₁]
    (d_Y : A →ₗ[k] B)
    (eH0Y : LinearMap.ker d_Y ≃ₗ[k] HY₀)
    (eH1Y : (B ⧸ LinearMap.range d_Y) ≃ₗ[k] HY₁)
    {HN HM H₁ H₂ H₃ : ℕ → Type u}
    [∀ q, AddCommGroup (HN q)] [∀ q, Module k (HN q)]
    [∀ q, AddCommGroup (HM q)] [∀ q, Module k (HM q)] [∀ q, FiniteDimensional k (HM q)]
    [∀ q, AddCommGroup (H₁ q)] [∀ q, Module k (H₁ q)]
    [∀ q, AddCommGroup (H₂ q)] [∀ q, Module k (H₂ q)]
    [∀ q, AddCommGroup (H₃ q)] [∀ q, Module k (H₃ q)]
    (eX₁ : ∀ q, HN q ≃ₗ[k] H₁ q)
    (eBip : ∀ q, (A ⊗[k] HM q) ≃ₗ[k] H₂ q)
    (eW₀₁ : ∀ q, (B ⊗[k] HM q) ≃ₗ[k] H₃ q)
    (fMap : ∀ q, H₁ q →ₗ[k] H₂ q)
    (gMap : ∀ q, H₂ q →ₗ[k] H₃ q)
    (δMV : ∀ q, H₃ q →ₗ[k] H₁ (q + 1))
    (hinj_f : Function.Injective (fMap 0))
    (hβ_comm : ∀ q x, gMap q (eBip q x) = eW₀₁ q (LinearMap.rTensor (HM q) d_Y x))
    (hExact_fg : ∀ q, Function.Exact (fMap q) (gMap q))
    (hExact_gδ : ∀ q, Function.Exact (gMap q) (δMV q))
    (hExact_δf : ∀ q, Function.Exact (δMV q) (fMap (q + 1))) :
    (FiniteDimensional k (HN 0) ∧ finrank k (HN 0) = finrank k HY₀ * finrank k (HM 0)) ∧
    (∀ q : ℕ, FiniteDimensional k (HN (q + 1)) ∧
      finrank k (HN (q + 1)) =
        finrank k HY₁ * finrank k (HM q) + finrank k HY₀ * finrank k (HM (q + 1))) := by
  have _ : FiniteDimensional k (LinearMap.ker d_Y) := Module.Finite.equiv eH0Y.symm
  have _ : FiniteDimensional k (B ⧸ LinearMap.range d_Y) := Module.Finite.equiv eH1Y.symm
  have hExact_ι (q : ℕ) :
      Function.Exact ((eBip q).symm.toLinearMap.comp (fMap q))
        (LinearMap.rTensor (HM q) d_Y) := by
    intro x
    rw [← (eW₀₁ q).map_eq_zero_iff, ← hβ_comm q x, hExact_fg q (eBip q x)]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by
        rw [LinearMap.comp_apply, hz, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by
        have h := congrArg (eBip q) hz
        rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h⟩⟩
  constructor
  · let ι₀ := (eBip 0).symm.toLinearMap.comp (fMap 0)
    let e0 : HN 0 ≃ₗ[k] LinearMap.ker d_Y ⊗[k] HM 0 :=
      (eX₁ 0).trans <|
        (LinearEquiv.ofInjective ι₀ ((eBip 0).symm.injective.comp hinj_f)).trans
          ((LinearEquiv.ofEq _ _ (hExact_ι 0).linearMap_ker_eq.symm).trans
            (kerRTensorLinearEquiv k d_Y))
    refine ⟨Module.Finite.equiv e0.symm, ?_⟩
    rw [e0.finrank_eq, Module.finrank_tensorProduct, eH0Y.finrank_eq]
  · intro q
    let δq := (δMV q).comp (eW₀₁ q).toLinearMap
    let ιq := (eBip (q + 1)).symm.toLinearMap.comp (fMap (q + 1))
    have h1 : Function.Exact (LinearMap.rTensor (HM q) d_Y) δq := by
      intro x
      simp only [δq, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hExact_gδ q (eW₀₁ q x)]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨(eBip q).symm y, (eW₀₁ q).injective
          (by rw [← hβ_comm q, LinearEquiv.apply_symm_apply, hy])⟩,
        fun ⟨z, hz⟩ ↦ ⟨eBip q z, by rw [hβ_comm q z, hz]⟩⟩
    have h2 : Function.Exact δq ιq := by
      intro y
      have hι : ιq y = 0 ↔ fMap (q + 1) y = 0 := (eBip (q + 1)).symm.map_eq_zero_iff
      rw [hι, hExact_δf q y]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨(eW₀₁ q).symm z, by
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hz]⟩,
        fun ⟨x, hx⟩ ↦ ⟨eW₀₁ q x, hx⟩⟩
    obtain ⟨_, hdim⟩ :=
      finiteDimensional_and_finrank_of_fourTermExact_tensor k d_Y δq ιq h1 h2 (hExact_ι (q + 1))
    rw [← (eX₁ (q + 1)).finrank_eq, eH1Y.finrank_eq, eH0Y.finrank_eq] at hdim
    exact ⟨Module.Finite.equiv (eX₁ (q + 1)).symm, hdim⟩

private lemma cohomology_pullback_fst_of_twoAffineCover {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (hY : HasFiniteCohom k Y (𝟙_ Y.Modules))
    (M : X.Modules) [M.IsQuasicoherent] (hM : HasFiniteCohom k X M) :
    (FiniteDimensional k (Cohomology ((Scheme.Modules.pullback p₁).obj M) 0) ∧
      finrank k (Cohomology ((Scheme.Modules.pullback p₁).obj M) 0) =
        finrank k (Cohomology (𝟙_ Y.Modules) 0) * finrank k (Cohomology M 0)) ∧
    (∀ q : ℕ,
      FiniteDimensional k (Cohomology ((Scheme.Modules.pullback p₁).obj M) (q + 1)) ∧
      finrank k (Cohomology ((Scheme.Modules.pullback p₁).obj M) (q + 1)) =
        finrank k (Cohomology (𝟙_ Y.Modules) 1) * finrank k (Cohomology M q) +
          finrank k (Cohomology (𝟙_ Y.Modules) 0) * finrank k (Cohomology M (q + 1))) := by
  obtain ⟨d_Y, hd_Y, ⟨eH0Y⟩, ⟨eH1Y⟩⟩ := exists_twoAffineCover_diff_equivs k hW₀ hW₁ hWcov
  have hUcov : p₂ ⁻¹ᵁ W₀ ⊔ p₂ ⁻¹ᵁ W₁ = ⊤ := p₂.preimage_sup_eq_top hWcov
  obtain ⟨haffW₀, haffW₁, haffW₀₁⟩ := isAffineHom_ι_of_twoAffineCover hW₀ hW₁ hW₀₁ hWcov
  have haffU : ∀ {W : Y.Opens}, IsAffineHom W.ι → IsAffineHom (p₂ ⁻¹ᵁ W).ι := fun {W} _ ↦
    MorphismProperty.of_isPullback (isPullback_morphismRestrict p₂ W) inferInstance
  have _ : IsAffineHom (p₂ ⁻¹ᵁ W₀).ι := haffU haffW₀
  have _ : IsAffineHom (p₂ ⁻¹ᵁ W₁).ι := haffU haffW₁
  have _ : IsAffineHom (p₂ ⁻¹ᵁ (W₀ ⊓ W₁)).ι := haffU haffW₀₁
  let 𝒰 := X.affineCover.finiteSubcover
  let U_X : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU_X : ∀ s : Finset 𝒰.I₀, s.Nonempty → IsAffineOpen (s.inf U_X) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hcov_X : ⨆ i, U_X i = ⊤ := 𝒰.iSup_opensRange
  have _ := hY.1 0
  have _ := hY.1 1
  have _ := hM.1
  obtain ⟨fMap, gMap, δMV, hinj_f, hExact_fg, hExact_gδ, hExact_δf, hg_eq⟩ :=
    exists_shortExact_cohomology_maps k
      (shortExact_openMayerVietorisComplex hUcov ((Scheme.Modules.pullback p₁).obj M))
  exact kunneth_finrank_of_longExact k d_Y eH0Y eH1Y
    (fun q ↦ cohomologyBaseLinearEquivOfIso k
      (eqToIso (openMayerVietoris_X₁_eq (p₂ ⁻¹ᵁ W₀) (p₂ ⁻¹ᵁ W₁)
        ((Scheme.Modules.pullback p₁).obj M))) q)
    (openCechBiprodEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X)
    (openCechInterEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X)
    fMap gMap δMV hinj_f
    (fun q x ↦ by
      rw [hg_eq q]
      exact cohomologyMap_gMV_openCechBiprodEquiv k H hW₀ hW₁ hW₀₁ hWcov M U_X hU_X hcov_X
        hd_Y q x)
    hExact_fg hExact_gδ hExact_δf

/-- **Two-chart Künneth theorem (finiteness, Betti numbers, and Euler characteristic).**
Let `X` be a quasi-compact scheme with affine diagonal over a field `k`, `Y` a `k`-scheme covered
by two affine opens `W₀, W₁` with affine intersection `W₀ ⊓ W₁`, and `Z = X ×_{Spec k} Y`.
For any quasi-coherent sheaf `M` on `X` with `HasFiniteCohom k X M` and finite-dimensional
`H⁰(Y, 𝒪_Y)` and `H¹(Y, 𝒪_Y)`, the pullback `p₁^* M` has `HasFiniteCohom k Z (p₁^* M)` and
`eulerChar k (p₁^* M) = eulerChar k (𝟙_ Y.Modules) * eulerChar k M`. -/
theorem hasFiniteCohom_and_eulerChar_pullback_fst_of_twoAffineCover {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (hY : HasFiniteCohom k Y (𝟙_ Y.Modules))
    (M : X.Modules) [M.IsQuasicoherent] (hM : HasFiniteCohom k X M) :
    HasFiniteCohom k Z ((Scheme.Modules.pullback p₁).obj M) ∧
      eulerChar k ((Scheme.Modules.pullback p₁).obj M) =
        eulerChar k (𝟙_ Y.Modules) * eulerChar k M := by
  let 𝒪Y : Y.Modules := 𝟙_ Y.Modules
  let N := (Scheme.Modules.pullback p₁).obj M
  obtain ⟨h0, hsucc⟩ := cohomology_pullback_fst_of_twoAffineCover k H hW₀ hW₁ hW₀₁ hWcov hY M hM
  obtain ⟨B, hB⟩ := hM.2
  have hvanZ : ∀ q : ℕ, B + 1 ≤ q → Subsingleton (Cohomology N q) := fun q hq ↦ by
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨_, hdim⟩ := hsucc q
      have hq0 := hB q (by omega)
      have hq1 := hB (q + 1) (by omega)
      have h0q : finrank k (Cohomology M q) = 0 :=
        @Module.finrank_zero_of_subsingleton k (Cohomology M q) _ _ _ _ hq0
      have h0q1 : finrank k (Cohomology M (q + 1)) = 0 :=
        @Module.finrank_zero_of_subsingleton k (Cohomology M (q + 1)) _ _ _ _ hq1
      rw [h0q, h0q1, mul_zero, mul_zero, add_zero] at hdim
      exact Module.finrank_zero_iff.mp hdim
  have hfinZ : HasFiniteCohom k Z N :=
    ⟨fun q ↦ match q with | 0 => h0.1 | q + 1 => (hsucc q).1, B + 1, hvanZ⟩
  refine ⟨hfinZ, ?_⟩
  have hvanY : ∀ q : ℕ, 2 ≤ q → Subsingleton (Cohomology 𝒪Y q) := fun q hq ↦
    subsingleton_cohomology_of_two_le_of_isAffineOpen 𝒪Y hW₀ hW₁ hW₀₁ hWcov q hq
  rw [eulerChar_eq_eulerCharBelow_of_vanish k hvanZ,
    eulerChar_eq_eulerCharBelow_of_vanish k hvanY,
    eulerChar_eq_eulerCharBelow_of_vanish k hB, eulerCharBelow_two]
  have htel : ∀ n : ℕ,
      eulerCharBelow k Z N (n + 1) =
        ((finrank k (Cohomology 𝒪Y 0) : ℤ) - (finrank k (Cohomology 𝒪Y 1) : ℤ)) *
            eulerCharBelow k X M n +
          (-1 : ℤ) ^ n * (finrank k (Cohomology 𝒪Y 0) : ℤ) *
            (finrank k (Cohomology M n) : ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [eulerCharBelow_succ, eulerCharBelow_zero, eulerCharBelow_zero, h0.2]
      push_cast
      ring
    | succ n ih =>
      rw [eulerCharBelow_succ k N (n + 1), eulerCharBelow_succ k M n, ih, (hsucc n).2]
      push_cast
      ring
  have hBzero : finrank k (Cohomology M B) = 0 :=
    have := hB B le_rfl
    Module.finrank_zero_of_subsingleton
  rw [htel B, hBzero]
  simp

/-- Pullback along the first projection `X ×_k Y ⟶ X` of a two-affine-cover scheme `Y` preserves
`HasFiniteCohom`. -/
theorem hasFiniteCohom_pullback_fst_of_twoAffineCover {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (hY : HasFiniteCohom k Y (𝟙_ Y.Modules))
    (M : X.Modules) [M.IsQuasicoherent] (hM : HasFiniteCohom k X M) :
    HasFiniteCohom k Z ((Scheme.Modules.pullback p₁).obj M) :=
  (hasFiniteCohom_and_eulerChar_pullback_fst_of_twoAffineCover k H hW₀ hW₁ hW₀₁ hWcov hY M hM).1

/-- Pullback along the first projection `X ×_k Y ⟶ X` of a two-affine-cover scheme `Y` multiplies
`eulerChar` by `eulerChar k (𝟙_ Y.Modules)`. -/
theorem eulerChar_pullback_fst_of_twoAffineCover {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    [Scheme.Hom.IsOver p₁ (Spec (.of k))] [Scheme.Hom.IsOver p₂ (Spec (.of k))]
    (H : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
    {W₀ W₁ : Y.Opens} (hW₀ : IsAffineOpen W₀) (hW₁ : IsAffineOpen W₁)
    (hW₀₁ : IsAffineOpen (W₀ ⊓ W₁)) (hWcov : W₀ ⊔ W₁ = ⊤)
    (hY : HasFiniteCohom k Y (𝟙_ Y.Modules))
    (M : X.Modules) [M.IsQuasicoherent] (hM : HasFiniteCohom k X M) :
    eulerChar k ((Scheme.Modules.pullback p₁).obj M) =
      eulerChar k (𝟙_ Y.Modules) * eulerChar k M :=
  (hasFiniteCohom_and_eulerChar_pullback_fst_of_twoAffineCover k H hW₀ hW₁ hW₀₁ hWcov hY M hM).2

end TwoChartKunnethTheorem

end AlgebraicGeometry
