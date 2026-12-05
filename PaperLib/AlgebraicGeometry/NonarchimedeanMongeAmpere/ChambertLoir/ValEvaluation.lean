module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CokernelSnapper
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValComponentExact
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValLocalizationEval

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSeparation
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Localized Components and Evaluation of `valSnapperSheaf`

Constructs the localized component `locComp M F 𝒬 := Abelian.image (multSectionMor M F 𝒬)` for a
module `𝒬` on a scheme `𝒳` and establishes its splitting, congruence, additivity, monotonicity,
and `π^N`-evaluation properties with respect to `valSnapperSheaf`.

## Main definitions

- `AlgebraicGeometry.ValEvaluation.locComp`: the localized component
  `Abelian.image (multSectionMor M F 𝒬)`.
- `AlgebraicGeometry.ValEvaluation.locCompMap`: functoriality of `locComp` on morphisms.

## Main results

- `AlgebraicGeometry.ValEvaluation.valSnapperSheaf_split_of_isolating`: splitting of
  `valSnapperSheaf` over `topSpecialFiberPoints` given isolating sections.
- `AlgebraicGeometry.ValEvaluation.valSnapperSheaf_locComp_congr_of_stalk_bijective`: invariance of
  `valSnapperSheaf` on `locComp` under morphisms bijective on the stalk at `ξ`.
- `AlgebraicGeometry.ValEvaluation.valSnapperSheaf_locComp_add_of_exact_stalk`: additivity of
  `valSnapperSheaf` on `locComp` for sequences exact on the stalk at `ξ`.
- `AlgebraicGeometry.ValEvaluation.valSnapperSheaf_locComp_le_of_stalk_surjective`: monotonicity of
  `valSnapperSheaf` on `locComp` under morphisms surjective on the stalk at `ξ`.
- `AlgebraicGeometry.ValEvaluation.valSnapperSheaf_locComp_npow_eval`: evaluation of
  `valSnapperSheaf` on `locComp` for `π^N`-cokernels.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentExact
open AlgebraicGeometry.CokernelSnapper
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.ValEvaluation

section GeneralSplitting

lemma stalkMapLinear_zero {Y : Scheme.{u}} (x : Y) (M N : Y.Modules) :
    stalkMapLinear x (0 : M ⟶ N) = 0 := by
  ext z
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq z
  rw [stalkMapLinear_germ]
  simp [map_zero]

lemma stalkMapLinear_exact_of_shortExact {Y : Scheme.{u}} (x : Y)
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    Function.Exact (stalkMapLinear x S.f) (stalkMapLinear x S.g) := by
  intro y
  constructor
  · intro hy
    obtain ⟨U, hxU, y₀, rfl⟩ := S.X₂.presheaf.exists_germ_eq y
    have hy3 : S.X₃.presheaf.germ U x hxU (S.g.app U y₀) = S.X₃.presheaf.germ U x hxU 0 := by
      rw [map_zero, ← stalkMapLinear_germ]; exact hy
    obtain ⟨V, hxV, iVU, _, hmap⟩ := (TopCat.Presheaf.germ_eq S.X₃.presheaf x hxU hxU _ _) hy3
    rw [map_zero] at hmap
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    let iWV : W ⟶ V := homOfLE hWV
    let iWU : W ⟶ U := iWV ≫ iVU
    let yW : Γ(S.X₂, W) := S.X₂.presheaf.map iWU.op y₀
    have hgW : S.g.app W yW = 0 := by
      have hnat1 : S.g.app W (S.X₂.presheaf.map iWV.op (S.X₂.presheaf.map iVU.op y₀)) =
          S.X₃.presheaf.map iWV.op (S.g.app V (S.X₂.presheaf.map iVU.op y₀)) := by
        simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
          ((Scheme.Modules.Hom.mapPresheaf S.g).naturality iWV.op) (S.X₂.presheaf.map iVU.op y₀)
      have hnat2 : S.g.app V (S.X₂.presheaf.map iVU.op y₀) =
          S.X₃.presheaf.map iVU.op (S.g.app U y₀) := by
        simpa [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf S.g).naturality iVU.op) y₀
      have hyW_eq : yW = S.X₂.presheaf.map iWV.op (S.X₂.presheaf.map iVU.op y₀) := by
        dsimp only [yW, iWU]; rw [op_comp, Functor.map_comp_apply]
      rw [hyW_eq, hnat1, hnat2, hmap, map_zero]
    let E := Scheme.Modules.sectionsFunctor W
    have _ : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op W)))
    have _ : E.Additive := E.additive_of_preserves_binary_products
    have hleft :=
      (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
    have hex : Function.Exact (E.map S.f).hom (E.map S.g).hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1
    let xW : Γ(S.X₁, W) := Classical.choose ((hex yW).mp hgW)
    have hxW_eq : S.f.app W xW = yW := Classical.choose_spec ((hex yW).mp hgW)
    refine ⟨S.X₁.presheaf.germ W x hxW xW, ?_⟩
    rw [stalkMapLinear_germ, hxW_eq]
    exact ConcreteCategory.congr_hom (S.X₂.presheaf.germ_res iWU x hxW) y₀
  · rintro ⟨z, rfl⟩
    change (stalkMapLinear x S.g ∘ₗ stalkMapLinear x S.f) z = 0
    rw [stalkMapLinear_comp, S.zero, stalkMapLinear_zero, LinearMap.zero_apply]

lemma multSectionMor_naturality {𝒳 : Scheme.{u}} (M : InvertibleSheaf 𝒳)
    (F : Γ(M.obj, ⊤)) {𝒬₁ 𝒬₂ : 𝒳.Modules} (f : 𝒬₁ ⟶ 𝒬₂) :
    (M.dual.obj ◁ f) ≫ multSectionMor M F 𝒬₂ = multSectionMor M F 𝒬₁ ≫ f := by
  change (M.dual.obj ◁ f) ≫
      ((InvertibleSheaf.dualEvaluationHom M F ⊗ₘ 𝟙 𝒬₂) ≫ (λ_ 𝒬₂).hom) =
    ((InvertibleSheaf.dualEvaluationHom M F ⊗ₘ 𝟙 𝒬₁) ≫ (λ_ 𝒬₁).hom) ≫ f
  rw [← Category.assoc, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    Category.assoc, ← MonoidalCategory.leftUnitor_naturality, ← Category.assoc,
    ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]

/-- Functorial localized component `locComp M F 𝒬 := Abelian.image (multSectionMor M F 𝒬)`. -/
noncomputable abbrev locComp {𝒳 : Scheme.{u}} (M : InvertibleSheaf 𝒳)
    (F : Γ(M.obj, ⊤)) (𝒬 : 𝒳.Modules) : 𝒳.Modules :=
  Abelian.image (multSectionMor M F 𝒬)

/-- Induced morphism `locComp M F 𝒬₁ ⟶ locComp M F 𝒬₂` on localized components. -/
noncomputable def locCompMap {𝒳 : Scheme.{u}} (M : InvertibleSheaf 𝒳)
    (F : Γ(M.obj, ⊤)) {𝒬₁ 𝒬₂ : 𝒳.Modules} (f : 𝒬₁ ⟶ 𝒬₂) :
    locComp M F 𝒬₁ ⟶ locComp M F 𝒬₂ :=
  kernel.lift (cokernel.π (multSectionMor M F 𝒬₂))
    (Abelian.image.ι (multSectionMor M F 𝒬₁) ≫ f) (by
      rw [← cancel_epi (Abelian.factorThruImage (multSectionMor M F 𝒬₁)),
        ← Category.assoc, ← Category.assoc, Abelian.image.fac,
        ← multSectionMor_naturality, Category.assoc, cokernel.condition, Limits.comp_zero,
        Limits.comp_zero])

@[simp]
lemma locCompMap_fac {𝒳 : Scheme.{u}} (M : InvertibleSheaf 𝒳)
    (F : Γ(M.obj, ⊤)) {𝒬₁ 𝒬₂ : 𝒳.Modules} (f : 𝒬₁ ⟶ 𝒬₂) :
    locCompMap M F f ≫ Abelian.image.ι (multSectionMor M F 𝒬₂) =
      Abelian.image.ι (multSectionMor M F 𝒬₁) ≫ f :=
  kernel.lift_ι _ _ _

lemma stalkMapLinear_multSectionMor_eq_zero_of_mono {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) {𝒬₁ 𝒬₂ : 𝒳.Modules}
    (ι : 𝒬₁ ⟶ 𝒬₂) [Mono ι]
    (h : stalkMapLinear x (multSectionMor M F 𝒬₂) = 0) :
    stalkMapLinear x (multSectionMor M F 𝒬₁) = 0 := by
  have hinj := stalkMapLinear_injective_of_mono x ι
  ext z
  have hz : (stalkMapLinear x ι) ((stalkMapLinear x (multSectionMor M F 𝒬₁)) z) = 0 := by
    change (stalkMapLinear x ι ∘ₗ stalkMapLinear x (multSectionMor M F 𝒬₁)) z = 0
    rw [stalkMapLinear_comp, ← multSectionMor_naturality, ← stalkMapLinear_comp, h,
      LinearMap.zero_comp, LinearMap.zero_apply]
  exact hinj (hz.trans (map_zero _).symm)

lemma stalkMapLinear_locComp_iota_bijective {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (hx : x ∈ M.obj.nonvanishingLocus F) :
    Function.Bijective (stalkMapLinear x (Abelian.image.ι (multSectionMor M F 𝒬))) := by
  have _ : M.dual.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.dual.obj)
  have _ : (M.dual.obj ⊗ 𝒬).IsCoherent := inferInstance
  refine ⟨stalkMapLinear_injective_of_mono x _, ?_⟩
  have hsub := (supportSet_kernel_cokernel_multSectionMor_subset M F 𝒬).2
  exact stalkMapLinear_image_surj_of_not_mem_cokernel x (multSectionMor M F 𝒬) fun hm ↦
    (hsub hm).2 hx

lemma stalkMapLinear_locComp_subsingleton {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) (𝒬 : 𝒳.Modules) [𝒬.IsQuasicoherent]
    (hz : stalkMapLinear x (multSectionMor M F 𝒬) = 0) :
    Subsingleton ((locComp M F 𝒬).presheaf.stalk x) := by
  have _ : (M.dual.obj ⊗ 𝒬).IsQuasicoherent := inferInstance
  have hinj := stalkMapLinear_injective_of_mono x (Abelian.image.ι (multSectionMor M F 𝒬))
  have hsurj : Function.Surjective
      (stalkMapLinear x (Abelian.factorThruImage (multSectionMor M F 𝒬))) :=
    stalkMapLinear_surjective_of_epi_of_isAffine _ x
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ w : (locComp M F 𝒬).presheaf.stalk x, w = 0 from (h0 a).trans (h0 b).symm
  intro w
  obtain ⟨u, rfl⟩ := hsurj w
  apply hinj
  rw [map_zero]
  change (stalkMapLinear x (Abelian.image.ι (multSectionMor M F 𝒬))).comp
    (stalkMapLinear x (Abelian.factorThruImage (multSectionMor M F 𝒬))) u = 0
  rw [stalkMapLinear_comp, Abelian.image.fac, hz]
  rfl

/-- General biproduct splitting of `valSnapperSheaf K 𝒳 d 𝒬` over `topSpecialFiberPoints`
for any coherent base-torsion module `𝒬` equipped with isolating sections `(M ξ, F ξ)`. -/
theorem valSnapperSheaf_split_of_isolating (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] (X 𝒳 : Scheme.{u})
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht𝒬 : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (M : topSpecialFiberPoints K X 𝒳 h𝒳 → InvertibleSheaf 𝒳)
    (F : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳, Γ((M ξ).obj, ⊤))
    (hξ_nv : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
      ξ.1 ∈ (M ξ).obj.nonvanishingLocus (F ξ))
    (hη_zero : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor (M ξ) (F ξ) 𝒬) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    have hcomp_coh : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        (locComp (M ξ) (F ξ) 𝒬).IsCoherent := fun ξ ↦ by
      have _ : (M ξ).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M ξ).obj)
      have _ : (M ξ).dual.obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M ξ).dual.obj)
      have _ : ((M ξ).dual.obj ⊗ 𝒬).IsCoherent := inferInstance
      exact isCoherent_image_eval _
    valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬 ht𝒬 ℒs =
      ∑ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        @valSnapperSheaf K _ _ 𝒳 _ _ _ (X.varietyDim K)
          (locComp (M ξ) (F ξ) 𝒬) (hcomp_coh ξ)
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) ℒs := by
  intro R _ hcomp_coh
  let _ : HasFiniteBiproducts 𝒳.Modules := .of_hasFiniteProducts
  let _ : ∀ ξ, (locComp (M ξ) (F ξ) 𝒬).IsCoherent := hcomp_coh
  let 𝒬_comp : topSpecialFiberPoints K X 𝒳 h𝒳 → 𝒳.Modules :=
    fun ξ ↦ locComp (M ξ) (F ξ) 𝒬
  let ht_comp : ∀ ξ, IsBaseTorsion R 𝒳 (𝒬_comp ξ) := fun ξ ↦
    isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
  have him_zero : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (Abelian.image.ι (multSectionMor (M ξ) (F ξ) 𝒬)) = 0 :=
    fun ξ η hne ↦ by
      have _ := stalkMapLinear_locComp_subsingleton η.1 (M ξ) (F ξ) 𝒬 (hη_zero ξ η hne)
      ext w
      rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply]
  have him_surj : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Surjective (stalkMapLinear η.1
        (Abelian.image.ι (multSectionMor (M η) (F η) 𝒬))) := fun η ↦
    (stalkMapLinear_locComp_iota_bijective η.1 (M η) (F η) 𝒬 (hξ_nv η)).2
  exact valSnapperSheaf_biproduct_split_core K X 𝒳 h𝒳 𝒬 ht𝒬 𝒬_comp ht_comp
    (fun ξ ↦ Abelian.image.ι (multSectionMor (M ξ) (F ξ) 𝒬)) him_zero him_surj ℒs

lemma isCoherent_locComp {𝒳 : Scheme.{u}}
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) (𝒬 : 𝒳.Modules) [𝒬.IsCoherent] :
    (locComp M F 𝒬).IsCoherent := by
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : M.dual.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.dual.obj)
  have _ : (M.dual.obj ⊗ 𝒬).IsCoherent := inferInstance
  exact isCoherent_image_eval _

lemma valSnapperSheaf_congr_of_stalk_bijective {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {A B : 𝒳.Modules} [A.IsCoherent] [B.IsCoherent]
    (htA : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 A)
    (htB : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 B)
    (φ : A ⟶ B)
    (hbij : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Bijective (stalkMapLinear η.1 φ))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (X.varietyDim K) A htA ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) B htB ℒs := by
  let R := NormedField.valuationSubring K
  refine valSnapperSheaf_congr_of_support_dim_lt K 𝒳 (X.varietyDim K) φ htA htB ?_ ?_ ℒs
  · refine topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦ ?_
    let η : topSpecialFiberPoints K X 𝒳 h𝒳 := ⟨specialFiberFst R 𝒳 z, hm⟩
    have hinj_ι := stalkMapLinear_injective_of_mono η.1 (kernel.ι φ)
    have hcomp_k : stalkMapLinear η.1 φ ∘ₗ stalkMapLinear η.1 (kernel.ι φ) = 0 := by
      rw [stalkMapLinear_comp, kernel.condition, stalkMapLinear_zero]
    have hzero_ι : ∀ a, stalkMapLinear η.1 (kernel.ι φ) a = 0 := fun a ↦
      (hbij η).1 (by
        have h1 : (stalkMapLinear η.1 φ ∘ₗ stalkMapLinear η.1 (kernel.ι φ)) a = 0 := by
          rw [hcomp_k, LinearMap.zero_apply]
        exact h1.trans (map_zero _).symm)
    exact not_nontrivial_iff_subsingleton.mpr
      ⟨fun a b ↦ hinj_ι ((hzero_ι a).trans (hzero_ι b).symm)⟩ hz
  · refine topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦ ?_
    let η : topSpecialFiberPoints K X 𝒳 h𝒳 := ⟨specialFiberFst R 𝒳 z, hm⟩
    have hsurj_π := stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π φ) η.1
    have hcomp_c : stalkMapLinear η.1 (cokernel.π φ) ∘ₗ stalkMapLinear η.1 φ = 0 := by
      rw [stalkMapLinear_comp, cokernel.condition, stalkMapLinear_zero]
    refine not_nontrivial_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩ hz
    suffices h0 : ∀ c : (cokernel φ).presheaf.stalk η.1, c = 0 from (h0 a).trans (h0 b).symm
    intro c; obtain ⟨w, rfl⟩ := hsurj_π c; obtain ⟨a₀, rfl⟩ := (hbij η).2 w
    change (stalkMapLinear η.1 (cokernel.π φ) ∘ₗ stalkMapLinear η.1 φ) a₀ = 0
    rw [hcomp_c, LinearMap.zero_apply]

lemma valSnapperSheaf_locComp_congr_of_stalk_bijective {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    {𝒬₁ 𝒬₂ : 𝒳.Modules} [𝒬₁.IsCoherent] [𝒬₂.IsCoherent]
    [(locComp M F 𝒬₁).IsCoherent] [(locComp M F 𝒬₂).IsCoherent]
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₁)
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₂)
    (hη₁ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₁) = 0)
    (hη₂ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₂) = 0)
    (φ : 𝒬₁ ⟶ 𝒬₂) (hbij : Function.Bijective (stalkMapLinear ξ.1 φ))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₁)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁) ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₂)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂) ℒs := by
  refine valSnapperSheaf_congr_of_stalk_bijective h𝒳 _ _ (locCompMap M F φ) (fun η ↦ ?_) ℒs
  by_cases hη : η = ξ
  · subst hη
    have hι₁ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₁ hξ_nv
    have hι₂ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₂ hξ_nv
    have hcomm : stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) ∘
        stalkMapLinear η.1 (locCompMap M F φ) =
        stalkMapLinear η.1 φ ∘
          stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₁)) := by
      ext z
      change (stalkMapLinear η.1 (Abelian.image.ι _)).comp
          (stalkMapLinear η.1 (locCompMap M F φ)) z =
        (stalkMapLinear η.1 φ).comp (stalkMapLinear η.1 (Abelian.image.ι _)) z
      rw [stalkMapLinear_comp, stalkMapLinear_comp, locCompMap_fac]
    refine ⟨fun a b hab ↦ hι₁.1 (hbij.1 ?_), fun y ↦ ?_⟩
    · have := congrArg (stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂))) hab
      change (stalkMapLinear η.1 (Abelian.image.ι _) ∘
          stalkMapLinear η.1 (locCompMap M F φ)) a =
        (stalkMapLinear η.1 (Abelian.image.ι _) ∘
          stalkMapLinear η.1 (locCompMap M F φ)) b at this
      rwa [hcomm] at this
    · obtain ⟨w, hw⟩ :=
        hbij.2 (stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) y)
      obtain ⟨a, ha⟩ := hι₁.2 w
      refine ⟨a, hι₂.1 ?_⟩
      change (stalkMapLinear η.1 (Abelian.image.ι _) ∘
        stalkMapLinear η.1 (locCompMap M F φ)) a = _
      rw [hcomm, Function.comp_apply, ha, hw]
  · have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₁ (hη₁ η hη)
    have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₂ (hη₂ η hη)
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

lemma valSnapperSheaf_locComp_add_of_exact_stalk {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    {𝒬₁ 𝒬₂ 𝒬₃ : 𝒳.Modules}
    [𝒬₁.IsCoherent] [𝒬₂.IsCoherent] [𝒬₃.IsCoherent]
    [(locComp M F 𝒬₁).IsCoherent] [(locComp M F 𝒬₂).IsCoherent]
    [(locComp M F 𝒬₃).IsCoherent]
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₁)
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₂)
    (ht₃ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₃)
    (hη₁ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₁) = 0)
    (hη₂ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₂) = 0)
    (hη₃ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₃) = 0)
    (u : 𝒬₁ ⟶ 𝒬₂) (v : 𝒬₂ ⟶ 𝒬₃) (huv : u ≫ v = 0)
    (hu_inj : Function.Injective (stalkMapLinear ξ.1 u))
    (hv_surj : Function.Surjective (stalkMapLinear ξ.1 v))
    (hexact : LinearMap.ker (stalkMapLinear ξ.1 v) ≤ LinearMap.range (stalkMapLinear ξ.1 u))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₂)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂) ℒs =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₁)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁) ℒs +
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₃)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₃) ℒs := by
  let R := NormedField.valuationSubring K
  let uL : locComp M F 𝒬₁ ⟶ locComp M F 𝒬₂ := locCompMap M F u
  let vL : locComp M F 𝒬₂ ⟶ locComp M F 𝒬₃ := locCompMap M F v
  let K₀ := Abelian.image uL
  let C₀ := cokernel (Abelian.image.ι uL)
  have _ : K₀.IsCoherent := isCoherent_image_eval uL
  have _ : C₀.IsCoherent := inferInstance
  have hS : (ShortComplex.mk (Abelian.image.ι uL) (cokernel.π (Abelian.image.ι uL))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := inferInstance
      epi_g := inferInstance }
  have htK₀ : IsBaseTorsion R 𝒳 K₀ :=
    isBaseTorsion_sub_mono_eval (Abelian.image.ι uL)
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂)
  have htC₀ : IsBaseTorsion R 𝒳 C₀ :=
    isBaseTorsion_of_epi (cokernel.π (Abelian.image.ι uL))
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂)
  have hadd := valSnapperSheaf_add_of_shortExact K 𝒳 (X.varietyDim K) hS htK₀ htC₀ ℒs
  have hι_uL_inj : ∀ x, Function.Injective (stalkMapLinear x (Abelian.image.ι uL)) := fun x ↦
    stalkMapLinear_injective_of_mono x (Abelian.image.ι uL)
  have hπ_uL_surj : ∀ x,
      Function.Surjective (stalkMapLinear x (cokernel.π (Abelian.image.ι uL))) :=
    fun x ↦ stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π (Abelian.image.ι uL)) x
  let φ₁ : locComp M F 𝒬₁ ⟶ K₀ := Abelian.factorThruImage uL
  have hφ₁_bij : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Bijective (stalkMapLinear η.1 φ₁) := fun η ↦ by
    by_cases hη : η = ξ
    · subst hη
      have hι₁ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₁ hξ_nv
      have hinj_uL : Function.Injective (stalkMapLinear η.1 uL) := fun a b hab ↦ by
        apply hι₁.1; apply hu_inj
        have h1 : stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂))
            (stalkMapLinear η.1 uL a) =
            stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂))
              (stalkMapLinear η.1 uL b) := congrArg _ hab
        change (stalkMapLinear η.1 (Abelian.image.ι _) ∘ₗ stalkMapLinear η.1 uL) a =
          (stalkMapLinear η.1 (Abelian.image.ι _) ∘ₗ stalkMapLinear η.1 uL) b at h1
        dsimp only [uL] at h1
        rw [stalkMapLinear_comp, locCompMap_fac, ← stalkMapLinear_comp] at h1
        simpa using h1
      have hinj_φ₁ : Function.Injective (stalkMapLinear η.1 φ₁) := fun a b hab ↦
        hinj_uL (by
          have hcomp : stalkMapLinear η.1 (φ₁ ≫ Abelian.image.ι uL) a =
              stalkMapLinear η.1 (φ₁ ≫ Abelian.image.ι uL) b := by
            rw [← stalkMapLinear_comp, LinearMap.comp_apply, LinearMap.comp_apply, hab]
          rwa [Abelian.image.fac uL] at hcomp)
      exact ⟨hinj_φ₁, stalkMapLinear_surjective_of_epi_of_isAffine φ₁ η.1⟩
    · have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₁ (hη₁ η hη)
      have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₂ (hη₂ η hη)
      have _ : Subsingleton (K₀.presheaf.stalk η.1) :=
        ⟨fun a b ↦ hι_uL_inj η.1 (Subsingleton.elim _ _)⟩
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  have huvL : uL ≫ vL = 0 := by
    rw [← cancel_mono (Abelian.image.ι (multSectionMor M F 𝒬₃)), Category.assoc,
      locCompMap_fac, ← Category.assoc, locCompMap_fac, Category.assoc, huv, Limits.comp_zero,
      Limits.zero_comp]
  have hι_vL : Abelian.image.ι uL ≫ vL = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage uL), ← Category.assoc, Abelian.image.fac]
    exact huvL
  let φ₃ : C₀ ⟶ locComp M F 𝒬₃ := cokernel.desc (Abelian.image.ι uL) vL hι_vL
  have hφ₃_bij : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Bijective (stalkMapLinear η.1 φ₃) := fun η ↦ by
    by_cases hη : η = ξ
    · subst hη
      have hι₁ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₁ hξ_nv
      have hι₂ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₂ hξ_nv
      have hι₃ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₃ hξ_nv
      have hcomm_v : stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₃)) ∘ₗ
          stalkMapLinear η.1 vL =
          stalkMapLinear η.1 v ∘ₗ
            stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) := by
        rw [stalkMapLinear_comp, stalkMapLinear_comp, locCompMap_fac]
      have hcomm_u : stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) ∘ₗ
          stalkMapLinear η.1 uL =
          stalkMapLinear η.1 u ∘ₗ
            stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₁)) := by
        rw [stalkMapLinear_comp, stalkMapLinear_comp, locCompMap_fac]
      have hvL_surj : Function.Surjective (stalkMapLinear η.1 vL) := fun y ↦ by
        obtain ⟨z₂, hz₂⟩ :=
          hv_surj (stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₃)) y)
        obtain ⟨x, hx⟩ := hι₂.2 z₂
        refine ⟨x, hι₃.1 ?_⟩
        change (stalkMapLinear η.1 (Abelian.image.ι _) ∘ₗ stalkMapLinear η.1 vL) x = _
        rw [hcomm_v, LinearMap.comp_apply, hx, hz₂]
      have hinj_φ₃ : Function.Injective (stalkMapLinear η.1 φ₃) := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        obtain ⟨x, rfl⟩ := hπ_uL_surj η.1 c
        have hvLx : stalkMapLinear η.1 vL x = 0 := by
          have h1 : (stalkMapLinear η.1 φ₃ ∘ₗ
              stalkMapLinear η.1 (cokernel.π (Abelian.image.ι uL))) x = 0 := hc
          rwa [stalkMapLinear_comp, cokernel.π_desc] at h1
        have hmem_ker : stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) x ∈
            LinearMap.ker (stalkMapLinear η.1 v) := by
          rw [LinearMap.mem_ker]
          change (stalkMapLinear η.1 v ∘ₗ
            stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂))) x = 0
          rw [← hcomm_v, LinearMap.comp_apply, hvLx, map_zero]
        obtain ⟨w₁, hw₁⟩ := hexact hmem_ker
        obtain ⟨x₁, hx₁⟩ := hι₁.2 w₁
        have hx_eq : x = stalkMapLinear η.1 uL x₁ := hι₂.1 (by
          change _ = (stalkMapLinear η.1 (Abelian.image.ι _) ∘ₗ stalkMapLinear η.1 uL) x₁
          rw [hcomm_u, LinearMap.comp_apply, hx₁, hw₁])
        rw [hx_eq]
        have hcomp_uL : uL ≫ cokernel.π (Abelian.image.ι uL) = 0 := by
          calc uL ≫ cokernel.π (Abelian.image.ι uL)
              = (Abelian.factorThruImage uL ≫ Abelian.image.ι uL) ≫
                  cokernel.π (Abelian.image.ι uL) := by rw [Abelian.image.fac]
            _ = Abelian.factorThruImage uL ≫ (Abelian.image.ι uL ≫
                  cokernel.π (Abelian.image.ι uL)) := Category.assoc _ _ _
            _ = 0 := by rw [cokernel.condition, Limits.comp_zero]
        change (stalkMapLinear η.1 (cokernel.π (Abelian.image.ι uL)) ∘ₗ
          stalkMapLinear η.1 uL) x₁ = 0
        rw [stalkMapLinear_comp, hcomp_uL, stalkMapLinear_zero, LinearMap.zero_apply]
      refine ⟨hinj_φ₃, fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ := hvL_surj y
      refine ⟨stalkMapLinear η.1 (cokernel.π (Abelian.image.ι uL)) x, ?_⟩
      change (stalkMapLinear η.1 φ₃ ∘ₗ
        stalkMapLinear η.1 (cokernel.π (Abelian.image.ι uL))) x = y
      rw [stalkMapLinear_comp, cokernel.π_desc]; exact hx
    · have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₂ (hη₂ η hη)
      have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₃ (hη₃ η hη)
      have _ : Subsingleton (C₀.presheaf.stalk η.1) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨x, rfl⟩ := hπ_uL_surj η.1 a
        obtain ⟨y, rfl⟩ := hπ_uL_surj η.1 b
        rw [Subsingleton.elim x y]
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  rw [hadd,
    valSnapperSheaf_congr_of_stalk_bijective h𝒳
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁) htK₀ φ₁ hφ₁_bij ℒs,
    valSnapperSheaf_congr_of_stalk_bijective h𝒳 htC₀
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₃) φ₃ hφ₃_bij ℒs]

lemma valSnapperSheaf_locComp_le_of_stalk_surjective {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    {𝒬₁ 𝒬₂ : 𝒳.Modules} [𝒬₁.IsCoherent] [𝒬₂.IsCoherent]
    [(locComp M F 𝒬₁).IsCoherent] [(locComp M F 𝒬₂).IsCoherent]
    (ht₁ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₁)
    (ht₂ : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬₂)
    (hη₁ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₁) = 0)
    (hη₂ : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F 𝒬₂) = 0)
    (φ : 𝒬₁ ⟶ 𝒬₂) (hsurj : Function.Surjective (stalkMapLinear ξ.1 φ))
    (H : InvertibleSheaf 𝒳) (hH : H.IsGloballyGenerated) :
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₂)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂) (fun _ ↦ H) ≤
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₁)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁) (fun _ ↦ H) := by
  let R := NormedField.valuationSubring K
  let φL : locComp M F 𝒬₁ ⟶ locComp M F 𝒬₂ := locCompMap M F φ
  let K₀ := kernel φL
  let C₀ := cokernel (kernel.ι φL)
  have _ : K₀.IsCoherent := inferInstance
  have _ : C₀.IsCoherent := inferInstance
  have hS : (ShortComplex.mk (kernel.ι φL) (cokernel.π (kernel.ι φL))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := inferInstance
      epi_g := inferInstance }
  have htK₀ : IsBaseTorsion R 𝒳 K₀ :=
    isBaseTorsion_sub_mono_eval (kernel.ι φL)
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁)
  have htC₀ : IsBaseTorsion R 𝒳 C₀ :=
    isBaseTorsion_of_epi (cokernel.π (kernel.ι φL))
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₁)
  have hadd :=
    valSnapperSheaf_add_of_shortExact K 𝒳 (X.varietyDim K) hS htK₀ htC₀ (fun _ ↦ H)
  let ψ : C₀ ⟶ locComp M F 𝒬₂ := cokernel.desc (kernel.ι φL) φL (kernel.condition φL)
  have hψ_bij : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Bijective (stalkMapLinear η.1 ψ) := fun η ↦ by
    have hπ_surj := stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π (kernel.ι φL)) η.1
    by_cases hη : η = ξ
    · subst hη
      have hι₁ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₁ hξ_nv
      have hι₂ := stalkMapLinear_locComp_iota_bijective η.1 M F 𝒬₂ hξ_nv
      have hcomm : stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) ∘ₗ
          stalkMapLinear η.1 φL =
          stalkMapLinear η.1 φ ∘ₗ
            stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₁)) := by
        rw [stalkMapLinear_comp, stalkMapLinear_comp, locCompMap_fac]
      have hφL_surj : Function.Surjective (stalkMapLinear η.1 φL) := fun y ↦ by
        obtain ⟨z₁, hz₁⟩ :=
          hsurj (stalkMapLinear η.1 (Abelian.image.ι (multSectionMor M F 𝒬₂)) y)
        obtain ⟨x, hx⟩ := hι₁.2 z₁
        refine ⟨x, hι₂.1 ?_⟩
        change (stalkMapLinear η.1 (Abelian.image.ι _) ∘ₗ stalkMapLinear η.1 φL) x = _
        rw [hcomm, LinearMap.comp_apply, hx, hz₁]
      have hinj_ψ : Function.Injective (stalkMapLinear η.1 ψ) := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        obtain ⟨x, rfl⟩ := hπ_surj c
        have hφLx : stalkMapLinear η.1 φL x = 0 := by
          have h1 : (stalkMapLinear η.1 ψ ∘ₗ
              stalkMapLinear η.1 (cokernel.π (kernel.ι φL))) x = 0 := hc
          rwa [stalkMapLinear_comp, cokernel.π_desc] at h1
        have hψ_fac : ψ = Abelian.coimageImageComparison φL ≫ Abelian.image.ι φL := by
          rw [← cancel_epi (cokernel.π (kernel.ι φL)), cokernel.π_desc]
          exact (Abelian.coimage_image_factorisation φL).symm
        have _ : Mono ψ := by
          rw [hψ_fac]
          exact mono_comp _ _
        exact stalkMapLinear_injective_of_mono η.1 ψ (hc.trans (map_zero _).symm)
      exact ⟨hinj_ψ, fun y ↦ by
        obtain ⟨x, hx⟩ := hφL_surj y
        refine ⟨stalkMapLinear η.1 (cokernel.π (kernel.ι φL)) x, ?_⟩
        change (stalkMapLinear η.1 ψ ∘ₗ
          stalkMapLinear η.1 (cokernel.π (kernel.ι φL))) x = y
        rw [stalkMapLinear_comp, cokernel.π_desc, hx]⟩
    · have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₁ (hη₁ η hη)
      have _ := stalkMapLinear_locComp_subsingleton η.1 M F 𝒬₂ (hη₂ η hη)
      have _ : Subsingleton (C₀.presheaf.stalk η.1) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨x, rfl⟩ := hπ_surj a
        obtain ⟨y, rfl⟩ := hπ_surj b
        rw [Subsingleton.elim x y]
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  have hC₀_eq : valSnapperSheaf K 𝒳 (X.varietyDim K) C₀ htC₀ (fun _ ↦ H) =
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F 𝒬₂)
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂) (fun _ ↦ H) :=
    valSnapperSheaf_congr_of_stalk_bijective h𝒳 htC₀
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht₂) ψ hψ_bij (fun _ ↦ H)
  have hK₀_nonneg : 0 ≤ valSnapperSheaf K 𝒳 (X.varietyDim K) K₀ htK₀ (fun _ ↦ H) :=
    valSnapperSheaf_nonneg_of_isGloballyGenerated K 𝒳 (X.varietyDim K) (by
      have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
      exact (topologicalKrullDim_specialFiber_le K h𝒳 (specialFiberFst R 𝒳)
        (IsPullback.of_hasPullback _ _)).trans_lt
        (Nat.cast_lt.mpr (Nat.lt_succ_self (X.varietyDim K)))) K₀ htK₀ H hH
  linarith

lemma cokernel_globalSectionsSmul_pow_kill {R : Type u} [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] (π : R) (k : ℕ) :
    let f := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      ((Scheme.Modules.baseRingToGlobalSections R 𝒳 π) ^ k)
    (cokernel f).globalSectionsSmul
      ((Scheme.Modules.baseRingToGlobalSections R 𝒳 π) ^ k) = 0 := by
  intro f
  rw [← cancel_epi (cokernel.π f), ← Scheme.Modules.globalSectionsSmul_naturality]
  exact cokernel.condition f

lemma stalkMapLinear_multSectionMor_eq_zero_of_epi {𝒳 : Scheme.{u}} (x : 𝒳)
    (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤)) {𝒬₁ 𝒬₂ : 𝒳.Modules}
    [𝒬₁.IsQuasicoherent] [𝒬₂.IsQuasicoherent] (p : 𝒬₁ ⟶ 𝒬₂) [Epi p]
    (h₁ : stalkMapLinear x (multSectionMor M F 𝒬₁) = 0) :
    stalkMapLinear x (multSectionMor M F 𝒬₂) = 0 := by
  have hSp : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
      mono_f := inferInstance
      epi_g := inferInstance }
  have _ : Epi (M.dual.obj ◁ p) :=
    (Scheme.Modules.shortExact_map_tensorLeft M.dual.obj hSp).epi_g
  have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine (M.dual.obj ◁ p) x
  ext y
  obtain ⟨z, rfl⟩ := hsurj y
  change (stalkMapLinear x (multSectionMor M F 𝒬₂) ∘ₗ
    stalkMapLinear x (M.dual.obj ◁ p)) z = 0
  rw [stalkMapLinear_comp, multSectionMor_naturality, ← stalkMapLinear_comp, h₁]
  simp

lemma valSnapperSheaf_locComp_npow_eval {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (N : ℕ) (hN : 1 ≤ N) (M : InvertibleSheaf 𝒳) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K X 𝒳 h𝒳) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    (hη_zero : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F
        (cokernel ((InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
          ((Scheme.Modules.baseRingToGlobalSections
            (NormedField.valuationSubring K) 𝒳 π) ^ N)))) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let fN := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      ((Scheme.Modules.baseRingToGlobalSections R 𝒳 π) ^ N)
    let _ : Flat (𝒳 ↘ Spec (.of R)) := h𝒳.flat_model
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (InvertibleSheaf.trivial 𝒳).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.trivial 𝒳).obj)
    let _ : (cokernel fN).IsCoherent := inferInstance
    let _ : (locComp M F (cokernel fN)).IsCoherent := isCoherent_locComp M F (cokernel fN)
    let htN : IsBaseTorsion R 𝒳 (cokernel fN) := ⟨π ^ N, by
      intro h; apply hπ0; exact eq_zero_of_pow_eq_zero (congrArg Subtype.val h), by
      simpa only [map_pow] using cokernel_globalSectionsSmul_pow_kill π N⟩
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel fN))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htN) ℒs =
      (N : ℝ) * (-Real.log ‖(π : K)‖) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2)
          (X.varietyDim K) ℒs : ℝ) := by
  intro R fN _ _ _ _ _ htN _
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let gpow : ℕ → ((InvertibleSheaf.trivial 𝒳).obj ⟶ (InvertibleSheaf.trivial 𝒳).obj) :=
    fun k ↦ (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      ((Scheme.Modules.baseRingToGlobalSections R 𝒳 π) ^ k)
  have hgpow_mono : ∀ k : ℕ, Mono (gpow k) := fun k ↦ by
    have hk0 : π ^ k ≠ 0 := fun h ↦ hπ0 (eq_zero_of_pow_eq_zero (congrArg Subtype.val h))
    simpa only [gpow, map_pow] using
      mono_globalSectionsSmul_of_invertible (InvertibleSheaf.trivial 𝒳) hk0
  have hgpow_add : ∀ a b : ℕ, gpow (a + b) = gpow a ≫ gpow b := fun a b ↦ by
    dsimp only [gpow]
    rw [pow_add, mul_comm, Scheme.Modules.globalSectionsSmul_mul]
  let epiFromN : ∀ {k : ℕ} (hk : k ≤ N), cokernel (gpow N) ⟶ cokernel (gpow k) :=
    fun {k} hk ↦ cokernel.desc (gpow N) (cokernel.π (gpow k)) (by
      rw [← Nat.sub_add_cancel hk, hgpow_add (N - k) k, Category.assoc,
        cokernel.condition, Limits.comp_zero])
  have hepiFromN : ∀ {k : ℕ} (hk : k ≤ N), Epi (epiFromN hk) := fun {k} hk ↦ by
    have hcomp : cokernel.π (gpow N) ≫ epiFromN hk = cokernel.π (gpow k) :=
      cokernel.π_desc _ _ _
    exact epi_of_epi_fac hcomp
  have hη_le : ∀ {k : ℕ} (_ : k ≤ N) (η : topSpecialFiberPoints K X 𝒳 h𝒳),
      η ≠ ξ → stalkMapLinear η.1 (multSectionMor M F (cokernel (gpow k))) = 0 := by
    intro k hk η hne
    have _ := hepiFromN hk
    exact stalkMapLinear_multSectionMor_eq_zero_of_epi η.1 M F (epiFromN hk) (hη_zero η hne)
  have ht_k : ∀ k : ℕ, IsBaseTorsion R 𝒳 (cokernel (gpow k)) := fun k ↦ ⟨π ^ k, by
    intro h; apply hπ0; exact eq_zero_of_pow_eq_zero (congrArg Subtype.val h), by
    simpa only [gpow, map_pow] using cokernel_globalSectionsSmul_pow_kill π k⟩
  have hcoh_k : ∀ k : ℕ, (locComp M F (cokernel (gpow k))).IsCoherent :=
    fun k ↦ isCoherent_locComp M F (cokernel (gpow k))
  have hstep : ∀ {k : ℕ} (hk : k + 1 ≤ N),
      let _ := hcoh_k (k + 1)
      let _ := hcoh_k 1
      let _ := hcoh_k k
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow (k + 1))))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k (k + 1))) ℒs =
        valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow 1)))
            (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k 1)) ℒs +
          valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow k)))
            (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k k)) ℒs := by
    intro k hk _ _ _
    have _ : Mono (gpow k) := hgpow_mono k
    have hcomp1 : gpow (k + 1) = gpow 1 ≫ gpow k := by rw [← hgpow_add 1 k, Nat.add_comm]
    let e_cok : cokernel (gpow (k + 1)) ≅ cokernel (gpow 1 ≫ gpow k) :=
      eqToIso (congrArg
        (fun f : (InvertibleSheaf.trivial 𝒳).obj ⟶ (InvertibleSheaf.trivial 𝒳).obj ↦
          cokernel f)
        hcomp1)
    have _ : (locComp M F (cokernel (gpow 1 ≫ gpow k))).IsCoherent :=
      isCoherent_locComp M F (cokernel (gpow 1 ≫ gpow k))
    have hcongr : valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow (k + 1))))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k (k + 1))) ℒs =
        valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow 1 ≫ gpow k)))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _)
            (isBaseTorsion_of_iso e_cok (ht_k (k + 1)))) ℒs := by
      have _ : Epi e_cok.hom := inferInstance
      refine valSnapperSheaf_locComp_congr_of_stalk_bijective h𝒳 M F ξ hξ_nv
        (ht_k (k + 1)) (isBaseTorsion_of_iso e_cok (ht_k (k + 1)))
        (hη_le hk) (fun η hne ↦
          stalkMapLinear_multSectionMor_eq_zero_of_epi η.1 M F e_cok.hom (hη_le hk η hne))
        e_cok.hom ?_ ℒs
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨stalkMapLinear ξ.1 e_cok.inv y, ?_⟩⟩
      · have h1 := congrArg (stalkMapLinear ξ.1 e_cok.inv) hab
        change (stalkMapLinear ξ.1 e_cok.inv ∘ₗ stalkMapLinear ξ.1 e_cok.hom) a =
          (stalkMapLinear ξ.1 e_cok.inv ∘ₗ stalkMapLinear ξ.1 e_cok.hom) b at h1
        rwa [stalkMapLinear_comp, e_cok.hom_inv_id, stalkMapLinear_id] at h1
      · change (stalkMapLinear ξ.1 e_cok.hom ∘ₗ stalkMapLinear ξ.1 e_cok.inv) y = y
        rw [stalkMapLinear_comp, e_cok.inv_hom_id, stalkMapLinear_id]; rfl
    rw [hcongr]
    let u_s : cokernel (gpow 1) ⟶ cokernel (gpow 1 ≫ gpow k) :=
      cokernel.desc (gpow 1) (gpow k ≫ cokernel.π (gpow 1 ≫ gpow k)) (by
        rw [← Category.assoc, cokernel.condition])
    let v_s : cokernel (gpow 1 ≫ gpow k) ⟶ cokernel (gpow k) :=
      cokernel.desc (gpow 1 ≫ gpow k) (cokernel.π (gpow k)) (by
        rw [Category.assoc, cokernel.condition, Limits.comp_zero])
    have huv_s : u_s ≫ v_s = 0 := by
      rw [← cancel_epi (cokernel.π (gpow 1)), ← Category.assoc, cokernel.π_desc,
        Category.assoc, cokernel.π_desc, cokernel.condition, Limits.comp_zero]
    have hS : (ShortComplex.mk u_s v_s huv_s).ShortExact :=
      cokernel_comp_shortExact (gpow 1) (gpow k)
    have hu_inj : Function.Injective (stalkMapLinear ξ.1 u_s) := by
      have _ := hS.mono_f
      exact stalkMapLinear_injective_of_mono ξ.1 u_s
    have hv_surj : Function.Surjective (stalkMapLinear ξ.1 v_s) := by
      have _ := hS.epi_g
      exact stalkMapLinear_surjective_of_epi_of_isAffine v_s ξ.1
    have hexact :
        LinearMap.ker (stalkMapLinear ξ.1 v_s) ≤ LinearMap.range (stalkMapLinear ξ.1 u_s) := by
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have hloc : Function.Exact (stalkMapLinear ξ.1 u_s) (stalkMapLinear ξ.1 v_s) :=
        stalkMapLinear_exact_of_shortExact ξ.1 hS
      exact (hloc y).mp hy
    exact valSnapperSheaf_locComp_add_of_exact_stalk h𝒳 M F ξ hξ_nv
      (ht_k 1) (isBaseTorsion_of_iso e_cok (ht_k (k + 1))) (ht_k k)
      (hη_le (Nat.le_trans (Nat.le_add_left 1 k) (Nat.add_comm k 1 ▸ hk)))
      (fun η hne ↦ by
        have _ : Epi e_cok.hom := inferInstance
        exact stalkMapLinear_multSectionMor_eq_zero_of_epi η.1 M F e_cok.hom (hη_le hk η hne))
      (hη_le (Nat.le_trans (Nat.le_succ k) hk))
      u_s v_s huv_s hu_inj hv_surj hexact ℒs
  have hind : ∀ k : ℕ, k ≤ N →
      let _ := hcoh_k k
      let _ := hcoh_k 1
      valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow k)))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k k)) ℒs =
        (k : ℝ) * valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow 1)))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k 1)) ℒs := by
    intro k hk _ _
    induction k with
    | zero =>
      have hg0 : gpow 0 = 𝟙 (InvertibleSheaf.trivial 𝒳).obj := by
        dsimp only [gpow]; rw [pow_zero]; exact Scheme.Modules.globalSectionsSmul_one _
      have h_pi0 : cokernel.π (gpow 0) = 0 := by
        have _ : Epi (gpow 0) := by rw [hg0]; infer_instance
        exact (cancel_epi (gpow 0)).mp (by rw [cokernel.condition, Limits.comp_zero])
      have hzero_loc : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
          Subsingleton ((locComp M F (cokernel (gpow 0))).presheaf.stalk η.1) := fun η ↦ by
        have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π (gpow 0)) η.1
        have _ : Subsingleton ((cokernel (gpow 0)).presheaf.stalk η.1) := by
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
          rw [h_pi0, stalkMapLinear_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        exact (stalkMapLinear_injective_of_mono η.1 (Abelian.image.ι _)).subsingleton
      have hdim_lt : topologicalKrullDim (specialFiberSupport R
            (locComp M F (cokernel (gpow 0))) : Set (specialFiber R 𝒳)) <
          (X.varietyDim K : WithBot ℕ∞) :=
        topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦
          not_nontrivial_iff_subsingleton.mpr (hzero_loc ⟨specialFiberFst R 𝒳 z, hm⟩) hz
      have h0 : valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow 0)))
            (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k 0)) ℒs = 0 :=
        valSnapperSheaf_eq_zero_of_dim_lt K 𝒳 (X.varietyDim K) _ _ ℒs hdim_lt
      simp [h0]
    | succ k ih =>
      rw [hstep hk, ih (Nat.le_of_succ_le hk), Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]
  have _ := hcoh_k 1
  rw [hind N le_rfl]
  have h1 : valSnapperSheaf K 𝒳 (X.varietyDim K) (locComp M F (cokernel (gpow 1)))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) (ht_k 1)) ℒs =
      (-Real.log ‖(π : K)‖) * (((𝒳 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒳
          (closedPoint_of_mem_topSpecialFiberPoints h𝒳 ξ.2)
          (X.varietyDim K) ℒs : ℝ) := by
    have hpow1 : gpow 1 = (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒳 π) := by
      dsimp only [gpow]; rw [pow_one]
    have hη1 : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η.1 (multSectionMor M F
          (cokernel ((InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
            (Scheme.Modules.baseRingToGlobalSections R 𝒳 π)))) = 0 := by
      intro η hne
      convert hη_le hN η hne using 4
      rw [hpow1]
    have heval := valSnapperSheaf_component_eval K h𝒳 hπ0 hπ1 ξ hξ_nv hη1 ℒs
    convert heval using 4
  rw [h1]
  ring

end GeneralSplitting

end AlgebraicGeometry.ValEvaluation
