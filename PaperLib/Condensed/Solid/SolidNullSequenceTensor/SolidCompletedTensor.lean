/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Condensed.Solid.SolidNullSequenceTensor.SolidIntMeasures
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Condensed.Explicit
import Mathlib.Condensed.Light.Explicit
import Mathlib.Condensed.Light.Limits
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Topology.Category.Profinite.Nobeling.Induction
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Universal Solid Completed Tensor Product, Distributivity, and Solidity Witnesses

Develops the universal solid completed tensor product `M ⊗^■ N` in `LightCondAb`
(`IsLightSolidTensorProduct`), symmetry, solidification invariance, associativity, profinite
product tensor identifications (`locallyConstantProdTensorEquiv`, `solidIntMeasureProdEquiv`),
condensed solid tensor distributivity over profinite products and products of `ℤ`
(`profiniteSolidProdIsoPiDiscrete`, `profiniteSolid_prod_distributive_universal`,
`finsuppTensorDualEquiv`), and concrete nonzero positive and negative witnesses for both
condensed and light solidity, all proved under standard Lean axioms.

## Main results

* `Condensed.NuclearLiquidSolid.IsLightSolidification`, `.IsLightSolidTensorProduct`,
  `.isoAssocOfIsLightSolidTensorProduct`: universal solidification and solid completed tensor
  product in `LightCondAb`, with symmetry, solidification invariance, associativity, and unit laws.
* `Condensed.NuclearLiquidSolid.locallyConstantProdTensorEquiv`, `.solidIntMeasureProdEquiv`:
  `LC(S, ℤ) ⊗_ℤ LC(T, ℤ) ≃ₗ[ℤ] LC(S × T, ℤ)` and dual solid measure product equivalence.
* `Condensed.NuclearLiquidSolid.profiniteSolidProdIsoPiDiscrete`,
  `.profiniteSolid_prod_distributive_universal`, `.lightPiDiscreteIntTensorIso`,
  `.solidCompletedTensor_prod_distributive`, `.finsuppTensorDualEquiv`: solid tensor
  distributivity over finite/profinite products and dual free-module products.
* `Condensed.NuclearLiquidSolid.solid_positive_witnesses`,
  `.lightSolid_positive_and_negative_witnesses`, `.not_isSolid_lightNullSeqGenerator`: positive
  and negative witnesses for condensed and light solidity.
-/

public section

universe u v w

open CategoryTheory Limits Opposite Condensed
open PaperLib.Condensed.AbExactness Condensed.SolidStability
open scoped MonoidalCategory TensorProduct ZeroObject

namespace Condensed.NuclearLiquidSolid

noncomputable section

private lemma lc_sum_apply' {X : Type*} [TopologicalSpace X] {ι : Type*} (t : Finset ι)
    (g : ι → LocallyConstant X ℤ) (x : X) : (∑ i ∈ t, g i) x = ∑ i ∈ t, g i x :=
  map_sum (⟨⟨fun f : LocallyConstant X ℤ ↦ f x, rfl⟩, fun _ _ ↦ rfl⟩ :
    LocallyConstant X ℤ →+ ℤ) g t

/-! ### Section 1: Universal Solid Completed Tensor Product in `LightCondAb` -/

section SolidCompletedTensor

open OnePoint

section LightSolidTensor

/-- Universal light solidification property: `η : M ⟶ S` exhibits `S` as the solidification of `M`
in `LightCondAb` when `S` is solid and precomposition with `η` is bijective into every solid
object `A : LightCondAb`. -/
def IsLightSolidification (M S : LightCondAb) (η : M ⟶ S) : Prop :=
  IsSolid S ∧ ∀ A : LightCondAb, IsSolid A → Function.Bijective (fun f : S ⟶ A ↦ η ≫ f)

lemma isLightSolidification_def (M S : LightCondAb) (η : M ⟶ S) : IsLightSolidification M S η =
    (IsSolid S ∧ ∀ A : LightCondAb, IsSolid A → Function.Bijective (fun f : S ⟶ A ↦ η ≫ f)) := by
  rfl

/-- Unique-extension characterization of light solidification. -/
theorem isLightSolidification_iff_existsUnique (M S : LightCondAb) (η : M ⟶ S) :
    IsLightSolidification M S η ↔
      IsSolid S ∧ ∀ (A : LightCondAb), IsSolid A → ∀ (g : M ⟶ A), ∃! f : S ⟶ A, η ≫ f = g :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h g ↦ let ⟨f, hf⟩ := h.2 g
    ⟨f, hf, fun _ hf' ↦ h.1 (hf'.trans hf.symm)⟩,
    fun h ↦ ⟨fun f₁ f₂ heq ↦ let ⟨_, _, hu⟩ := h (η ≫ f₁)
      (hu f₁ rfl).trans (hu f₂ heq.symm).symm, fun g ↦ let ⟨f, hf, _⟩ := h g; ⟨f, hf⟩⟩⟩

/-- Uniqueness up to unique isomorphism in `LightCondAb` for light solidifications. -/
def isoOfIsLightSolidification {M S₁ S₂ : LightCondAb} {η₁ : M ⟶ S₁} {η₂ : M ⟶ S₂}
    (h₁ : IsLightSolidification M S₁ η₁) (h₂ : IsLightSolidification M S₂ η₂) : S₁ ≅ S₂ :=
  let φ := (h₁.2 S₂ h₂.1).2 η₂; let ψ := (h₂.2 S₁ h₁.1).2 η₁
  { hom := φ.choose, inv := ψ.choose
    hom_inv_id := (h₁.2 S₁ h₁.1).1 <| by
      have hφ : η₁ ≫ φ.choose = η₂ := φ.choose_spec
      have hψ : η₂ ≫ ψ.choose = η₁ := ψ.choose_spec
      dsimp only
      rw [← Category.assoc, hφ, hψ, Category.comp_id]
    inv_hom_id := (h₂.2 S₂ h₂.1).1 <| by
      have hφ : η₁ ≫ φ.choose = η₂ := φ.choose_spec
      have hψ : η₂ ≫ ψ.choose = η₁ := ψ.choose_spec
      dsimp only
      rw [← Category.assoc, hψ, hφ, Category.comp_id] }

@[simp] lemma isoOfIsLightSolidification_hom_comp {M S₁ S₂ : LightCondAb} {η₁ : M ⟶ S₁}
    {η₂ : M ⟶ S₂} (h₁ : IsLightSolidification M S₁ η₁) (h₂ : IsLightSolidification M S₂ η₂) :
    η₁ ≫ (isoOfIsLightSolidification h₁ h₂).hom = η₂ := ((h₁.2 S₂ h₂.1).2 η₂).choose_spec

/-- Universal solid completed tensor product `M ⊗^■ N` in `LightCondAb`: `ι : M ⊗ N ⟶ T` exhibits
`T` as the universal solidification of `M ⊗ N` in `LightCondAb`. -/
def IsLightSolidTensorProduct (M N T : LightCondAb) (ι : M ⊗ N ⟶ T) : Prop :=
  IsLightSolidification (M ⊗ N) T ι

lemma isLightSolidTensorProduct_def (M N T : LightCondAb) (ι : M ⊗ N ⟶ T) :
    IsLightSolidTensorProduct M N T ι = IsLightSolidification (M ⊗ N) T ι := by rfl

/-- Unique-extension characterization of the solid completed tensor product in `LightCondAb`. -/
theorem isLightSolidTensorProduct_iff_existsUnique (M N T : LightCondAb) (ι : M ⊗ N ⟶ T) :
    IsLightSolidTensorProduct M N T ι ↔ IsSolid T ∧ ∀ (A : LightCondAb), IsSolid A →
      ∀ (g : M ⊗ N ⟶ A), ∃! f : T ⟶ A, ι ≫ f = g :=
  isLightSolidification_iff_existsUnique (M ⊗ N) T ι

/-- Uniqueness up to unique isomorphism in `LightCondAb` for solid completed tensor products. -/
def isoOfIsLightSolidTensorProduct {M N T₁ T₂ : LightCondAb} {ι₁ : M ⊗ N ⟶ T₁}
    {ι₂ : M ⊗ N ⟶ T₂} (h₁ : IsLightSolidTensorProduct M N T₁ ι₁)
    (h₂ : IsLightSolidTensorProduct M N T₂ ι₂) : T₁ ≅ T₂ := isoOfIsLightSolidification h₁ h₂

@[simp] lemma isoOfIsLightSolidTensorProduct_hom_comp {M N T₁ T₂ : LightCondAb}
    {ι₁ : M ⊗ N ⟶ T₁} {ι₂ : M ⊗ N ⟶ T₂} (h₁ : IsLightSolidTensorProduct M N T₁ ι₁)
    (h₂ : IsLightSolidTensorProduct M N T₂ ι₂) :
    ι₁ ≫ (isoOfIsLightSolidTensorProduct h₁ h₂).hom = ι₂ :=
  isoOfIsLightSolidification_hom_comp h₁ h₂

/-- Symmetry of the solid completed tensor product: `M ⊗^■ N ≅ N ⊗^■ M` in `LightCondAb`. -/
theorem isLightSolidTensorProduct_symm {M N T : LightCondAb} {ι : M ⊗ N ⟶ T}
    (h : IsLightSolidTensorProduct M N T ι) :
    IsLightSolidTensorProduct N M T ((β_ N M).hom ≫ ι) := by
  refine ⟨h.1, fun A hA ↦ ?_⟩
  have hbij : Function.Bijective (fun g : M ⊗ N ⟶ A ↦ (β_ N M).hom ≫ g) :=
    ⟨fun _ _ heq ↦ (cancel_epi (β_ N M).hom).mp heq, fun g ↦ ⟨(β_ N M).inv ≫ g, by simp⟩⟩
  rw [show (fun f : T ⟶ A ↦ ((β_ N M).hom ≫ ι) ≫ f) = (fun g : M ⊗ N ⟶ A ↦ (β_ N M).hom ≫ g) ∘
    (fun f : T ⟶ A ↦ ι ≫ f) by ext f; simp [Category.assoc]]; exact hbij.comp (h.2 A hA)

/-- Left-solidification invariance of `IsLightSolidTensorProduct` via `isSolid_ihom`. -/
theorem isLightSolidTensorProduct_solidify_left {M M' N T : LightCondAb} {η : M ⟶ M'}
    (hη : IsLightSolidification M M' η) (ι' : M' ⊗ N ⟶ T) :
    IsLightSolidTensorProduct M' N T ι' ↔ IsLightSolidTensorProduct M N T (η ▷ N ≫ ι') := by
  have hL (A : LightCondAb) (hA : IsSolid A) :
      Function.Bijective (fun g : M' ⊗ N ⟶ A ↦ η ▷ N ≫ g) := by
    let e (X : LightCondAb) : (X ⊗ N ⟶ A) ≃ (X ⟶ (ihom N).obj A) :=
      ⟨fun g ↦ MonoidalClosed.curry ((β_ N X).hom ≫ g),
        fun k ↦ (β_ X N).hom ≫ MonoidalClosed.uncurry k,
        fun g ↦ by simp [MonoidalClosed.uncurry_curry],
        fun k ↦ by simp [MonoidalClosed.curry_uncurry]⟩
    have hcomm (g : M' ⊗ N ⟶ A) : e M (η ▷ N ≫ g) = η ≫ e M' g := by
      dsimp [e]; rw [← BraidedCategory.braiding_naturality_right_assoc,
        MonoidalClosed.curry_natural_left]
    rw [show (fun g : M' ⊗ N ⟶ A ↦ η ▷ N ≫ g) = (e M).symm ∘
        (fun k : M' ⟶ (ihom N).obj A ↦ η ≫ k) ∘ e M' from funext fun g ↦ by simp [← hcomm g]]
    exact (e M).symm.bijective.comp ((hη.2 _ (isSolid_ihom N A hA)).comp (e M').bijective)
  have hc (A : LightCondAb) : (fun f : T ⟶ A ↦ (η ▷ N ≫ ι') ≫ f) =
      (fun g : M' ⊗ N ⟶ A ↦ η ▷ N ≫ g) ∘ (fun f : T ⟶ A ↦ ι' ≫ f) := by ext f; simp [Category.assoc]
  refine ⟨fun h' ↦ ⟨h'.1, fun A hA ↦ hc A ▸ (hL A hA).comp (h'.2 A hA)⟩,
    fun h ↦ ⟨h.1, fun A hA ↦ ?_⟩⟩
  have hcomp := h.2 A hA; rw [hc A] at hcomp
  exact ⟨fun _ _ heq ↦ hcomp.1 (congrArg (fun g ↦ η ▷ N ≫ g) heq),
    fun g ↦ let ⟨f, hf⟩ := hcomp.2 (η ▷ N ≫ g); ⟨f, (hL A hA).1 hf⟩⟩

/-- Right-solidification invariance of `IsLightSolidTensorProduct` via `isSolid_ihom` and
symmetry. -/
theorem isLightSolidTensorProduct_solidify_right {M N N' T : LightCondAb} {η : N ⟶ N'}
    (hη : IsLightSolidification N N' η) (ι' : M ⊗ N' ⟶ T) :
    IsLightSolidTensorProduct M N' T ι' ↔ IsLightSolidTensorProduct M N T (M ◁ η ≫ ι') := by
  have h1 : IsLightSolidTensorProduct M N' T ι' ↔ IsLightSolidTensorProduct N' M T
      ((β_ N' M).hom ≫ ι') := ⟨isLightSolidTensorProduct_symm, fun h ↦ by
    simpa [← Category.assoc] using isLightSolidTensorProduct_symm h⟩
  have h2 : IsLightSolidTensorProduct M N T (M ◁ η ≫ ι') ↔ IsLightSolidTensorProduct N M T
      ((β_ N M).hom ≫ M ◁ η ≫ ι') := ⟨isLightSolidTensorProduct_symm, fun h ↦ by
    simpa [← Category.assoc] using isLightSolidTensorProduct_symm h⟩
  rw [h1, h2, isLightSolidTensorProduct_solidify_left hη,
    ← BraidedCategory.braiding_naturality_left_assoc]

/-- Simultaneous solidification invariance of `IsLightSolidTensorProduct`:
`(M^■ ⊗ N^■)^■ ≅ (M ⊗ N)^■`. -/
theorem isLightSolidTensorProduct_of_solidification {M M' N N' T : LightCondAb} {η₁ : M ⟶ M'}
    {η₂ : N ⟶ N'} (h₁ : IsLightSolidification M M' η₁) (h₂ : IsLightSolidification N N' η₂)
    (ι' : M' ⊗ N' ⟶ T) : IsLightSolidTensorProduct M' N' T ι' ↔
      IsLightSolidTensorProduct M N T (η₁ ▷ N ≫ (M' ◁ η₂ ≫ ι')) := by
  rw [isLightSolidTensorProduct_solidify_left h₁, isLightSolidTensorProduct_solidify_right h₂,
    MonoidalCategory.whisker_exchange_assoc]

private lemma assocLeftSolidification {M N P T₁₂ T_L : LightCondAb}
    {ι₁₂ : M ⊗ N ⟶ T₁₂} {ιL : T₁₂ ⊗ P ⟶ T_L}
    (h₁₂ : IsLightSolidTensorProduct M N T₁₂ ι₁₂) (hL : IsLightSolidTensorProduct T₁₂ P T_L ιL) :
    IsLightSolidification (M ⊗ (N ⊗ P)) T_L ((α_ M N P).inv ≫ ι₁₂ ▷ P ≫ ιL) := by
  have h1 := (isLightSolidTensorProduct_solidify_left h₁₂ ιL).mp hL; refine ⟨h1.1, fun A hA ↦ ?_⟩
  have hα : Function.Bijective (fun g : (M ⊗ N) ⊗ P ⟶ A ↦ (α_ M N P).inv ≫ g) :=
    ⟨fun _ _ heq ↦ (cancel_epi (α_ M N P).inv).mp heq, fun g ↦ ⟨(α_ M N P).hom ≫ g, by simp⟩⟩
  rw [show (fun f : T_L ⟶ A ↦ ((α_ M N P).inv ≫ ι₁₂ ▷ P ≫ ιL) ≫ f) = (fun g : (M ⊗ N) ⊗ P ⟶ A ↦
    (α_ M N P).inv ≫ g) ∘ (fun f : T_L ⟶ A ↦ (ι₁₂ ▷ P ≫ ιL) ≫ f) by ext f; simp [Category.assoc]]
  exact hα.comp (h1.2 A hA)

/-- **Associativity of the solid completed tensor product in `LightCondAb`**:
`(M ⊗^■ N) ⊗^■ P ≅ M ⊗^■ (N ⊗^■ P)`. -/
def isoAssocOfIsLightSolidTensorProduct {M N P T₁₂ T_L T₂₃ T_R : LightCondAb}
    {ι₁₂ : M ⊗ N ⟶ T₁₂} {ιL : T₁₂ ⊗ P ⟶ T_L} {ι₂₃ : N ⊗ P ⟶ T₂₃} {ιR : M ⊗ T₂₃ ⟶ T_R}
    (h₁₂ : IsLightSolidTensorProduct M N T₁₂ ι₁₂) (hL : IsLightSolidTensorProduct T₁₂ P T_L ιL)
    (h₂₃ : IsLightSolidTensorProduct N P T₂₃ ι₂₃) (hR : IsLightSolidTensorProduct M T₂₃ T_R ιR) :
    T_L ≅ T_R :=
  isoOfIsLightSolidification (assocLeftSolidification h₁₂ hL)
    ((isLightSolidTensorProduct_solidify_right h₂₃ ιR).mp hR)

lemma isoAssocOfIsLightSolidTensorProduct_hom_comp {M N P T₁₂ T_L T₂₃ T_R : LightCondAb}
    {ι₁₂ : M ⊗ N ⟶ T₁₂} {ιL : T₁₂ ⊗ P ⟶ T_L} {ι₂₃ : N ⊗ P ⟶ T₂₃} {ιR : M ⊗ T₂₃ ⟶ T_R}
    (h₁₂ : IsLightSolidTensorProduct M N T₁₂ ι₁₂) (hL : IsLightSolidTensorProduct T₁₂ P T_L ιL)
    (h₂₃ : IsLightSolidTensorProduct N P T₂₃ ι₂₃) (hR : IsLightSolidTensorProduct M T₂₃ T_R ιR) :
    ((α_ M N P).inv ≫ ι₁₂ ▷ P ≫ ιL) ≫
        (isoAssocOfIsLightSolidTensorProduct h₁₂ hL h₂₃ hR).hom =
      M ◁ ι₂₃ ≫ ιR :=
  isoOfIsLightSolidification_hom_comp (assocLeftSolidification h₁₂ hL)
    ((isLightSolidTensorProduct_solidify_right h₂₃ ιR).mp hR)

/-- When `M ⊗ N` is already solid, `M ⊗ N` itself is the solid completed tensor product. -/
theorem isLightSolidTensorProduct_of_isSolid_tensor {M N : LightCondAb} (hMN : IsSolid (M ⊗ N)) :
    IsLightSolidTensorProduct M N (M ⊗ N) (𝟙 (M ⊗ N)) :=
  ⟨hMN, fun _ _ ↦ ⟨fun _ _ h ↦ by simpa using h, fun g ↦ ⟨g, Category.id_comp g⟩⟩⟩

/-- Left-unit law for the solid completed tensor product: `𝟙_ LightCondAb ⊗^■ M ≅ M` when `M`
is light solid. -/
theorem isLightSolidTensorProduct_unit_left {M : LightCondAb} (hM : IsSolid M) :
    IsLightSolidTensorProduct (𝟙_ LightCondAb) M M (λ_ M).hom :=
  ⟨hM, fun _ _ ↦ ⟨fun _ _ heq ↦ (cancel_epi (λ_ M).hom).mp heq,
    fun g ↦ ⟨(λ_ M).inv ≫ g, Iso.hom_inv_id_assoc _ _⟩⟩⟩

end LightSolidTensor

/-! ### Section 2: Profinite Product Tensor Equivalences and Condensed Distributivity -/

private def lcCurry {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
    [CompactSpace T] (h : LocallyConstant (S × T) ℤ) :
    LocallyConstant S (LocallyConstant T ℤ) where
  toFun s := ⟨fun t ↦ h (s, t),
    h.isLocallyConstant.comp_continuous (continuous_const.prodMk continuous_id)⟩
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).mpr fun s ↦ by
    have htube (t : T) : ∃ U ∈ nhds s, ∃ V ∈ nhds t, ∀ s' ∈ U, ∀ t' ∈ V,
        h (s', t') = h (s, t') := by
      have hmem := (h.isLocallyConstant.isOpen_fiber (h (s, t))).mem_nhds rfl
      rw [nhds_prod_eq] at hmem; obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmem
      exact ⟨U, hU, V, hV, fun s' hs' t' ht' ↦
        (hUV ⟨hs', ht'⟩).trans (hUV ⟨mem_of_mem_nhds hU, ht'⟩).symm⟩
    choose U hU V hV hUV using htube
    obtain ⟨K, hK⟩ := isCompact_univ.elim_nhds_subcover V (fun t _ ↦ hV t)
    exact Filter.mem_of_superset ((Filter.biInter_finset_mem K).mpr fun t _ ↦ hU t) fun s' hs' ↦ by
      ext t; obtain ⟨t₀, ht₀, htV⟩ := Set.mem_iUnion₂.mp (hK.2 (Set.mem_univ t))
      exact hUV t₀ s' (Set.mem_iInter₂.mp hs' t₀ ht₀) t htV

private def lcProdMul (S : Type u) (T : Type v) [TopologicalSpace S] [TopologicalSpace T] :
    LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ →ₗ[ℤ] LocallyConstant (S × T) ℤ :=
  TensorProduct.lift <| LinearMap.mk₂ ℤ
    (fun f g ↦ ⟨fun p ↦ f p.1 * g p.2, (f.isLocallyConstant.comp_continuous continuous_fst).mul
      (g.isLocallyConstant.comp_continuous continuous_snd)⟩)
    (fun _ _ _ ↦ by ext; exact add_mul _ _ _) (fun _ _ _ ↦ by ext; exact mul_assoc _ _ _)
    (fun _ _ _ ↦ by ext; exact mul_add _ _ _) (fun _ _ _ ↦ by ext; exact mul_left_comm _ _ _)

/-- For compact spaces `S` and `T`, multiplication induces a canonical `ℤ`-linear isomorphism
`LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ ≃ₗ[ℤ] LocallyConstant (S × T) ℤ`. -/
def locallyConstantProdTensorEquiv (S : Type u) (T : Type v)
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T] [CompactSpace T] :
    LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ ≃ₗ[ℤ] LocallyConstant (S × T) ℤ :=
  LinearEquiv.ofBijective (lcProdMul S T) <| by
    classical
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x ↦ ?_, fun h ↦ ?_⟩
    · have hfin : ∃ (n : ℕ) (f : Fin n → LocallyConstant S ℤ) (g : Fin n → LocallyConstant T ℤ),
          x = ∑ i : Fin n, f i ⊗ₜ[ℤ] g i := by
        induction x using TensorProduct.inductionOn with
        | tmul f g => exact ⟨1, fun _ ↦ f, fun _ ↦ g, by simp⟩
        | add _ _ ha hb =>
          obtain ⟨n, f₁, g₁, rfl⟩ := ha
          obtain ⟨m, f₂, g₂, rfl⟩ := hb
          exact ⟨n + m, Fin.append f₁ f₂, Fin.append g₁ g₂, by
            rw [Fin.sum_univ_add]; congr 1 <;>
              exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]⟩
      obtain ⟨n, f, g, rfl⟩ := hfin; intro hx
      let q := Finset.univ.inf fun i : Fin n ↦ (f i).discreteQuotient
      let _ : Fintype q := Fintype.ofFinite q
      have hfq (i : Fin n) : q ≤ (f i).discreteQuotient := Finset.inf_le (Finset.mem_univ i)
      let H (y : q) := ∑ i : Fin n, (f i).lift (DiscreteQuotient.ofLE (hfq i) y) • g i
      have hx_eq : ∑ i : Fin n, f i ⊗ₜ[ℤ] g i =
          ∑ y : q, SolidIntMeasureSpace.indicator q y ⊗ₜ[ℤ] H y :=
        (Finset.sum_congr rfl fun i _ ↦ by
          conv_lhs => rw [SolidIntMeasureSpace.lc_eq_sum_indicator (f i) (hfq i)]
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.smul_tmul _ _ _).trans <|
          Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦
            (TensorProduct.tmul_sum _ _ _).symm
      rw [hx_eq] at hx ⊢; refine Finset.sum_eq_zero fun y _ ↦ ?_; have hHy : H y = 0 := by
        obtain ⟨s, hs⟩ := q.proj_surjective y; ext t
        have hev := congr_arg (fun k : LocallyConstant (S × T) ℤ ↦ k (s, t)) hx
        rw [map_sum, lc_sum_apply', Finset.sum_eq_single_of_mem y (Finset.mem_univ _)] at hev
        · change SolidIntMeasureSpace.indicator q y s * H y t = 0 at hev
          simpa [SolidIntMeasureSpace.indicator_apply, hs] using hev
        · intro y' _ hy'; change SolidIntMeasureSpace.indicator q y' s * H y' t = 0
          rw [SolidIntMeasureSpace.indicator_apply, hs,
            Set.indicator_of_notMem (fun h' ↦ hy' (Set.mem_singleton_iff.mp h').symm), zero_mul]
      simp [hHy]
    · let F := lcCurry h; let q := F.discreteQuotient; let _ : Fintype q := Fintype.ofFinite q
      refine ⟨∑ y : q, SolidIntMeasureSpace.indicator q y ⊗ₜ[ℤ] F.lift y, ?_⟩
      ext ⟨s, t⟩; rw [map_sum, lc_sum_apply',
        Finset.sum_eq_single_of_mem (q.proj s) (Finset.mem_univ _)]
      · change SolidIntMeasureSpace.indicator q (q.proj s) s * (F.lift (q.proj s)) t = h (s, t)
        rw [SolidIntMeasureSpace.indicator_apply, Set.indicator_of_mem rfl, one_mul]
        exact congr_arg (fun g : LocallyConstant T ℤ ↦ g t) (congr_fun F.lift_comp_proj s)
      · intro y _ hy; change SolidIntMeasureSpace.indicator q y s * (F.lift y) t = 0
        rw [SolidIntMeasureSpace.indicator_apply,
          Set.indicator_of_notMem (fun h' ↦ hy (Set.mem_singleton_iff.mp h').symm), zero_mul]

@[simp] lemma locallyConstantProdTensorEquiv_tmul {S : Type u} {T : Type v}
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T] [CompactSpace T]
    (f : LocallyConstant S ℤ) (g : LocallyConstant T ℤ) (p : S × T) :
    locallyConstantProdTensorEquiv S T (f ⊗ₜ[ℤ] g) p = f p.1 * g p.2 := by rfl

/-- Canonical identification `Hom_ℤ(LC(S, ℤ) ⊗_ℤ LC(T, ℤ), ℤ) ≃+ ℤ[S × T]■` for compact `S, T`. -/
def solidIntMeasureProdEquiv (S : Type u) (T : Type v)
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T] [CompactSpace T] :
    ((LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ) →ₗ[ℤ] ℤ) ≃+
      SolidIntMeasureSpace (S × T) where
  toFun Φ := (SolidIntMeasureSpace.evalLCEquiv (S × T)).symm
    (Φ.comp (locallyConstantProdTensorEquiv S T).symm.toLinearMap).toAddMonoidHom
  invFun μ := ((SolidIntMeasureSpace.evalLCEquiv (S × T) μ).toIntLinearMap).comp
    (locallyConstantProdTensorEquiv S T).toLinearMap
  map_add' _ _ := (SolidIntMeasureSpace.evalLCEquiv (S × T)).injective <| by ext h; simp
  left_inv Φ := LinearMap.ext fun x ↦ by
    let e := SolidIntMeasureSpace.evalLCEquiv (S × T)
    change e (e.symm _) _ = Φ x; rw [e.apply_symm_apply]
    exact congr_arg Φ ((locallyConstantProdTensorEquiv S T).symm_apply_apply x)
  right_inv μ := (SolidIntMeasureSpace.evalLCEquiv (S × T)).injective <| by
    let e := SolidIntMeasureSpace.evalLCEquiv (S × T)
    ext h; dsimp only; rw [e.apply_symm_apply]
    exact congr_arg (e μ) ((locallyConstantProdTensorEquiv S T).apply_symm_apply h)

@[simp] lemma solidIntMeasureProdEquiv_apply {S : Type u} {T : Type v}
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T] [CompactSpace T]
    (Φ : (LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ) →ₗ[ℤ] ℤ)
    (x : LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ) :
    (solidIntMeasureProdEquiv S T Φ).integrate (locallyConstantProdTensorEquiv S T x) = Φ x := by
  rw [← SolidIntMeasureSpace.evalLCEquiv_apply]
  dsimp [solidIntMeasureProdEquiv]
  rw [AddEquiv.apply_symm_apply]
  simp

@[simp] lemma solidIntMeasureProdEquiv_symm_apply {S : Type u} {T : Type v}
    [TopologicalSpace S] [CompactSpace S] [TopologicalSpace T] [CompactSpace T]
    (μ : SolidIntMeasureSpace (S × T)) (x : LocallyConstant S ℤ ⊗[ℤ] LocallyConstant T ℤ) :
    (solidIntMeasureProdEquiv S T).symm μ x =
      μ.integrate (locallyConstantProdTensorEquiv S T x) := by
  rw [← SolidIntMeasureSpace.evalLCEquiv_apply]
  rfl

/-- **Condensed product currying isomorphism** `∏_{I × J} ℤ ≅ ∏_I (∏_J ℤ)` in `CondensedAb.{u}`. -/
def piDiscreteIntProdIso (I J : Type u) :
    piDiscreteInt.{u} (I × J) ≅ ∏ᶜ (fun _ : ULift.{u + 1} I ↦ piDiscreteInt.{u} J) where
  hom := Pi.lift fun i ↦ Pi.lift fun j ↦
    Pi.π (fun _ : ULift.{u + 1} (I × J) ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⟨(i.down, j.down)⟩
  inv := Pi.lift fun p ↦ Pi.π (fun _ : ULift.{u + 1} I ↦ piDiscreteInt.{u} J) ⟨p.down.1⟩ ≫
      Pi.π (fun _ : ULift.{u + 1} J ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⟨p.down.2⟩
  hom_inv_id := by ext p; simp [Category.assoc]
  inv_hom_id := by ext i j; simp [Category.assoc]

@[simp] lemma piDiscreteIntProdIso_hom_π (I J : Type u)
    (i : ULift.{u + 1} I) (j : ULift.{u + 1} J) :
    (piDiscreteIntProdIso.{u} I J).hom ≫
        Pi.π (fun _ : ULift.{u + 1} I ↦ piDiscreteInt.{u} J) i ≫
        Pi.π (fun _ : ULift.{u + 1} J ↦ discreteRingMod (ULift.{u + 1} ℤ)) j =
      Pi.π (fun _ : ULift.{u + 1} (I × J) ↦ discreteRingMod (ULift.{u + 1} ℤ))
        ⟨(i.down, j.down)⟩ := by
  dsimp [piDiscreteIntProdIso]
  rw [← Category.assoc, limit.lift_π]
  exact limit.lift_π _ (Discrete.mk j)

@[simp] lemma piDiscreteIntProdIso_inv_π (I J : Type u) (p : ULift.{u + 1} (I × J)) :
    (piDiscreteIntProdIso.{u} I J).inv ≫
        Pi.π (fun _ : ULift.{u + 1} (I × J) ↦ discreteRingMod (ULift.{u + 1} ℤ)) p =
      Pi.π (fun _ : ULift.{u + 1} I ↦ piDiscreteInt.{u} J) ⟨p.down.1⟩ ≫
        Pi.π (fun _ : ULift.{u + 1} J ↦ discreteRingMod (ULift.{u + 1} ℤ)) ⟨p.down.2⟩ := by
  dsimp [piDiscreteIntProdIso]
  exact limit.lift_π _ (Discrete.mk p)

/-- **Condensed solid tensor distributivity on profinite spaces**: `ℤ[X × Y]■ ≅ ∏_{I_X × I_Y} ℤ`. -/
def profiniteSolidProdIsoPiDiscrete (X Y : Profinite.{u}) :
    (profiniteSolid (ULift.{u + 1} ℤ)).obj (Profinite.of (X × Y)) ≅
      piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ) ×
        Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ)) :=
  let XY : Profinite.{u} := Profinite.of (X × Y)
  let _ : Module.Free ℤ (LocallyConstant XY ℤ) := LocallyConstant.freeOfProfinite XY
  let e := (Module.Free.chooseBasis ℤ (LocallyConstant XY ℤ)).indexEquiv <|
    Module.Basis.ofRepr ((locallyConstantProdTensorEquiv X Y).symm.trans
      ((TensorProduct.congr (Module.Free.chooseBasis ℤ (LocallyConstant X ℤ)).repr
        (Module.Free.chooseBasis ℤ (LocallyConstant Y ℤ)).repr).trans
          (finsuppTensorFinsupp' ℤ _ _)))
  (profiniteSolidIsoPiDiscrete (ULift.{u + 1} ℤ) XY).trans
    (Pi.reindex (Equiv.ulift.{u + 1}.trans (e.trans Equiv.ulift.{u + 1}.symm))
      fun _ ↦ discreteRingMod (ULift.{u + 1} ℤ))

/-- **Universal solid tensor distributivity in `CondensedAb`**: for profinite `X, Y` and any solid
`A : CondensedAb.{u}`, morphisms out of `ℤ[X × Y]■`, `∏_{I_X × I_Y} ℤ`, and `∏_{I_X} (∏_{I_Y} ℤ)`
are canonically bijective with condensed morphisms `ℤ[X × Y] ⟶ A`. -/
theorem profiniteSolid_prod_distributive_universal (X Y : Profinite.{u}) (A : CondensedAb.{u})
    (hA : IsCondensedSolid A) :
    Function.Bijective (fun f : piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ
        (LocallyConstant X ℤ) × Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ)) ⟶ A ↦
      (profiniteSolidification (ULift.{u + 1} ℤ)).app (Profinite.of (X × Y)) ≫
        (profiniteSolidProdIsoPiDiscrete X Y).hom ≫ f) ∧
    Function.Bijective (fun f : (∏ᶜ fun _ : ULift.{u + 1}
        (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) ↦
          piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ))) ⟶ A ↦
      (profiniteSolidification (ULift.{u + 1} ℤ)).app (Profinite.of (X × Y)) ≫
        (profiniteSolidProdIsoPiDiscrete X Y).hom ≫ (piDiscreteIntProdIso _ _).hom ≫ f) := by
  have hbij := (isSolid_iff_bijective A).mp hA (Profinite.of (X × Y))
  have hb {P Q : CondensedAb.{u}} (e : P ≅ Q) :
      Function.Bijective (fun f : Q ⟶ A ↦ e.hom ≫ f) :=
    ⟨fun _ _ heq ↦ (cancel_epi e.hom).mp heq, fun g ↦ ⟨e.inv ≫ g, Iso.hom_inv_id_assoc _ _⟩⟩
  let iso1 := profiniteSolidProdIsoPiDiscrete X Y
  let iso2 := piDiscreteIntProdIso (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ))
    (Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ))
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def, Category.assoc] using hbij.comp (hb iso1)
  · simpa [Function.comp_def, Category.assoc] using (hbij.comp (hb iso1)).comp (hb iso2)

/-- Specialization of profinite solid product distributivity at `X = Y = ℕ ∪ {∞}`:
`ℤ[(ℕ ∪ {∞}) × (ℕ ∪ {∞})]■ ≅ ∏_{ℕ × ℕ} ℤ` in `CondensedAb.{0}`. -/
def natUnionInftyProdSolidIsoPiNatProd :
    (profiniteSolid (ULift.{1} ℤ)).obj
        (Profinite.of (natUnionInftyProfinite × natUnionInftyProfinite)) ≅
      piDiscreteInt.{0} (ℕ × ℕ) :=
  (profiniteSolidProdIsoPiDiscrete natUnionInftyProfinite natUnionInftyProfinite).trans
    (Pi.reindex (Equiv.ulift.{1}.trans
      ((Equiv.prodCongr natUnionInftyBasisIndexEquiv natUnionInftyBasisIndexEquiv).trans
        Equiv.ulift.{1}.symm))
      fun _ : ULift.{1} (ℕ × ℕ) ↦ discreteRingMod (ULift.{1} ℤ))

/-- Universal extension property across `ℤ[(ℕ ∪ {∞}) × (ℕ ∪ {∞})] ⟶ ∏_{ℕ × ℕ} ℤ` into every
condensed solid abelian group `A`. -/
theorem natUnionInftyProdSolid_universal (A : CondensedAb.{0}) (hA : IsCondensedSolid A) :
    Function.Bijective (fun f : piDiscreteInt.{0} (ℕ × ℕ) ⟶ A ↦
      (profiniteSolidification (ULift.{1} ℤ)).app
          (Profinite.of (natUnionInftyProfinite × natUnionInftyProfinite)) ≫
        natUnionInftyProdSolidIsoPiNatProd.hom ≫ f) := by
  have hbij := (isSolid_iff_bijective A).mp hA
    (Profinite.of (natUnionInftyProfinite × natUnionInftyProfinite))
  have hb : Function.Bijective (fun f : piDiscreteInt.{0} (ℕ × ℕ) ⟶ A ↦
      natUnionInftyProdSolidIsoPiNatProd.hom ≫ f) :=
    ⟨fun _ _ heq ↦ (cancel_epi natUnionInftyProdSolidIsoPiNatProd.hom).mp heq,
      fun g ↦ ⟨natUnionInftyProdSolidIsoPiNatProd.inv ≫ g, Iso.hom_inv_id_assoc _ _⟩⟩
  simpa [Function.comp_def, Category.assoc] using hbij.comp hb

/-- Canonical algebraic-dual product equivalence
`Hom_ℤ((I →₀ ℤ) ⊗_ℤ (J →₀ ℤ), ℤ) ≃+ (I × J → ℤ)` via `finsuppTensorFinsupp'`. -/
def finsuppTensorDualEquiv (I : Type u) (J : Type v) :
    (((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) ≃+ (I × J → ℤ) where
  toFun Φ p := Φ (Finsupp.single p.1 1 ⊗ₜ[ℤ] Finsupp.single p.2 1)
  invFun a := (Finsupp.lsum ℤ fun p : I × J ↦ LinearMap.toSpanSingleton ℤ ℤ (a p)).comp
    (finsuppTensorFinsupp' ℤ I J).toLinearMap
  map_add' _ _ := rfl
  left_inv Φ := TensorProduct.ext <| Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring <|
    Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring <| by
      change (Finsupp.lsum ℤ fun p : I × J ↦ LinearMap.toSpanSingleton ℤ ℤ
          (Φ (Finsupp.single p.1 1 ⊗ₜ[ℤ] Finsupp.single p.2 1)))
        ((finsuppTensorFinsupp' ℤ I J) (Finsupp.single i 1 ⊗ₜ[ℤ] Finsupp.single j 1)) = _
      rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.lsum_single]; simp; rfl
  right_inv a := by
    ext ⟨i, j⟩
    change (Finsupp.lsum ℤ fun p : I × J ↦ LinearMap.toSpanSingleton ℤ ℤ (a p))
      ((finsuppTensorFinsupp' ℤ I J) (Finsupp.single i 1 ⊗ₜ[ℤ] Finsupp.single j 1)) = a (i, j)
    rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.lsum_single]; simp

@[simp, grind =] lemma finsuppTensorDualEquiv_apply {I : Type u} {J : Type v}
    (Φ : ((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) (p : I × J) :
    finsuppTensorDualEquiv I J Φ p = Φ (Finsupp.single p.1 1 ⊗ₜ[ℤ] Finsupp.single p.2 1) := by rfl

/-- Discrete-dual product distributivity: `Hom_ℤ((I →₀ ℤ) ⊗_ℤ (J →₀ ℤ), ℤ) ≃+ (I × J → ℤ)`. -/
theorem finsuppTensorDual_prod_distributive (I : Type u) (J : Type v) :
    ∃ e : (((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) ≃+ (I × J → ℤ),
      ∀ (Φ : ((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) (p : I × J),
        e Φ p = Φ (Finsupp.single p.1 1 ⊗ₜ[ℤ] Finsupp.single p.2 1) :=
  ⟨finsuppTensorDualEquiv I J, finsuppTensorDualEquiv_apply⟩

/-- Naturality of `finsuppTensorDualEquiv` in both index types `I` and `J`. -/
theorem finsuppTensorDual_prod_distributive_natural
    {I₁ : Type u} {I₂ : Type v} {J₁ : Type w} {J₂ : Type*} (f : I₁ → I₂) (g : J₁ → J₂)
    (Φ : ((I₂ →₀ ℤ) ⊗[ℤ] (J₂ →₀ ℤ)) →ₗ[ℤ] ℤ) (p : I₁ × J₁) :
    finsuppTensorDualEquiv I₁ J₁
        (Φ.comp (TensorProduct.map (Finsupp.lmapDomain ℤ ℤ f) (Finsupp.lmapDomain ℤ ℤ g))) p =
      finsuppTensorDualEquiv I₂ J₂ Φ (f p.1, g p.2) := by
  change Φ (TensorProduct.map (Finsupp.lmapDomain ℤ ℤ f) (Finsupp.lmapDomain ℤ ℤ g)
    (Finsupp.single p.1 1 ⊗ₜ[ℤ] Finsupp.single p.2 1)) = _
  rw [TensorProduct.map_tmul, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]; rfl

/-- Symmetry of `finsuppTensorDualEquiv` under tensor-factor swap. -/
theorem finsuppTensorDual_prod_distributive_comm {I : Type u} {J : Type v}
    (Φ : ((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) (p : J × I) :
    finsuppTensorDualEquiv J I (Φ.comp (TensorProduct.comm ℤ (J →₀ ℤ) (I →₀ ℤ)).toLinearMap) p =
      finsuppTensorDualEquiv I J Φ p.swap := by rfl

/-! ### Section 3: Positive and Negative Solidity Witnesses -/

/-- **Positive witnesses** for solidity and nontriviality: discrete `ℤ`, `∏_ℕ ℤ`, `∏_{ℕ×ℕ} ℤ`,
`ℤ_p`, `ℤ[(ℕ ∪ {∞})²]■`, `SolidIntMeasureSpace (OnePoint ℕ)`, and duals of free tensors. -/
theorem solid_positive_witnesses : IsCondensedSolid discreteInt.{0} ∧ ¬ IsZero discreteInt.{0} ∧
    IsCondensedSolid prodNatDiscreteInt.{0} ∧ ¬ IsZero prodNatDiscreteInt.{0} ∧
    (∀ p : ℕ, 1 < p → IsCondensedSolid (pAdicCondensedInt.{0} p) ∧
      ¬ IsZero (pAdicCondensedInt.{0} p)) ∧ IsCondensedSolid (piDiscreteInt.{0} (ℕ × ℕ)) ∧
    IsCondensedSolid ((profiniteSolid (ULift.{1} ℤ)).obj (Profinite.of
      (natUnionInftyProfinite × natUnionInftyProfinite))) ∧
    Nontrivial (SolidIntMeasureSpace (OnePoint ℕ)) ∧
    Nontrivial (((ℕ →₀ ℤ) ⊗[ℤ] (ℕ →₀ ℤ)) →ₗ[ℤ] ℤ) :=
  ⟨isSolid_discreteInt.{0}, discreteInt_not_isZero.{0}, isSolid_prodNatDiscreteInt.{0},
    prodNatDiscreteInt_not_isZero.{0}, fun p hp ↦ ⟨isSolid_pAdicCondensedInt.{0} p,
      pAdicCondensedInt_not_isZero.{0} hp⟩, isCondensedSolid_piDiscreteInt (ℕ × ℕ),
    isSolid_profiniteSolid (ULift.{1} ℤ) (Profinite.of _),
    ⟨⟨SolidIntMeasureSpace.dirac ∞, 0, fun h ↦ by
      have h1 := congr_arg (fun μ ↦ solidIntMeasureSpeckerEquiv μ 0) h; simp at h1⟩⟩,
    ⟨⟨(finsuppTensorDualEquiv ℕ ℕ).symm (fun _ ↦ 1), 0, fun h ↦ by
      have h1 := congr_arg (fun Φ ↦ finsuppTensorDualEquiv ℕ ℕ Φ (0, 0)) h
      rw [AddEquiv.apply_symm_apply] at h1; simp at h1⟩⟩⟩

private lemma countable_finsupp_of_countable {α β : Type*} [Zero β]
    [Countable α] [Countable β] : Countable (α →₀ β) := by
  classical
  refine Function.Injective.countable
    (f := fun g : α →₀ β ↦ g.support.image fun a ↦ (a, g a)) fun g₁ g₂ h ↦ ?_
  dsimp only at h; ext a; by_cases h1 : a ∈ g₁.support
  · have hmem : (a, g₁ a) ∈ g₂.support.image fun x ↦ (x, g₂ x) :=
      h ▸ Finset.mem_image_of_mem (fun x ↦ (x, g₁ x)) h1
    obtain ⟨_, _, hpair⟩ := Finset.mem_image.mp hmem
    obtain ⟨rfl, hg⟩ := Prod.mk.inj hpair
    exact hg.symm
  · by_cases h2 : a ∈ g₂.support
    · have hmem : (a, g₂ a) ∈ g₁.support.image fun x ↦ (x, g₁ x) :=
        h.symm ▸ Finset.mem_image_of_mem (fun x ↦ (x, g₂ x)) h2
      obtain ⟨_, hb, hpair⟩ := Finset.mem_image.mp hmem
      exact absurd (Prod.mk.inj hpair).1 (fun h' ↦ h1 (h' ▸ hb))
    · rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

private lemma not_countable_nat_to_int : ¬ Countable (ℕ → ℤ) := fun _ ↦ by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ℤ); obtain ⟨n, hn⟩ := hg (fun k ↦ g k k + 1)
  have h := congr_fun hn n; omega

/-- **Negative witness (cardinality obstruction)**: `OnePoint ℕ →₀ ℤ` is not equivalent to
`ℕ → ℤ`. -/
theorem freeIntNatUnionInfty_not_equiv_prodInt : IsEmpty ((OnePoint ℕ →₀ ℤ) ≃ (ℕ → ℤ)) :=
  ⟨fun e ↦ not_countable_nat_to_int <|
    let _ : Countable (OnePoint ℕ →₀ ℤ) := countable_finsupp_of_countable
    e.symm.injective.countable⟩

/-- **Negative witness**: `OnePoint ℕ →₀ ℤ` is not additively isomorphic to
`SolidIntMeasureSpace (OnePoint ℕ)`. -/
theorem freeIntNatUnionInfty_not_addEquiv_solidIntMeasure :
    IsEmpty ((OnePoint ℕ →₀ ℤ) ≃+ SolidIntMeasureSpace (OnePoint ℕ)) :=
  ⟨fun e ↦ freeIntNatUnionInfty_not_equiv_prodInt.false
    (e.toEquiv.trans solidIntMeasureSpeckerEquiv.toEquiv)⟩

/-- **Negative witness (infinite formal sum obstruction)**: no `μ : OnePoint ℕ →₀ ℤ` has
`μ ↑n = 2^n`, whereas `SolidIntMeasureSpace (OnePoint ℕ)` realizes the Specker sequence `2^n`. -/
theorem not_exists_finsupp_pow_two_and_exists_solid :
    (¬ ∃ μ : OnePoint ℕ →₀ ℤ, ∀ n : ℕ, μ (↑n) = (2 : ℤ) ^ n) ∧
    (∃ μ : SolidIntMeasureSpace (OnePoint ℕ),
      ∀ n : ℕ, μ.integrate (speckerStepBasis (n + 1)) = (2 : ℤ) ^ n) :=
  ⟨fun ⟨μ, hμ⟩ ↦ Set.infinite_range_of_injective OnePoint.coe_injective <|
      μ.support.finite_toSet.subset fun _ ⟨n, hn⟩ ↦ by
        subst hn; rw [Finset.mem_coe, Finsupp.mem_support_iff, hμ n]; positivity,
   ⟨solidIntMeasureSpeckerEquiv.symm (fun k ↦ match k with | 0 => 0 | n + 1 => (2 : ℤ) ^ n),
     fun _ ↦ by simp⟩⟩

private lemma toPlus_punit_surjective (P : CompHaus.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ)) :
    Function.Surjective
      (((coherentTopology CompHaus.{0}).toPlus P).app ⟨CompHaus.of PUnit.{1}⟩) := by
  let pt : CompHaus.{0} := CompHaus.of PUnit.{1}; intro y
  obtain ⟨S, x, rfl⟩ := GrothendieckTopology.Plus.exists_rep y; obtain rfl : S = ⊤ := by
    ext T f; change S.1.arrows f ↔ True; simp only [iff_true]
    obtain ⟨_, _, Y, π, hepi, hπ⟩ :=
      (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily S.1).mp S.2
    have hsurj : ∀ b : pt, ∃ a x, π a x = b :=
      ((CompHaus.effectiveEpiFamily_tfae Y π).out 1 3).mp hepi
    obtain ⟨a, x₀, _⟩ := hsurj PUnit.unit
    let sec : T ⟶ Y a := ConcreteCategory.ofHom ⟨fun _ ↦ x₀, continuous_const⟩
    rw [show f = sec ≫ π a by ext _]; exact S.1.downward_closed (hπ a) sec
  let idArr : (⊤ : (coherentTopology CompHaus.{0}).Cover pt).Arrow := ⟨pt, 𝟙 pt, trivial⟩
  refine ⟨x.1 idArr, ?_⟩; rw [GrothendieckTopology.Plus.toPlus_eq_mk]; congr 1
  refine Meq.ext _ _ fun I ↦ ?_; rw [Meq.mk_apply]
  simpa [idArr] using x.2 { fst := idArr, snd := I, r := ⟨I.Y, I.f, 𝟙 I.Y, by simp [idArr]⟩ }

/-- **Negative witness in `CondensedAb`**: free `ℤ[ℕ ∪ {∞}]` is NOT isomorphic to `∏_ℕ ℤ`. -/
theorem profiniteFree_natUnionInfty_not_iso_piNat :
    IsEmpty ((profiniteFree (ULift.{1} ℤ)).obj natUnionInftyProfinite ≅ piDiscreteInt.{0} ℕ) := by
  let pt : CompHaus.{0} := CompHaus.of PUnit.{1}; let J := coherentTopology CompHaus.{0}
  let R := ULift.{1} ℤ; let X : CompHaus.{0} := profiniteToCompHaus.obj natUnionInftyProfinite
  let P : CompHaus.{0}ᵒᵖ ⥤ ModuleCat.{1} R := X.toCondensed.obj ⋙ ModuleCat.free R
  have _ : Countable (P.obj ⟨pt⟩) :=
    have hC : Countable (pt ⟶ X) := @Function.Injective.countable _ (OnePoint ℕ) inferInstance
      (fun f : pt ⟶ X ↦ (f PUnit.unit : OnePoint ℕ)) fun _ _ h ↦ by ext ⟨⟩; exact h
    have _ : Countable (X.toCondensed.obj.obj ⟨pt⟩) :=
      @Function.Injective.countable _ (pt ⟶ X) hC ULift.down ULift.down_injective
    have _ : Countable R := Equiv.ulift.injective.countable; countable_finsupp_of_countable
  have _ : Countable (((profiniteFree R).obj natUnionInftyProfinite).obj.obj ⟨pt⟩) :=
    ((((ConcreteCategory.isIso_iff_bijective
      (((plusPlusIsoSheafify J (ModuleCat.{1} R) P).hom).app ⟨pt⟩)).mp inferInstance).2).comp
        ((toPlus_punit_surjective (J.plusObj P)).comp (toPlus_punit_surjective P))).countable
  refine ⟨fun e ↦ not_countable_nat_to_int ?_⟩
  have _ : Countable ((piDiscreteInt.{0} ℕ).obj.obj ⟨pt⟩) :=
    ((ConcreteCategory.isIso_iff_bijective (e.inv.hom.app ⟨pt⟩)).mp inferInstance).1.countable
  have _ : Countable ((Condensed.free R).obj pt.toCondensed ⟶ piDiscreteInt.{0} ℕ) :=
    (freeCondensedModAdjunctionHomEquiv R pt (piDiscreteInt.{0} ℕ)).injective.countable
  let sec (z : ℤ) : (discreteRingMod R).obj.obj ⟨pt⟩ := LocallyConstant.const pt (ULift.up z)
  let adj := freeCondensedModAdjunctionHomEquiv R pt (discreteRingMod R)
  refine Function.Injective.countable (f := fun a : ℕ → ℤ ↦ (Pi.lift fun n : ULift.{1} ℕ ↦
      adj.symm (sec (a n.down)) :
      (Condensed.free R).obj pt.toCondensed ⟶ piDiscreteInt.{0} ℕ)) fun a b hab ↦ ?_
  ext n; have hπ := congr_arg
    (fun φ ↦ adj (φ ≫ Pi.π (fun _ : ULift.{1} ℕ ↦ discreteRingMod R) ⟨n⟩)) hab
  have hfac (c : ℕ → ℤ) : (Pi.lift fun m : ULift.{1} ℕ ↦ adj.symm (sec (c m.down))) ≫
      Pi.π (fun _ : ULift.{1} ℕ ↦ discreteRingMod R) ⟨n⟩ = adj.symm (sec (c n)) :=
    limit.lift_π _ (Discrete.mk (ULift.up n))
  rw [hfac a, hfac b, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hπ
  exact congr_arg (fun g : LocallyConstant pt R ↦ (g PUnit.unit).down) hπ

/-- **Negative witness (non-solidity)**: free `ℤ[ℕ ∪ {∞}]` is NOT condensed solid. -/
theorem not_isCondensedSolid_profiniteFree_natUnionInfty :
    ¬ IsCondensedSolid ((profiniteFree (ULift.{1} ℤ)).obj natUnionInftyProfinite) := fun hsolid ↦ by
  have : CondensedMod.IsSolid (ULift.{1} ℤ)
      ((profiniteFree (ULift.{1} ℤ)).obj natUnionInftyProfinite) := hsolid
  have : CondensedMod.IsSolid (ULift.{1} ℤ)
      ((profiniteSolid (ULift.{1} ℤ)).obj natUnionInftyProfinite) := isSolid_nullSeqSolid _
  obtain ⟨r, hr, _⟩ := (isCondensedSolid_iff_existsUnique _).mp hsolid natUnionInftyProfinite (𝟙 _)
  exact profiniteFree_natUnionInfty_not_iso_piNat.false (Iso.trans
    ⟨(profiniteSolidification (ULift.{1} ℤ)).app natUnionInftyProfinite, r, hr,
      solidExt_of_solidification_eq (by rw [← Category.assoc, hr, Category.id_comp,
        Category.comp_id])⟩ natUnionInftySolidIsoPiNat)

section LightSolidWitnesses

open LightProfinite

/-- The discrete light condensed abelian group `ℤ` realized via locally constant functions. -/
def lightDiscreteInt : LightCondAb :=
  (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ)

lemma lightDiscreteInt_def :
    lightDiscreteInt = (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ) := by rfl

/-- `lightDiscreteInt` is not a zero object in `LightCondAb`. -/
theorem lightDiscreteInt_not_isZero : ¬ IsZero lightDiscreteInt := fun hZ ↦ by
  let pt := LightProfinite.of PUnit
  have h0 := congr_arg (fun φ : lightDiscreteInt ⟶ lightDiscreteInt ↦ φ.hom.app ⟨pt⟩
    (LocallyConstant.const pt (1 : ℤ))) (hZ.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (congr_arg (fun g : LocallyConstant pt ℤ ↦ g PUnit.unit) h0)

private lemma whiskerLeft_sub_light (Z : LightCondAb) {A B : LightCondAb} (f g : A ⟶ B) :
    Z ◁ (f - g) = Z ◁ f - Z ◁ g := by
  have : (ihom Z).Additive := Functor.additive_of_preserves_binary_products (ihom Z)
  have he (h : Z ⊗ A ⟶ Z ⊗ B) := (ihom.adjunction Z).homEquiv_unit A (Z ⊗ B) h
  have hn (k : A ⟶ B) : (ihom.adjunction Z).homEquiv A (Z ⊗ B) (Z ◁ k) =
      k ≫ (ihom.adjunction Z).homEquiv B (Z ⊗ B) (𝟙 _) := by
    simpa [Category.comp_id] using (ihom.adjunction Z).homEquiv_naturality_left k (𝟙 (Z ⊗ B))
  exact ((ihom.adjunction Z).homEquiv A (Z ⊗ B)).injective <| by
    rw [he (Z ◁ f - Z ◁ g), (ihom Z).map_sub, Preadditive.comp_sub, ← he, ← he, hn, hn, hn,
      Preadditive.sub_comp]

private lemma whiskerRight_sub_light {A B : LightCondAb} (f g : A ⟶ B) (Z : LightCondAb) :
    (f - g) ▷ Z = f ▷ Z - g ▷ Z := by
  have hl := whiskerLeft_sub_light Z f g
  have hbr (k : A ⟶ B) : k ▷ Z = (β_ A Z).hom ≫ Z ◁ k ≫ (β_ B Z).inv := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hbr, hbr, hbr, hl, Preadditive.sub_comp, Preadditive.comp_sub]

private lemma whiskerLeft_zero_light (Z A B : LightCondAb) : Z ◁ (0 : A ⟶ B) = 0 := by
  simpa using whiskerLeft_sub_light Z (0 : A ⟶ B) 0

private lemma whiskerRight_zero_light (A B Z : LightCondAb) : (0 : A ⟶ B) ▷ Z = 0 := by
  simpa using whiskerRight_sub_light (0 : A ⟶ B) 0 Z

private lemma whiskerLeft_add_light (Z : LightCondAb) {A B : LightCondAb} (f g : A ⟶ B) :
    Z ◁ (f + g) = Z ◁ f + Z ◁ g := by
  have hneg : Z ◁ (-g) = -(Z ◁ g) := by
    simpa [whiskerLeft_zero_light] using whiskerLeft_sub_light Z 0 g
  rw [← sub_neg_eq_add, whiskerLeft_sub_light, hneg, sub_neg_eq_add]

private lemma whiskerRight_add_light {A B : LightCondAb} (f g : A ⟶ B) (Z : LightCondAb) :
    (f + g) ▷ Z = f ▷ Z + g ▷ Z := by
  have hneg : (-g) ▷ Z = -(g ▷ Z) := by
    simpa [whiskerRight_zero_light] using whiskerRight_sub_light 0 g Z
  rw [← sub_neg_eq_add, whiskerRight_sub_light, hneg, sub_neg_eq_add]

private lemma whiskerLeft_sum_light {ι : Type*} (s : Finset ι) (Z : LightCondAb)
    {A B : LightCondAb} (f : ι → (A ⟶ B)) : Z ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, Z ◁ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [whiskerLeft_zero_light]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, whiskerLeft_add_light, ih]

private lemma whiskerRight_sum_light {ι : Type*} (s : Finset ι) {A B : LightCondAb}
    (f : ι → (A ⟶ B)) (Z : LightCondAb) : (∑ i ∈ s, f i) ▷ Z = ∑ i ∈ s, f i ▷ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [whiskerRight_zero_light]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, whiskerRight_add_light, ih]

private lemma tensorHom_zero_left_light {A B C D : LightCondAb} (g : C ⟶ D) :
    (0 : A ⟶ B) ⊗ₘ g = 0 := by
  rw [MonoidalCategory.tensorHom_def, whiskerRight_zero_light, zero_comp]

private lemma tensorHom_zero_right_light {A B C D : LightCondAb} (f : A ⟶ B) :
    f ⊗ₘ (0 : C ⟶ D) = 0 := by
  rw [MonoidalCategory.tensorHom_def', whiskerLeft_zero_light, zero_comp]

private lemma tensorHom_sum_left_light {ι : Type*} (s : Finset ι) {A B C D : LightCondAb}
    (f : ι → (A ⟶ B)) (g : C ⟶ D) : (∑ i ∈ s, f i) ⊗ₘ g = ∑ i ∈ s, (f i ⊗ₘ g) := by
  simp only [MonoidalCategory.tensorHom_def, whiskerRight_sum_light, Preadditive.sum_comp]

private lemma tensorHom_sum_right_light {ι : Type*} (s : Finset ι) {A B C D : LightCondAb}
    (f : A ⟶ B) (g : ι → (C ⟶ D)) : f ⊗ₘ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ⊗ₘ g i) := by
  simp only [MonoidalCategory.tensorHom_def', whiskerLeft_sum_light, Preadditive.sum_comp]

private lemma lc_vanish_tail (S : LightProfinite.{0}) (g : LocallyConstant (OnePoint ℕ × S) ℤ)
    (hg : ∀ s : S, g (∞, s) = 0) : ∃ N : ℕ, ∀ n ≥ N, ∀ s : S, g (↑n, s) = 0 := by
  classical
  have hfin : ((↑) ⁻¹' (lcCurry g ⁻¹' {0}) : Set ℕ)ᶜ.Finite :=
    ((OnePoint.isOpen_iff_of_mem (show (∞ : OnePoint ℕ) ∈ lcCurry g ⁻¹' {0} by
      ext s; exact hg s)).mp ((lcCurry g).isLocallyConstant.isOpen_fiber 0)).2.finite_of_discrete
  refine ⟨hfin.toFinset.sup id + 1, fun n hn s ↦ ?_⟩; by_contra hne
  have : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) <| hfin.mem_toFinset.mpr fun h0 ↦
    hne (congr_arg (fun k : LocallyConstant S ℤ ↦ k s) h0); omega

private lemma existsUnique_lc_sub_shift (S : LightProfinite.{0})
    (φ : LocallyConstant (OnePoint ℕ × S) ℤ) (hφ : ∀ s : S, φ (∞, s) = 0) :
    ∃! ψ : LocallyConstant (OnePoint ℕ × S) ℤ, (∀ s : S, ψ (∞, s) = 0) ∧
      ∀ p : OnePoint ℕ × S, ψ p - ψ (OnePoint.map Nat.succ p.1, p.2) = φ p := by
  classical
  obtain ⟨N, hN⟩ := lc_vanish_tail S φ hφ
  let G : OnePoint ℕ → LocallyConstant S ℤ :=
    fun x ↦ match x with | ∞ => 0 | (n : ℕ) => ∑ k ∈ Finset.Ico n N, lcCurry φ ↑k
  have hG : IsLocallyConstant G := IsLocallyConstant.iff_isOpen_fiber.mpr fun g ↦ by
    by_cases hg : g = 0
    · rw [OnePoint.isOpen_iff_of_mem (by simp [G, hg])]
      refine ⟨isClosed_discrete _, ((Finset.range N).finite_toSet.subset fun n hn ↦ ?_).isCompact⟩
      by_contra hnot; exact hn (by
        simp [G, hg, Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt (by simpa using hnot))])
    · rw [OnePoint.isOpen_iff_of_notMem (by simp [G, Ne.symm hg])]; exact isOpen_discrete _
  let ψ : LocallyConstant (OnePoint ℕ × S) ℤ := ⟨fun p ↦ G p.1 p.2,
    (IsLocallyConstant.iff_eventually_eq _).mpr fun ⟨x, s⟩ ↦ Filter.mem_of_superset
      (((hG.isOpen_fiber (G x)).prod ((G x).isLocallyConstant.isOpen_fiber (G x s))).mem_nhds
        ⟨rfl, rfl⟩) fun ⟨y, t⟩ ⟨hy, ht⟩ ↦ by change G y t = G x s; rw [hy]; exact ht⟩
  have hψeq : ∀ p : OnePoint ℕ × S, ψ p - ψ (OnePoint.map Nat.succ p.1, p.2) = φ p :=
    fun ⟨x, s⟩ ↦ by cases x with | infty => simp [ψ, G, OnePoint.map_infty, hφ s] | coe n =>
      change (∑ k ∈ Finset.Ico n N, lcCurry φ ↑k) s -
        (∑ k ∈ Finset.Ico (n + 1) N, lcCurry φ ↑k) s = φ (↑n, s); rw [lc_sum_apply', lc_sum_apply']
      by_cases hn : n < N
      · rw [Finset.sum_eq_sum_Ico_succ_bot hn, add_sub_cancel_right]; rfl
      · rw [Finset.Ico_eq_empty_of_le (Nat.le_of_not_lt hn), Finset.Ico_eq_empty_of_le (by omega),
          Finset.sum_empty, sub_self, hN n (Nat.le_of_not_lt hn) s]
  refine ⟨ψ, ⟨fun _ ↦ rfl, hψeq⟩, fun ψ' ⟨hψ'0, hψ'eq⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := lc_vanish_tail S (ψ' - ψ) fun s ↦ by
    change ψ' (∞, s) - ψ (∞, s) = 0; rw [hψ'0 s]; rfl
  have hconst (n : ℕ) (s : S) : (ψ' - ψ) (↑n, s) = (ψ' - ψ) (↑(0 : ℕ), s) := by
    induction n with | zero => rfl | succ k ih =>
      have h1 := hψ'eq (↑k, s); have h2 := hψeq (↑k, s)
      simp only [LocallyConstant.sub_apply, OnePoint.map_some] at h1 h2 ih ⊢; linarith
  ext ⟨x, s⟩
  cases x with
  | infty => exact hψ'0 s
  | coe n =>
    exact sub_eq_zero.mp <| by
      change (ψ' - ψ) (↑n, s) = 0
      rw [hconst n s, ← hconst M s, hM M le_rfl s]

private lemma freeLight_sub (T : LightProfinite.{0}) (M : LightCondAb)
    (u v : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
    freeLightCondModAdjunctionHomEquiv T M (u - v) =
      freeLightCondModAdjunctionHomEquiv T M u - freeLightCondModAdjunctionHomEquiv T M v := by
  have heq (w : (LightCondensed.free ℤ).obj T.toCondensed ⟶ M) :
      freeLightCondModAdjunctionHomEquiv T M w =
        w.hom.app ⟨T⟩ (freeLightCondModAdjunctionHomEquiv T _ (𝟙 _)) := by
    simpa using freeLightCondModAdjunctionHomEquiv_comp_right T (𝟙 _) w
  rw [heq (u - v), heq u, heq v]; rfl

private lemma freeLight_zero (T : LightProfinite.{0}) (M : LightCondAb) :
    freeLightCondModAdjunctionHomEquiv T M 0 = 0 := by simpa using freeLight_sub T M 0 0

private def lightInftyPt : LightProfinite.of PUnit ⟶ (ℕ∪{∞}) :=
  ConcreteCategory.ofHom ⟨fun _ ↦ ∞, continuous_const⟩

private lemma retract_comp_ι_eq :
    lightNullSeqGeneratorRetract.r ≫ lightNullSeqGeneratorRetract.i =
      𝟙 _ - lightNullSeqAugmentation ≫ lightNullSeqInftySection := by
  rw [lightNullSeqGeneratorRetract_r, lightNullSeqGeneratorRetract_i, kernel.lift_ι]

private lemma retract_comp_oneSubNullSeqShift :
    lightNullSeqGeneratorRetract.r ≫ oneSubNullSeqShift =
      (𝟙 ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) -
        (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift)) ≫
        lightNullSeqGeneratorRetract.r :=
  (cancel_mono lightNullSeqGeneratorRetract.i).mp <| by
    let shiftZ := (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map natUnionInftyShift)
    have hss : lightNullSeqInftySection ≫ shiftZ = lightNullSeqInftySection :=
      lightNullSeqInftySection_comp_shift
    have hsa : shiftZ ≫ lightNullSeqAugmentation = lightNullSeqAugmentation :=
      shift_comp_lightNullSeqAugmentation
    rw [Category.assoc, oneSubNullSeqShift_def, Preadditive.sub_comp, Category.id_comp,
      lightNullSeqGeneratorRetract_i, nullSeqShift_comp_ι, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.id_comp, Preadditive.sub_comp, Category.assoc,
      ← Category.assoc lightNullSeqGeneratorRetract.r, ← lightNullSeqGeneratorRetract_i,
      retract_comp_ι_eq, Preadditive.sub_comp, Category.id_comp, Category.assoc, hss,
      Preadditive.comp_sub, Category.comp_id, ← Category.assoc shiftZ, hsa]

private lemma lightNullSeqInftySection_comp_retract :
    lightNullSeqInftySection ≫ lightNullSeqGeneratorRetract.r = 0 :=
  (cancel_mono lightNullSeqGeneratorRetract.i).mp <| by
    rw [Category.assoc, retract_comp_ι_eq, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, lightNullSeqInftySection_comp_augmentation, Category.id_comp, sub_self,
      zero_comp]

/-- **Nonzero positive witness for light solidity**: discrete `ℤ` is light solid. -/
theorem isSolid_lightDiscreteInt : IsSolid lightDiscreteInt := by
  rw [isSolid_iff_existsUnique_shiftLift]; intro S g
  let F := lightProfiniteToLightCondSet.{0} ⋙ LightCondensed.free ℤ
  let μ (X : LightProfinite.{0}) := Functor.Monoidal.μIso F X S
  let ZS := (LightCondensed.free ℤ).obj S.toCondensed
  let Z := (LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed
  let r := lightNullSeqGeneratorRetract.r; let i := lightNullSeqGeneratorRetract.i
  let e0 := freeLightCondModAdjunctionHomEquiv ((ℕ∪{∞}) ⊗ S) lightDiscreteInt
  let eFree (h : Z ⊗ ZS ⟶ lightDiscreteInt) : LocallyConstant (OnePoint ℕ × S) ℤ :=
    (e0 ((μ (ℕ∪{∞})).inv ≫ h) : LocallyConstant (((ℕ∪{∞}) ⊗ S : LightProfinite) : Type) ℤ)
  let eFreeInv (φ : LocallyConstant (OnePoint ℕ × S) ℤ) : Z ⊗ ZS ⟶ lightDiscreteInt :=
    (μ (ℕ∪{∞})).hom ≫ e0.symm (φ : lightDiscreteInt.obj.obj ⟨(ℕ∪{∞}) ⊗ S⟩)
  have heFree_inv (φ : LocallyConstant (OnePoint ℕ × S) ℤ) : eFree (eFreeInv φ) = φ := by
    let φ' : lightDiscreteInt.obj.obj ⟨(ℕ∪{∞}) ⊗ S⟩ := φ
    change e0 ((μ _).inv ≫ (μ _).hom ≫ e0.symm φ') = φ'
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have heFree_sub (h₁ h₂ : Z ⊗ ZS ⟶ lightDiscreteInt) : eFree (h₁ - h₂) = eFree h₁ - eFree h₂ := by
    change e0 ((μ _).inv ≫ (h₁ - h₂)) = _
    rw [Preadditive.comp_sub]; exact freeLight_sub ((ℕ∪{∞}) ⊗ S) lightDiscreteInt _ _
  have heFree_inj : Function.Injective eFree := fun _ _ hh ↦
    (cancel_epi (μ (ℕ∪{∞})).inv).mp (e0.injective hh)
  have heFree_whisker {X₁ : LightProfinite.{0}} (α : X₁ ⟶ (ℕ∪{∞}))
      (h : Z ⊗ ZS ⟶ lightDiscreteInt) (p : X₁ × S) :
      (show LocallyConstant (((X₁ ⊗ S : LightProfinite) : Type)) ℤ from
        freeLightCondModAdjunctionHomEquiv (X₁ ⊗ S) lightDiscreteInt
          ((μ X₁).inv ≫ (F.map α ▷ ZS ≫ h))) p = eFree h (α p.1, p.2) := by
    have hcomp : (μ X₁).inv ≫ (F.map α ▷ ZS ≫ h) = F.map (α ▷ S) ≫ ((μ (ℕ∪{∞})).inv ≫ h) := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc]; congr 1
      rw [Iso.eq_comp_inv]; exact Functor.LaxMonoidal.μ_natural_left F α S
    have heq := congrArg (freeLightCondModAdjunctionHomEquiv (X₁ ⊗ S) lightDiscreteInt) hcomp
    dsimp only [F, Functor.comp_map] at heq
    rw [freeLightCondModAdjunctionHomEquiv_comp_left (α ▷ S) lightDiscreteInt] at heq
    exact congrArg (fun k : LocallyConstant (((X₁ ⊗ S : LightProfinite) : Type)) ℤ ↦ k p) heq
  have hFpt : F.map lightInftyPt = lightNullSeqInftySection := lightNullSeqInftySection_def.symm
  have hsec_iff (h : Z ⊗ ZS ⟶ lightDiscreteInt) :
      lightNullSeqInftySection ▷ ZS ≫ h = 0 ↔ ∀ s : S, eFree h (∞, s) = 0 := by
    refine ⟨fun hz s ↦ ?_, fun hval ↦ (cancel_epi (μ _).inv).mp <|
      (freeLightCondModAdjunctionHomEquiv (LightProfinite.of PUnit ⊗ S)
        lightDiscreteInt).injective <| by
          rw [comp_zero, freeLight_zero, ← hFpt]
          exact LocallyConstant.ext fun ⟨⟨⟩, s⟩ ↦
            (heFree_whisker lightInftyPt h (PUnit.unit, s)).trans (hval s)⟩
    have h' := heFree_whisker lightInftyPt h (PUnit.unit, s)
    rw [hFpt, hz, comp_zero, freeLight_zero] at h'; exact h'.symm
  have hsec_r_zero (f : lightNullSeqGenerator ⊗ ZS ⟶ lightDiscreteInt) (s : S) :
      eFree (r ▷ ZS ≫ f) (∞, s) = 0 := ((hsec_iff _).mp <| by
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      lightNullSeqInftySection_comp_retract,
      show (0 : _ ⟶ lightNullSeqGenerator) ▷ ZS = 0 by simpa using whiskerRight_sub_light 0 0 ZS,
      zero_comp]) s
  obtain ⟨ψ, ⟨hψ0, hψeq⟩, hψuniq⟩ :=
    existsUnique_lc_sub_shift S (eFree (r ▷ ZS ≫ g)) (hsec_r_zero g)
  have hir (f : lightNullSeqGenerator ⊗ ZS ⟶ lightDiscreteInt) : i ▷ ZS ≫ r ▷ ZS ≫ f = f := by
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      lightNullSeqGeneratorRetract.retract, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hr_oneSub (f : lightNullSeqGenerator ⊗ ZS ⟶ lightDiscreteInt) (p : OnePoint ℕ × S) :
      eFree (r ▷ ZS ≫ oneSubNullSeqShift ▷ ZS ≫ f) p =
        eFree (r ▷ ZS ≫ f) p - eFree (r ▷ ZS ≫ f) (OnePoint.map Nat.succ p.1, p.2) := by
    let shiftZ := (LightCondensed.free ℤ).map
      (lightProfiniteToLightCondSet.map natUnionInftyShift)
    rw [show r ▷ ZS ≫ oneSubNullSeqShift ▷ ZS ≫ f = r ▷ ZS ≫ f - shiftZ ▷ ZS ≫ r ▷ ZS ≫ f by
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, retract_comp_oneSubNullSeqShift,
        MonoidalCategory.comp_whiskerRight, whiskerRight_sub_light,
        MonoidalCategory.id_whiskerRight, Preadditive.sub_comp, Category.id_comp,
        Preadditive.sub_comp, Category.assoc], heFree_sub, LocallyConstant.sub_apply]
    have hwh := heFree_whisker natUnionInftyShift (r ▷ ZS ≫ f) p
    rw [natUnionInftyShift_apply] at hwh
    exact congrArg (eFree (r ▷ ZS ≫ f) p - ·) hwh
  have hrel (f : lightNullSeqGenerator ⊗ ZS ⟶ lightDiscreteInt) :
      oneSubNullSeqShift ▷ ZS ≫ f = g ↔ ∀ p : OnePoint ℕ × S, eFree (r ▷ ZS ≫ f) p -
        eFree (r ▷ ZS ≫ f) (OnePoint.map Nat.succ p.1, p.2) = eFree (r ▷ ZS ≫ g) p :=
    ⟨fun hf p ↦ by rw [← hr_oneSub f p, hf], fun hpeq ↦ by
      have h2 := congr_arg (i ▷ ZS ≫ ·) (heFree_inj <|
        show eFree (r ▷ ZS ≫ oneSubNullSeqShift ▷ ZS ≫ f) = eFree (r ▷ ZS ≫ g) by
          ext p; rw [hr_oneSub f p, hpeq p]); rwa [hir, hir] at h2⟩
  refine ⟨i ▷ ZS ≫ eFreeInv ψ, (hrel _).mpr fun p ↦ ?_, fun f hf ↦ ?_⟩
  · rw [show r ▷ ZS ≫ i ▷ ZS ≫ eFreeInv ψ = eFreeInv ψ by dsimp only [r, i]; rw [← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, retract_comp_ι_eq, whiskerRight_sub_light,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.comp_whiskerRight, Preadditive.sub_comp,
      Category.id_comp, Category.assoc,
      (hsec_iff (eFreeInv ψ)).mpr (by simpa [heFree_inv] using hψ0), comp_zero, sub_zero],
      heFree_inv]; exact hψeq p
  · rw [← hir f, heFree_inj ((hψuniq _ ⟨hsec_r_zero f, (hrel f).mp hf⟩).trans (heFree_inv ψ).symm)]

/-- Canonical isomorphism `lightDiscreteInt ≅ 𝟙_ LightCondAb` identifying discrete `ℤ` with
the monoidal unit of `LightCondAb`. -/
def lightDiscreteIntIsoUnit : lightDiscreteInt ≅ 𝟙_ LightCondAb := by
  let pt := LightProfinite.of PUnit; let F := (LightCondensed.free ℤ).obj pt.toCondensed
  let eMod (M : LightCondAb) : (ModuleCat.of ℤ ℤ ⟶ M.obj.obj ⟨pt⟩) ≃ M.obj.obj ⟨pt⟩ :=
    ⟨fun φ ↦ φ (1 : ℤ), fun m ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (M.obj.obj ⟨pt⟩) m),
      fun _ ↦ ModuleCat.hom_ext (LinearMap.ext_ring <| by
        change (LinearMap.toSpanSingleton ℤ _ _) 1 = _
        rw [LinearMap.toSpanSingleton_apply]; exact (M.obj.obj ⟨pt⟩).isModule.one_smul _),
      fun _ ↦ by
        change (LinearMap.toSpanSingleton ℤ _ _) 1 = _
        rw [LinearMap.toSpanSingleton_apply]; exact (M.obj.obj ⟨pt⟩).isModule.one_smul _⟩
  let eHom (M : LightCondAb) : (lightDiscreteInt ⟶ M) ≃ (F ⟶ M) :=
    ((LightCondMod.LocallyConstant.adjunction ℤ).homEquiv (ModuleCat.of ℤ ℤ) M).trans
      ((eMod M).trans (freeLightCondModAdjunctionHomEquiv pt M).symm)
  have hnat {M N : LightCondAb} (φ : M ⟶ N) (g : lightDiscreteInt ⟶ M) :
      eHom N (g ≫ φ) = eHom M g ≫ φ := by
    apply (freeLightCondModAdjunctionHomEquiv pt N).injective
    rw [freeLightCondModAdjunctionHomEquiv_comp_right]
    refine (Equiv.apply_symm_apply (freeLightCondModAdjunctionHomEquiv pt N) _).trans ?_
    refine Eq.trans ?_ (congrArg (φ.hom.app ⟨pt⟩)
      (Equiv.apply_symm_apply (freeLightCondModAdjunctionHomEquiv pt M) _)).symm
    let g' : (LightCondMod.LocallyConstant.functor ℤ).obj (ModuleCat.of ℤ ℤ) ⟶ M := g
    have h := (LightCondMod.LocallyConstant.adjunction ℤ).homEquiv_naturality_right g' φ
    exact congrArg (fun k : ModuleCat.of ℤ ℤ ⟶ N.obj.obj ⟨pt⟩ ↦ k (1 : ℤ)) h
  let eFree : lightDiscreteInt ≅ F :=
    ⟨(eHom F).symm (𝟙 F), eHom lightDiscreteInt (𝟙 lightDiscreteInt),
      (eHom lightDiscreteInt).injective <| by rw [hnat, Equiv.apply_symm_apply, Category.id_comp],
      (hnat ((eHom F).symm (𝟙 F)) (𝟙 lightDiscreteInt)).symm.trans <| by
        rw [Category.id_comp, Equiv.apply_symm_apply]⟩
  let eTerm : LightProfinite.of PUnit ≅ 𝟙_ LightProfinite :=
    CompHausLike.isTerminalPUnit.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  exact eFree ≪≫ (LightCondensed.free ℤ).mapIso (lightProfiniteToLightCondSet.mapIso eTerm) ≪≫
    (LightCondensed.free ℤ).mapIso (Functor.Monoidal.εIso lightProfiniteToLightCondSet).symm ≪≫
    (Functor.Monoidal.εIso (LightCondensed.free ℤ)).symm

/-- The monoidal unit `𝟙_ LightCondAb` is light solid. -/
theorem isSolid_unit : IsSolid (𝟙_ LightCondAb) :=
  isSolid_of_iso lightDiscreteIntIsoUnit isSolid_lightDiscreteInt

/-- Self-tensor solidity of `lightDiscreteInt`: `ℤ_disc ⊗^■ ℤ_disc ≅ ℤ_disc` in `LightCondAb`. -/
theorem lightDiscreteInt_solidTensorProduct_self :
    ∃ ι : lightDiscreteInt ⊗ lightDiscreteInt ⟶ lightDiscreteInt,
      IsLightSolidTensorProduct lightDiscreteInt lightDiscreteInt lightDiscreteInt ι := by
  let ι := (lightDiscreteIntIsoUnit.hom ▷ lightDiscreteInt) ≫ (λ_ lightDiscreteInt).hom
  let invIso := (λ_ lightDiscreteInt).inv ≫ (lightDiscreteIntIsoUnit.inv ▷ lightDiscreteInt)
  have h1 : ι ≫ invIso = 𝟙 _ := by dsimp [ι, invIso]; rw [Category.assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight]
  have h2 : invIso ≫ ι = 𝟙 _ := by dsimp [ι, invIso]; rw [Category.assoc,
    ← Category.assoc (lightDiscreteIntIsoUnit.inv ▷ _), ← MonoidalCategory.comp_whiskerRight,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  exact ⟨ι, isSolid_lightDiscreteInt, fun A _ ↦
    ⟨fun _ _ h ↦ (cancel_epi (⟨ι, invIso, h1, h2⟩ : _ ≅ _).hom).mp h,
      fun g ↦ ⟨invIso ≫ g, by dsimp only; rw [← Category.assoc, h1, Category.id_comp]⟩⟩⟩

/-- The product `∏_I ℤ` of copies of discrete `ℤ` in `LightCondAb`. -/
@[expose] def lightPiDiscreteInt (I : Type) : LightCondAb := ∏ᶜ fun _ : I ↦ lightDiscreteInt

lemma lightPiDiscreteInt_def (I : Type) :
    lightPiDiscreteInt I = ∏ᶜ fun _ : I ↦ lightDiscreteInt := by rfl

/-- Every product `∏_I ℤ` in `LightCondAb` is light solid. -/
theorem isSolid_lightPiDiscreteInt (I : Type) : IsSolid (lightPiDiscreteInt I) :=
  isSolid_prod _ fun _ ↦ isSolid_lightDiscreteInt

/-- For any nonempty index type `I`, `∏_I ℤ` is not a zero object in `LightCondAb`. -/
theorem lightPiDiscreteInt_not_isZero {I : Type} [Nonempty I] :
    ¬ IsZero (lightPiDiscreteInt I) := fun hZ ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hret : Retract lightDiscreteInt (lightPiDiscreteInt I) :=
    { i := Pi.lift fun _ ↦ 𝟙 lightDiscreteInt
      r := Pi.π (fun _ : I ↦ lightDiscreteInt) i₀
      retract := limit.lift_π _ (Discrete.mk i₀) }
  have h10 : (𝟙 lightDiscreteInt : lightDiscreteInt ⟶ lightDiscreteInt) = 0 := by
    rw [← hret.retract, hZ.eq_of_tgt hret.i 0, zero_comp]
  exact lightDiscreteInt_not_isZero ((IsZero.iff_id_eq_zero lightDiscreteInt).mpr h10)

private lemma hom_cokernel_oneSubNullSeqShift_eq_zero {A : LightCondAb} (hA : IsSolid A)
    (g : cokernel oneSubNullSeqShift ⟶ A) : g = 0 := by
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app A) := (isSolid_def A).mp hA
  let φ : lightNullSeqGenerator ⟶ A := cokernel.π oneSubNullSeqShift ≫ g
  have h1T : oneSubNullSeqShift ≫ φ = 0 := by
    dsimp only [φ]
    rw [← Category.assoc, cokernel.condition, zero_comp]
  have hcurry_zero :
      MonoidalClosed.curry (0 : lightNullSeqGenerator ⊗ 𝟙_ LightCondAb ⟶ A) = 0 := by
    rw [← zero_comp (f := (0 : lightNullSeqGenerator ⊗ 𝟙_ LightCondAb ⟶ A)),
      ← whiskerLeft_zero_light lightNullSeqGenerator (𝟙_ LightCondAb) (𝟙_ LightCondAb),
      MonoidalClosed.curry_natural_left, zero_comp]
  have hcurry : MonoidalClosed.curry ((ρ_ lightNullSeqGenerator).hom ≫ φ) ≫
      (MonoidalClosed.pre oneSubNullSeqShift).app A = 0 := by
    rw [MonoidalClosed.curry_pre_app, MonoidalCategory.rightUnitor_naturality_assoc, h1T,
      comp_zero, hcurry_zero]
  have hcurry0 : MonoidalClosed.curry ((ρ_ lightNullSeqGenerator).hom ≫ φ) = 0 :=
    (cancel_mono ((MonoidalClosed.pre oneSubNullSeqShift).app A)).mp
      (hcurry.trans zero_comp.symm)
  have hφ : φ = 0 := (cancel_epi (ρ_ lightNullSeqGenerator).hom).mp <| by
    have hu := congr_arg MonoidalClosed.uncurry hcurry0
    rw [MonoidalClosed.uncurry_curry, ← hcurry_zero, MonoidalClosed.uncurry_curry] at hu
    exact hu.trans comp_zero.symm
  exact (cancel_epi (cokernel.π oneSubNullSeqShift)).mp (hφ.trans comp_zero.symm)

/-- The cokernel of `1 - T : P ⟶ P` has light solidification `0`. -/
theorem isLightSolidification_cokernel_oneSubNullSeqShift :
    IsLightSolidification (cokernel oneSubNullSeqShift) 0 0 :=
  ⟨isSolid_zero, fun A hA ↦
    ⟨fun _ _ _ ↦ (Limits.isZero_zero LightCondAb).eq_of_src _ _,
      fun g ↦ ⟨0, by simp [hom_cokernel_oneSubNullSeqShift_eq_zero hA g]⟩⟩⟩

/-- For every light solid `S`, the first projection exhibits `S` as the light solidification of
`S ⊞ cokernel (1 - T)`. -/
theorem isLightSolidification_biprod_cokernel (S : LightCondAb) (hS : IsSolid S) :
    IsLightSolidification (S ⊞ cokernel oneSubNullSeqShift) S biprod.fst := by
  refine ⟨hS, fun A hA ↦ ⟨fun _ _ h ↦ (cancel_epi biprod.fst).mp h, fun g ↦ ?_⟩⟩
  refine ⟨biprod.inl ≫ g, biprod.hom_ext' _ _ (by simp) ?_⟩
  simp [hom_cokernel_oneSubNullSeqShift_eq_zero hA (biprod.inr ≫ g)]

private def lightDiscreteIntTensorSelfIso :
    lightDiscreteInt ⊗ lightDiscreteInt ≅ lightDiscreteInt where
  hom := (lightDiscreteIntIsoUnit.hom ▷ lightDiscreteInt) ≫ (λ_ lightDiscreteInt).hom
  inv := (λ_ lightDiscreteInt).inv ≫ (lightDiscreteIntIsoUnit.inv ▷ lightDiscreteInt)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
      Iso.hom_inv_id, MonoidalCategory.id_whiskerRight]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (lightDiscreteIntIsoUnit.inv ▷ _),
      ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]

private def lightPiDiscreteIntTensorIsoAux (I J : Type) [Fintype I] [Fintype J] :
    (∏ᶜ fun _ : I ↦ lightDiscreteInt) ⊗ (∏ᶜ fun _ : J ↦ lightDiscreteInt) ≅
      (∏ᶜ fun _ : I × J ↦ lightDiscreteInt) := by
  classical
  let _ : HasFiniteBiproducts LightCondAb := Abelian.hasFiniteBiproducts
  let fI : I → LightCondAb := fun _ ↦ lightDiscreteInt
  let fJ : J → LightCondAb := fun _ ↦ lightDiscreteInt
  let ιI (i : I) : lightDiscreteInt ⟶ ∏ᶜ fI := biproduct.ι fI i ≫ (biproduct.isoProduct fI).hom
  let ιJ (j : J) : lightDiscreteInt ⟶ ∏ᶜ fJ := biproduct.ι fJ j ≫ (biproduct.isoProduct fJ).hom
  let πI (i : I) : ∏ᶜ fI ⟶ lightDiscreteInt := Pi.π fI i
  let πJ (j : J) : ∏ᶜ fJ ⟶ lightDiscreteInt := Pi.π fJ j
  have hιπI (i i' : I) : ιI i ≫ πI i' = if i = i' then 𝟙 lightDiscreteInt else 0 := by
    dsimp only [ιI, πI]; rw [Category.assoc, biproduct.isoProduct_hom, limit.lift_π, Fan.mk_π_app]
    split_ifs with h
    · subst h; rw [biproduct.ι_π_self]
    · exact biproduct.ι_π_ne fI h
  have hιπJ (j j' : J) : ιJ j ≫ πJ j' = if j = j' then 𝟙 lightDiscreteInt else 0 := by
    dsimp only [ιJ, πJ]; rw [Category.assoc, biproduct.isoProduct_hom, limit.lift_π, Fan.mk_π_app]
    split_ifs with h
    · subst h; rw [biproduct.ι_π_self]
    · exact biproduct.ι_π_ne fJ h
  have hπI (i : I) : (biproduct.isoProduct fI).inv ≫ biproduct.π fI i = πI i := by
    rw [biproduct.isoProduct_inv, biproduct.lift_π]
  have hπJ (j : J) : (biproduct.isoProduct fJ).inv ≫ biproduct.π fJ j = πJ j := by
    rw [biproduct.isoProduct_inv, biproduct.lift_π]
  have htotI : ∑ i : I, πI i ≫ ιI i = 𝟙 (∏ᶜ fI) := by
    calc ∑ i : I, πI i ≫ ιI i
      _ = ∑ i : I, ((biproduct.isoProduct fI).inv ≫ biproduct.π fI i) ≫
            biproduct.ι fI i ≫ (biproduct.isoProduct fI).hom :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [ιI]; rw [← Category.assoc, hπI, Category.assoc]
      _ = (biproduct.isoProduct fI).inv ≫ (∑ i : I, biproduct.π fI i ≫ biproduct.ι fI i) ≫
            (biproduct.isoProduct fI).hom := by
          simp only [Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 (∏ᶜ fI) := by rw [biproduct.total, Category.id_comp, Iso.inv_hom_id]
  have htotJ : ∑ j : J, πJ j ≫ ιJ j = 𝟙 (∏ᶜ fJ) := by
    calc ∑ j : J, πJ j ≫ ιJ j
      _ = ∑ j : J, ((biproduct.isoProduct fJ).inv ≫ biproduct.π fJ j) ≫
            biproduct.ι fJ j ≫ (biproduct.isoProduct fJ).hom :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [ιJ]; rw [← Category.assoc, hπJ, Category.assoc]
      _ = (biproduct.isoProduct fJ).inv ≫ (∑ j : J, biproduct.π fJ j ≫ biproduct.ι fJ j) ≫
            (biproduct.isoProduct fJ).hom := by
          simp only [Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 (∏ᶜ fJ) := by rw [biproduct.total, Category.id_comp, Iso.inv_hom_id]
  refine
    { hom := Pi.lift fun p : I × J ↦ (πI p.1 ⊗ₘ πJ p.2) ≫ lightDiscreteIntTensorSelfIso.hom
      inv := ∑ p : I × J, Pi.π (fun _ : I × J ↦ lightDiscreteInt) p ≫
        lightDiscreteIntTensorSelfIso.inv ≫ (ιI p.1 ⊗ₘ ιJ p.2)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [Preadditive.comp_sum]
    refine (Finset.sum_congr rfl (g := fun p : I × J ↦ (πI p.1 ≫ ιI p.1) ⊗ₘ (πJ p.2 ≫ ιJ p.2))
        fun p _ ↦ ?_).trans ?_
    · rw [← Category.assoc, limit.lift_π, Fan.mk_π_app]
      dsimp only
      rw [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    · rw [Fintype.sum_prod_type]
      calc ∑ i : I, ∑ j : J, (πI i ≫ ιI i) ⊗ₘ (πJ j ≫ ιJ j)
        _ = ∑ i : I, (πI i ≫ ιI i) ⊗ₘ (∑ j : J, πJ j ≫ ιJ j) :=
            Finset.sum_congr rfl fun i _ ↦ (tensorHom_sum_right_light Finset.univ _ _).symm
        _ = (∑ i : I, πI i ≫ ιI i) ⊗ₘ (∑ j : J, πJ j ≫ ιJ j) :=
            (tensorHom_sum_left_light Finset.univ _ _).symm
        _ = 𝟙 (∏ᶜ fI) ⊗ₘ 𝟙 (∏ᶜ fJ) := by rw [htotI, htotJ]
        _ = 𝟙 _ := by rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
  · apply Pi.hom_ext; intro q
    rw [Category.assoc, limit.lift_π, Fan.mk_π_app]
    dsimp only
    rw [Category.id_comp, Preadditive.sum_comp]
    refine (Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun p _ hpq ↦ ?_).trans ?_
    · rw [Category.assoc, Category.assoc, ← Category.assoc (ιI p.1 ⊗ₘ ιJ p.2),
        MonoidalCategory.tensorHom_comp_tensorHom, hιπI, hιπJ]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        simp [h2, tensorHom_zero_right_light]
      · simp [h1, tensorHom_zero_left_light]
    · rw [Category.assoc, Category.assoc, ← Category.assoc (ιI q.1 ⊗ₘ ιJ q.2),
        MonoidalCategory.tensorHom_comp_tensorHom, hιπI, hιπJ]
      simp [MonoidalCategory.tensorHom_id]

/-- Canonical bilinear isomorphism `(∏_I ℤ) ⊗ (∏_J ℤ) ≅ ∏_{I × J} ℤ` in `LightCondAb` for
finite index types `I, J`. -/
def lightPiDiscreteIntTensorIso (I J : Type) [Fintype I] [Fintype J] :
    lightPiDiscreteInt I ⊗ lightPiDiscreteInt J ≅ lightPiDiscreteInt (I × J) :=
  lightPiDiscreteIntTensorIsoAux I J

@[simp] lemma lightPiDiscreteIntTensorIso_hom_π (I J : Type) [Fintype I] [Fintype J]
    (p : I × J) :
    (lightPiDiscreteIntTensorIso I J).hom ≫ Pi.π (fun _ : I × J ↦ lightDiscreteInt) p =
      (Pi.π (fun _ : I ↦ lightDiscreteInt) p.1 ⊗ₘ Pi.π (fun _ : J ↦ lightDiscreteInt) p.2) ≫
        (lightDiscreteIntIsoUnit.hom ▷ lightDiscreteInt) ≫ (λ_ lightDiscreteInt).hom := by
  dsimp only [lightPiDiscreteIntTensorIso, lightPiDiscreteIntTensorIsoAux,
    lightDiscreteIntTensorSelfIso, lightPiDiscreteInt]
  rw [limit.lift_π, Fan.mk_π_app]

/-- For finite index types `I, J`, `∏_{I × J} ℤ` is the solid completed tensor product
`(∏_I ℤ) ⊗^■ (∏_J ℤ)` in `LightCondAb`. -/
theorem isLightSolidTensorProduct_lightPiDiscreteInt (I J : Type) [Fintype I] [Fintype J] :
    IsLightSolidTensorProduct (lightPiDiscreteInt I) (lightPiDiscreteInt J)
      (lightPiDiscreteInt (I × J)) (lightPiDiscreteIntTensorIso I J).hom :=
  ⟨isSolid_lightPiDiscreteInt (I × J), fun _ _ ↦
    ⟨fun _ _ h ↦ (cancel_epi (lightPiDiscreteIntTensorIso I J).hom).mp h,
      fun g ↦ ⟨(lightPiDiscreteIntTensorIso I J).inv ≫ g, Iso.hom_inv_id_assoc _ _⟩⟩⟩

/-- **Solid completed tensor distributivity theorem** combining finite-product tensor distributivity
in `LightCondAb`, profinite product distributivity and universal factorization in `CondensedAb`
(including `ℤ[(ℕ ∪ {∞})²]■ ≅ ∏_{ℕ × ℕ} ℤ`), and arbitrary-index algebraic-dual distributivity. -/
theorem solidCompletedTensor_prod_distributive :
    (∀ (I J : Type) [Fintype I] [Fintype J],
      IsLightSolidTensorProduct (lightPiDiscreteInt I) (lightPiDiscreteInt J)
        (lightPiDiscreteInt (I × J)) (lightPiDiscreteIntTensorIso I J).hom) ∧
    (∀ (X Y : Profinite.{u}),
      Nonempty ((profiniteSolid (ULift.{u + 1} ℤ)).obj (Profinite.of (X × Y)) ≅
        piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ) ×
          Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ))) ∧
      Nonempty (piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ) ×
          Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ)) ≅
        ∏ᶜ fun _ : ULift.{u + 1} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) ↦
          piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ))) ∧
      ∀ (A : CondensedAb.{u}), IsCondensedSolid A →
        Function.Bijective (fun f : piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ
            (LocallyConstant X ℤ) × Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ)) ⟶ A ↦
          (profiniteSolidification (ULift.{u + 1} ℤ)).app (Profinite.of (X × Y)) ≫
            (profiniteSolidProdIsoPiDiscrete X Y).hom ≫ f) ∧
        Function.Bijective (fun f : (∏ᶜ fun _ : ULift.{u + 1}
            (Module.Free.ChooseBasisIndex ℤ (LocallyConstant X ℤ)) ↦
              piDiscreteInt.{u} (Module.Free.ChooseBasisIndex ℤ (LocallyConstant Y ℤ))) ⟶ A ↦
          (profiniteSolidification (ULift.{u + 1} ℤ)).app (Profinite.of (X × Y)) ≫
            (profiniteSolidProdIsoPiDiscrete X Y).hom ≫ (piDiscreteIntProdIso _ _).hom ≫ f)) ∧
    (Nonempty ((profiniteSolid (ULift.{1} ℤ)).obj
        (Profinite.of (natUnionInftyProfinite × natUnionInftyProfinite)) ≅
      piDiscreteInt.{0} (ℕ × ℕ)) ∧
      ∀ (A : CondensedAb.{0}), IsCondensedSolid A →
        Function.Bijective (fun f : piDiscreteInt.{0} (ℕ × ℕ) ⟶ A ↦
          (profiniteSolidification (ULift.{1} ℤ)).app
              (Profinite.of (natUnionInftyProfinite × natUnionInftyProfinite)) ≫
            natUnionInftyProdSolidIsoPiNatProd.hom ≫ f)) ∧
    (∀ (I : Type v) (J : Type w),
      ∃ e : (((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) ≃+ (I × J → ℤ),
        ∀ (Φ : ((I →₀ ℤ) ⊗[ℤ] (J →₀ ℤ)) →ₗ[ℤ] ℤ) (p : I × J),
          e Φ p = Φ (Finsupp.single p.1 1 ⊗ₜ[ℤ] Finsupp.single p.2 1)) :=
  ⟨fun I J _ _ ↦ isLightSolidTensorProduct_lightPiDiscreteInt I J,
    fun X Y ↦ ⟨⟨profiniteSolidProdIsoPiDiscrete X Y⟩, ⟨piDiscreteIntProdIso _ _⟩,
      fun A hA ↦ profiniteSolid_prod_distributive_universal X Y A hA⟩,
    ⟨⟨natUnionInftyProdSolidIsoPiNatProd⟩, fun A hA ↦ natUnionInftyProdSolid_universal A hA⟩,
    fun I J ↦ finsuppTensorDual_prod_distributive I J⟩

private def lightRealPresheaf : LightProfinite.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj S := ModuleCat.of ℤ C(S.unop, ℝ); map f := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    ⟨⟨fun g ↦ g.comp f.unop.hom.hom, rfl⟩, fun _ _ ↦ rfl⟩); map_id _ := rfl; map_comp _ _ := rfl

private def lightReal : LightCondAb :=
  let e : (TopCat.toLightCondSet (TopCat.of ℝ)).obj ≅
      lightRealPresheaf ⋙ CategoryTheory.forget (ModuleCat.{0} ℤ) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let _ : PreservesFiniteProducts (lightRealPresheaf ⋙ CategoryTheory.forget (ModuleCat.{0} ℤ)) :=
    ⟨fun _ ↦ preservesLimitsOfShape_of_natIso e⟩
  LightCondensed.ofSheafForgetLightProfinite lightRealPresheaf
    (regularTopology.equalizerCondition_of_natIso e
      (LightCondensed.equalizerCondition (TopCat.toLightCondSet (TopCat.of ℝ))))

/-- **Negative witness in `LightCondAb`**: the null-sequence generator `P` is NOT light solid. -/
theorem not_isSolid_lightNullSeqGenerator : ¬ IsSolid lightNullSeqGenerator := fun hsolid ↦ by
  have : IsIso ((MonoidalClosed.pre oneSubNullSeqShift).app lightNullSeqGenerator) :=
    (isSolid_def _).mp hsolid
  let e := asIso ((MonoidalClosed.pre oneSubNullSeqShift).app lightNullSeqGenerator)
  let g := (ρ_ _).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (ρ_ _).hom ≫ e.inv)
  have h1g : oneSubNullSeqShift ≫ g = 𝟙 lightNullSeqGenerator := by
    have h' : MonoidalClosed.curry ((ρ_ _).hom ≫ oneSubNullSeqShift ≫ g) =
        MonoidalClosed.curry ((ρ_ _).hom ≫ 𝟙 lightNullSeqGenerator) := by
      rw [← MonoidalCategory.rightUnitor_naturality_assoc, ← MonoidalClosed.curry_pre_app,
        show MonoidalClosed.curry ((ρ_ _).hom ≫ g) = MonoidalClosed.curry (ρ_ _).hom ≫ e.inv
          by simp [g, MonoidalClosed.curry_uncurry],
        Category.assoc, show (MonoidalClosed.pre oneSubNullSeqShift).app _ = e.hom from rfl,
        e.inv_hom_id, Category.comp_id, Category.comp_id]
    simpa [MonoidalClosed.uncurry_curry] using
      congr_arg ((ρ_ lightNullSeqGenerator).inv ≫ MonoidalClosed.uncurry ·) h'
  let afun : OnePoint ℕ → ℝ :=
    fun x ↦ match x with | ∞ => 0 | (n : ℕ) => (1 : ℝ) / ((Nat.sqrt n : ℝ) + 1)
  have hacont : Continuous afun := (OnePoint.continuous_iff_from_nat afun).mpr <|
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp <|
      Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m * m, fun _ ha ↦ Nat.le_sqrt.mpr ha⟩
  let a : lightReal.obj.obj ⟨ℕ∪{∞}⟩ := (⟨afun, hacont⟩ : C(ℕ∪{∞}, ℝ))
  let eR := freeLightCondModAdjunctionHomEquiv (ℕ∪{∞}) lightReal
  let φtilde := eR.symm a; let r := lightNullSeqGeneratorRetract.r
  let i := lightNullSeqGeneratorRetract.i
  have hsec_φ : lightNullSeqInftySection ≫ φtilde = 0 :=
    (freeLightCondModAdjunctionHomEquiv _ lightReal).injective <| by
      rw [freeLight_zero, lightNullSeqInftySection_def]
      change freeLightCondModAdjunctionHomEquiv _ lightReal
        ((LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map lightInftyPt) ≫ φtilde) = 0
      rw [freeLightCondModAdjunctionHomEquiv_comp_left]; dsimp only [φtilde]
      rw [Equiv.apply_symm_apply]; exact ContinuousMap.ext fun _ ↦ rfl
  let φ := i ≫ φtilde; let ψ := g ≫ φ; have hrφ : r ≫ φ = φtilde := by
    dsimp only [r, i]; rw [← Category.assoc, retract_comp_ι_eq, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, hsec_φ, comp_zero, sub_zero]
  let b : C(ℕ∪{∞}, ℝ) := eR (r ≫ ψ)
  have hb_inf : b ∞ = 0 := by
    have h1 := freeLightCondModAdjunctionHomEquiv_comp_left lightInftyPt lightReal (r ≫ ψ)
    rw [show (LightCondensed.free ℤ).map (lightProfiniteToLightCondSet.map lightInftyPt) =
      lightNullSeqInftySection from lightNullSeqInftySection_def.symm, ← Category.assoc,
      lightNullSeqInftySection_comp_retract, zero_comp, freeLight_zero] at h1
    exact congr_arg (fun f : C(LightProfinite.of PUnit, ℝ) ↦ f PUnit.unit) h1.symm
  have hb_step (n : ℕ) : b ↑n - b ↑(n + 1) = afun ↑n := by
    have h2 := congr_arg eR (show φtilde = r ≫ ψ - (LightCondensed.free ℤ).map
          (lightProfiniteToLightCondSet.map natUnionInftyShift) ≫ (r ≫ ψ) by
        rw [← hrφ, show φ = oneSubNullSeqShift ≫ ψ by dsimp only [ψ]; rw [← Category.assoc, h1g,
          Category.id_comp], ← Category.assoc, retract_comp_oneSubNullSeqShift,
          Preadditive.sub_comp, Category.id_comp, Preadditive.sub_comp, Category.assoc])
    dsimp only [φtilde] at h2
    rw [Equiv.apply_symm_apply, freeLight_sub, freeLightCondModAdjunctionHomEquiv_comp_left] at h2
    have h2' := (congr_arg (fun f : C(ℕ∪{∞}, ℝ) ↦ f ↑n) h2).symm
    change b ↑n - b (natUnionInftyShift ↑n) = afun ↑n at h2'
    rw [natUnionInftyShift_apply (↑n : OnePoint ℕ)] at h2'
    exact h2'
  have htelesc (N : ℕ) : b ↑(0 : ℕ) - b ↑N = ∑ k ∈ Finset.range N, afun ↑k := by
    induction N with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← hb_step k]; ring
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (((OnePoint.continuous_iff_from_nat b).mp
    b.continuous).eventually (isOpen_Ioi.mem_nhds (by simp [hb_inf] : (-1 : ℝ) < b ∞)))
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (b ↑(0 : ℕ) + 1); let m : ℕ := max M (max M₀ 1)
  have hbm := hM (m * m) (le_trans (le_max_left _ _) (Nat.le_mul_self m))
  have hsum : (m : ℝ) ≤ ∑ k ∈ Finset.range (m * m), afun ↑k := by
    have hm1 : 1 ≤ m := le_trans (le_max_right M₀ 1) (le_max_right _ _)
    have hm_pos : (0 : ℝ) < m := by positivity
    calc (m : ℝ) = ((m * m : ℕ) : ℝ) * ((1 : ℝ) / (m : ℝ)) := by push_cast; field_simp
      _ = ∑ _ ∈ Finset.range (m * m), (1 : ℝ) / (m : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (m * m), afun ↑k := Finset.sum_le_sum fun k hk ↦
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.sqrt_lt'.mpr (by simpa [sq] using Finset.mem_range.mp hk))
  have hM₀m : (M₀ : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast le_trans (le_max_left M₀ 1) (le_max_right _ _)
  linarith [htelesc (m * m)]

/-- **Negative witness in `LightCondAb`**: free `ℤ[ℕ ∪ {∞}]` is NOT light solid. -/
theorem not_isSolid_lightFreeNatUnionInfty :
    ¬ IsSolid ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) :=
  fun h ↦ not_isSolid_lightNullSeqGenerator (isSolid_retract lightNullSeqGeneratorRetract h)

/-- **Light solidity positive and negative witnesses**: discrete `ℤ` and `∏_ℕ ℤ` are nonzero and
light solid, `ℤ_disc ⊗^■ ℤ_disc ≅ ℤ_disc`, `(∏_{Fin 2} ℤ) ⊗^■ (∏_{Fin 3} ℤ) ≅ ∏_{Fin 2 × Fin 3} ℤ`,
`(∏_ℕ ℤ) ⊞ cokernel (1 - T)` solidifies to `∏_ℕ ℤ`, while `lightNullSeqGenerator` and free
`ℤ[ℕ ∪ {∞}]` are not light solid. -/
theorem lightSolid_positive_and_negative_witnesses :
    (IsSolid lightDiscreteInt ∧ ¬ IsZero lightDiscreteInt) ∧
      (IsSolid (lightPiDiscreteInt ℕ) ∧ ¬ IsZero (lightPiDiscreteInt ℕ)) ∧
      (∃ ι : lightDiscreteInt ⊗ lightDiscreteInt ⟶ lightDiscreteInt,
        IsLightSolidTensorProduct lightDiscreteInt lightDiscreteInt lightDiscreteInt ι) ∧
      IsLightSolidTensorProduct (lightPiDiscreteInt (Fin 2)) (lightPiDiscreteInt (Fin 3))
        (lightPiDiscreteInt (Fin 2 × Fin 3))
        (lightPiDiscreteIntTensorIso (Fin 2) (Fin 3)).hom ∧
      IsLightSolidification (lightPiDiscreteInt ℕ ⊞ cokernel oneSubNullSeqShift)
        (lightPiDiscreteInt ℕ) biprod.fst ∧
      ¬ IsSolid lightNullSeqGenerator ∧
      ¬ IsSolid ((LightCondensed.free ℤ).obj (ℕ∪{∞}).toCondensed) :=
  ⟨⟨isSolid_lightDiscreteInt, lightDiscreteInt_not_isZero⟩,
    ⟨isSolid_lightPiDiscreteInt ℕ, lightPiDiscreteInt_not_isZero⟩,
    lightDiscreteInt_solidTensorProduct_self,
    isLightSolidTensorProduct_lightPiDiscreteInt (Fin 2) (Fin 3),
    isLightSolidification_biprod_cokernel (lightPiDiscreteInt ℕ) (isSolid_lightPiDiscreteInt ℕ),
    not_isSolid_lightNullSeqGenerator, not_isSolid_lightFreeNatUnionInfty⟩

end LightSolidWitnesses

end SolidCompletedTensor

end

end Condensed.NuclearLiquidSolid
