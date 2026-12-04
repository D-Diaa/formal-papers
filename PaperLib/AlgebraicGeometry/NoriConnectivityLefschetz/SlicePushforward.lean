/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ThomProduct
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Compactly Supported Slice Pushforward and Open Duality Compatibility

Let `F` and `H` be finite-dimensional real normed vector spaces of dimensions `r` and `d`, and let
`S ⊆ F × H` be an open subset with zero-slice `S₀ = {x : H | (0, x) ∈ S}`.

## Main declarations

* `AlgebraicGeometry.sliceSet`, `isOpen_sliceSet`, `sliceIncl`, `sliceIncl_apply`,
  `isOpenEmbedding_inclusion_hom`: zero-slice subset `S₀ = {x : H | (0, x) ∈ S}` and its inclusion
  `S₀ ⟶ S`.
* `AlgebraicGeometry.slicePushforward`,
  `compactSupportCohomologyι_slicePushforward_eq_relProdCross`, `slicePushforward_naturality`:
  compactly supported slice pushforward `H^p_c(S₀; ℚ) ⟶ H^{r + p}_c(S; ℚ)` via the closed-ball
  Thom class `thomClassBall F hε` and relative cross product `relProdCross`, with naturality under
  open inclusions `S' ⊆ S`.
* `AlgebraicGeometry.slicePushforward_comp_openDualityMap`: compatibility with open Poincaré
  duality: for `p + q = dim H`,
  `slicePushforward hS p ≫ openDualityMap_S = thomProdConst F H • (openDualityMap_S₀ ≫ i_*)`.
* `AlgebraicGeometry.epi_sliceIncl_homology_of_epi_slicePushforward`,
  `mono_sliceIncl_homology_of_mono_slicePushforward`,
  `isIso_sliceIncl_homology_of_isIso_slicePushforward`: transfer of epimorphism, monomorphism, and
  isomorphism from `slicePushforward hS p` to `(sliceIncl S)_*` on `H_q(-; ℚ)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### Auxiliary Helpers -/

section Helpers

/-- The inclusion morphism `U ⟶ V` between subsets `U ⊆ V` of a topological space is an open
embedding whenever `U` is open. -/
lemma isOpenEmbedding_inclusion_hom {X : Type 0} [TopologicalSpace X] {U V : Set X}
    (hUV : U ⊆ V) (hU : IsOpen U) :
    IsOpenEmbedding (TopCat.ofHom (ContinuousMap.inclusion hUV)) := by
  refine ⟨IsEmbedding.inclusion hUV, ?_⟩
  have hrange : Set.range (TopCat.ofHom (ContinuousMap.inclusion hUV)) = Subtype.val ⁻¹' U := by
    ext ⟨x, hxV⟩
    simp only [Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨⟨y, hy⟩, hyx⟩ ↦ by cases hyx; exact hy, fun hxU ↦ ⟨⟨x, hxU⟩, rfl⟩⟩
  rw [hrange]
  exact hU.preimage continuous_subtype_val

private lemma isOpenEmbedding_comp_hom {Y X Z : TopCat.{0}} {f : Y ⟶ X} {j : X ⟶ Z}
    (hf : IsOpenEmbedding f) (hj : IsOpenEmbedding j) : IsOpenEmbedding (f ≫ j) :=
  hj.comp hf

private lemma ofSubsetMap_id_comp {Y : TopCat.{0}} {A B C : Set Y}
    (h₁ : Set.MapsTo (𝟙 Y) A B) (h₂ : Set.MapsTo (𝟙 Y) B C) :
    TopPair.ofSubsetMap (𝟙 Y) h₁ ≫ TopPair.ofSubsetMap (𝟙 Y) h₂ =
      TopPair.ofSubsetMap (𝟙 Y) (h₂.comp h₁) :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq h₁ h₂ (h₂.comp h₁) (Category.id_comp _)

private def pairIsoOfEq {Y : TopCat.{0}} {A B : Set Y} (h : A = B) :
    TopPair.ofSubset A ≅ TopPair.ofSubset B where
  hom := TopPair.ofSubsetMap (𝟙 Y) (mapsTo_id_of_subset h.subset)
  inv := TopPair.ofSubsetMap (𝟙 Y) (mapsTo_id_of_subset h.superset)
  hom_inv_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)
  inv_hom_id := (ofSubsetMap_id_comp _ _).trans (TopPair.ofSubsetMap_id _)

private lemma openDualityMap_congr {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : TopCat.{0}} {j₁ j₂ : X ⟶ TopCat.of E} (h : j₁ = j₂)
    (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂) (p q : ℕ)
    (hpq : p + q = Module.finrank ℝ E) :
    openDualityMap hj₁ p q hpq = openDualityMap hj₂ p q hpq := by
  subst h
  rfl

private abbrev prodToTensor (F H : Type 0) [TopologicalSpace F] [TopologicalSpace H] :
    TopCat.of (F × H) ⟶ TopCat.of F ⊗ TopCat.of H :=
  TopCat.ofHom ⟨id, continuous_id⟩

private lemma mapsTo_prodToTensor_compl_prod {F H : Type 0} [TopologicalSpace F]
    [TopologicalSpace H] (A : Set F) (B : Set H) :
    Set.MapsTo (prodToTensor F H) (A ×ˢ B : Set (TopCat.of (F × H)))ᶜ
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' Aᶜ ∪ snd (TopCat.of F) (TopCat.of H) ⁻¹' Bᶜ) := by
  rintro ⟨v, x⟩ hnot
  change ¬ (v ∈ A ∧ x ∈ B) at hnot
  change v ∉ A ∨ x ∉ B
  tauto

end Helpers

/-! ### Zero-Slice Inclusion -/

section SliceInclusion

variable {F H : Type 0} [TopologicalSpace F] [Zero F] [TopologicalSpace H]

/-- The zero-slice `{x : H | (0, x) ∈ S}` of a subset `S ⊆ F × H`. -/
abbrev sliceSet (S : Set (F × H)) : Set H := Prod.mk (0 : F) ⁻¹' S

/-- The zero-slice of an open subset `S ⊆ F × H` is open in `H`. -/
lemma isOpen_sliceSet {S : Set (F × H)} (hS : IsOpen S) : IsOpen (sliceSet S) :=
  hS.preimage (continuous_const.prodMk continuous_id)

/-- The slice inclusion `S₀ ⟶ S`, `x ↦ (0, x)`. -/
def sliceIncl (S : Set (F × H)) : TopCat.of ↥(sliceSet S) ⟶ TopCat.of ↥S :=
  TopCat.ofHom ⟨fun x ↦ ⟨(0, x.1), x.2⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- Pointwise formula for the zero-slice inclusion `sliceIncl S`. -/
@[simp]
lemma sliceIncl_apply (S : Set (F × H)) (x : ↥(sliceSet S)) :
    sliceIncl S x = ⟨(0, x.1), x.2⟩ := by
  rfl

end SliceInclusion

/-! ### Compactly Supported Slice Pushforward -/

section SlicePushforward

variable {F H : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- The subtype inclusion `S ⟶ F ⊗ H` typed with codomain `TopCat.of F ⊗ TopCat.of H`. -/
private abbrev subProd (S : Set (F × H)) : TopCat.of ↥S ⟶ TopCat.of F ⊗ TopCat.of H :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The image of a compact subset `K ⊆ S₀` in `H`. -/
private abbrev sliceCompact {S : Set (F × H)} (K : Compacts (TopCat.of ↥(sliceSet S))) :
    Compacts (TopCat.of H) :=
  K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S)))
    (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S))).hom.continuous

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
/-- For an open set `S ⊆ F × H` and compact `K ⊆ S₀`, the generalized tube lemma yields `ε > 0`
and an open `U_H ⊇ K` in `H` such that `ball 0 (2 * ε) ×ˢ U_H ⊆ S`. -/
private lemma exists_tube_of_compacts {S : Set (F × H)} (hS : IsOpen S)
    (K : Compacts (TopCat.of ↥(sliceSet S))) :
    ∃ (ε : ℝ) (U_H : Set H), 0 < ε ∧ IsOpen U_H ∧
      ((sliceCompact K : Compacts (TopCat.of H)) : Set H) ⊆ U_H ∧
      Metric.ball (0 : F) (2 * ε) ×ˢ U_H ⊆ S := by
  have hsub : ({(0 : F)} : Set F) ×ˢ (sliceCompact K : Set H) ⊆ S := by
    rintro ⟨v, x⟩ ⟨hv, ⟨⟨x', hx'⟩, _, rfl⟩⟩
    have hv' : v = 0 := hv
    subst hv'
    exact hx'
  obtain ⟨U_F, U_H, hUF, hUH, h0UF, hKUH, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (sliceCompact K).isCompact hS hsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hUF 0 (h0UF rfl)
  refine ⟨r / 2, U_H, half_pos hr_pos, hUH, hKUH, ?_⟩
  rw [mul_div_cancel₀ r two_ne_zero]
  exact (Set.prod_mono_left hr_sub).trans hprod

/-- The compact subset `closedBall 0 ε ×ˢ sliceCompact K` viewed inside `TopCat.of ↥S`. -/
private def ballProdCompact {S : Set (F × H)} (K : Compacts (TopCat.of ↥(sliceSet S)))
    {ε : ℝ} (hsub : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S) :
    Compacts (TopCat.of ↥S) where
  carrier := Subtype.val ⁻¹' (Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H))
  isCompact' := by
    have hcomp : IsCompact (Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H)) :=
      (isCompact_closedBall (0 : F) ε).prod (sliceCompact K).isCompact
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    rwa [Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma mapsTo_subProd_ballProdCompact {S : Set (F × H)}
    (K : Compacts (TopCat.of ↥(sliceSet S))) {ε : ℝ}
    (hsub : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S) :
    Set.MapsTo (subProd S) (ballProdCompact K hsub : Set (TopCat.of ↥S))ᶜ
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (sliceCompact K : Set H)ᶜ) := by
  rintro ⟨⟨v, x⟩, _⟩ hnot
  change ¬ (v ∈ Metric.closedBall (0 : F) ε ∧ x ∈ (sliceCompact K : Set H)) at hnot
  change v ∉ Metric.closedBall (0 : F) ε ∨ x ∉ (sliceCompact K : Set H)
  tauto

/-- The component morphism `H^p(S₀, S₀ \ K) ⟶ H^{r + p}_c(S)` for a chosen `ε > 0` with
`closedBall 0 ε ×ˢ sliceCompact K ⊆ S`. -/
private def slicePushforwardComp {S : Set (F × H)} (hS : IsOpen S) (p : ℕ)
    (K : Compacts (TopCat.of ↥(sliceSet S))) {ε : ℝ} (hε : 0 < ε)
    (hsub : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S) :
    (TopPair.ofSubset (K : Set (TopCat.of ↥(sliceSet S)))ᶜ).singularCohomology
        ratMod ℚ ratMod p ⟶
      (TopCat.of ↥S).compactSupportCohomology ratMod ℚ ratMod (Module.finrank ℝ F + p) :=
  (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
      (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS)) K p).inv ≫
    ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
      Metric.isClosed_closedBall.isOpen_compl (sliceCompact K).isCompact.isClosed.isOpen_compl
      (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε)) ≫
    TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (subProd S) (mapsTo_subProd_ballProdCompact K hsub))
      (Module.finrank ℝ F + p) ≫
    TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) (ballProdCompact K hsub)

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma eK_hom_comp_slicePushforwardComp {S : Set (F × H)} (hS : IsOpen S) (p : ℕ)
    (K : Compacts (TopCat.of ↥(sliceSet S))) {ε : ℝ} (hε : 0 < ε)
    (hsub : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S) :
    (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS)) K p).hom ≫
      slicePushforwardComp hS p K hε hsub =
      ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
        Metric.isClosed_closedBall.isOpen_compl (sliceCompact K).isCompact.isClosed.isOpen_compl
        (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε)) ≫
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (subProd S) (mapsTo_subProd_ballProdCompact K hsub))
        (Module.finrank ℝ F + p) ≫
      TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) (ballProdCompact K hsub) :=
  Iso.hom_inv_id_assoc _ _

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
/-- Monotonicity of `slicePushforwardComp` in both `K ≤ L` and `ε₁ ≤ ε₂`. -/
private lemma slicePushforwardComp_compat {S : Set (F × H)} (hS : IsOpen S) (p : ℕ)
    {K L : Compacts (TopCat.of ↥(sliceSet S))} (hKL : K ≤ L)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε : ε₁ ≤ ε₂)
    (hsub₁ : Metric.closedBall (0 : F) ε₁ ×ˢ (sliceCompact K : Set H) ⊆ S)
    (hsub₂ : Metric.closedBall (0 : F) ε₂ ×ˢ (sliceCompact L : Set H) ⊆ S) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥(sliceSet S)))
        (TopCat.mapsTo_id_compl_compacts hKL)) p ≫
      slicePushforwardComp hS p L hε₂ hsub₂ = slicePushforwardComp hS p K hε₁ hsub₁ := by
  have hS₀ : IsOpen (sliceSet S) := isOpen_sliceSet hS
  have hKL_H : sliceCompact K ≤ sliceCompact L := Compacts.map_mono _ _ hKL
  have hKS_LS : ballProdCompact K hsub₁ ≤ ballProdCompact L hsub₂ :=
    fun ⟨⟨v, x⟩, _⟩ ⟨hv, hx⟩ ↦ ⟨Metric.closedBall_subset_closedBall hε hv, hKL_H hx⟩
  have hexc := TopCat.singularCohomologyComplCompactsMapIso_inv_naturality
    (R := ratMod) (k := ℚ) (M := ratMod)
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀) hKL p
  dsimp only [slicePushforwardComp]
  rw [← Category.assoc _ (TopCat.singularCohomologyComplCompactsMapIso _ _ _ _ L p).inv, hexc]
  ext α
  simp only [ConcreteCategory.comp_apply]
  let β := (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀) K p).inv α
  have hnat := relProdCross_naturality (X := TopCat.of F) (Y := TopCat.of H)
    (X' := TopCat.of F) (Y' := TopCat.of H)
    Metric.isClosed_closedBall.isOpen_compl (sliceCompact L).isCompact.isClosed.isOpen_compl
    Metric.isClosed_closedBall.isOpen_compl (sliceCompact K).isCompact.isClosed.isOpen_compl
    (𝟙 (TopCat.of F)) (𝟙 (TopCat.of H))
    (mapsTo_id_of_subset (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hε)))
    (TopCat.mapsTo_id_compl_compacts hKL_H)
    (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε₁) β
  rw [thomClassBall_pullback_le F hε₁ hε₂ hε] at hnat
  change TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) (ballProdCompact L hsub₂)
      (TopPair.singularCohomologyMap _ (Module.finrank ℝ F + p)
        (relProdCross (TopCat.of F) (TopCat.of H) _ _ _ _ _ rfl (thomClassBall F hε₂)
          (TopPair.singularCohomologyMap _ p β))) =
    TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) (ballProdCompact K hsub₁)
      (TopPair.singularCohomologyMap _ (Module.finrank ℝ F + p)
        (relProdCross (TopCat.of F) (TopCat.of H) _ _ _ _ _ rfl (thomClassBall F hε₁) β))
  rw [hnat, ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (Module.finrank ℝ F + p)
    hKS_LS]
  simp only [ConcreteCategory.comp_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
  refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ (Module.finrank ℝ F + p) _) ?_
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (by rw [id_tensorHom_id, Category.comp_id, Category.id_comp])

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma slicePushforwardComp_eq_of_radii {S : Set (F × H)} (hS : IsOpen S) (p : ℕ)
    (K : Compacts (TopCat.of ↥(sliceSet S))) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hsub₁ : Metric.closedBall (0 : F) ε₁ ×ˢ (sliceCompact K : Set H) ⊆ S)
    (hsub₂ : Metric.closedBall (0 : F) ε₂ ×ˢ (sliceCompact K : Set H) ⊆ S) :
    slicePushforwardComp hS p K hε₁ hsub₁ = slicePushforwardComp hS p K hε₂ hsub₂ := by
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hsub : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S :=
    (Set.prod_mono_left (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hsub₁
  have h1 := slicePushforwardComp_compat hS p (le_refl K) hε hε₁ (min_le_left _ _) hsub hsub₁
  have h2 := slicePushforwardComp_compat hS p (le_refl K) hε hε₂ (min_le_right _ _) hsub hsub₂
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, Category.id_comp] at h1 h2
  exact h1.trans h2.symm

/-- **The compactly supported slice pushforward** `H^p_c(S₀; ℚ) ⟶ H^{dim F + p}_c(S; ℚ)` for an
open set `S ⊆ F × H` and its zero-slice `S₀ = {x : H | (0, x) ∈ S}`. -/
def slicePushforward {S : Set (F × H)} (hS : IsOpen S) (p : ℕ) :
    (TopCat.of ↥(sliceSet S)).compactSupportCohomology ratMod ℚ ratMod p ⟶
      (TopCat.of ↥S).compactSupportCohomology ratMod ℚ ratMod (Module.finrank ℝ F + p) :=
  TopCat.compactSupportCohomologyDesc
    (fun K ↦
      let htube := exists_tube_of_compacts hS K
      slicePushforwardComp hS p K htube.choose_spec.choose_spec.1
        ((Set.prod_mono_left (Metric.closedBall_subset_ball (by
            linarith [htube.choose_spec.choose_spec.1]))).trans
          ((Set.prod_mono_right htube.choose_spec.choose_spec.2.2.1).trans
            htube.choose_spec.choose_spec.2.2.2)))
    (fun K L hKL ↦ by
      let tK := exists_tube_of_compacts hS K
      let tL := exists_tube_of_compacts hS L
      let εK := tK.choose
      let εL := tL.choose
      have hεK : 0 < εK := tK.choose_spec.choose_spec.1
      have hεL : 0 < εL := tL.choose_spec.choose_spec.1
      have hsubK : Metric.closedBall (0 : F) εK ×ˢ (sliceCompact K : Set H) ⊆ S :=
        (Set.prod_mono_left (Metric.closedBall_subset_ball (by linarith))).trans
          ((Set.prod_mono_right tK.choose_spec.choose_spec.2.2.1).trans
            tK.choose_spec.choose_spec.2.2.2)
      have hsubL : Metric.closedBall (0 : F) εL ×ˢ (sliceCompact L : Set H) ⊆ S :=
        (Set.prod_mono_left (Metric.closedBall_subset_ball (by linarith))).trans
          ((Set.prod_mono_right tL.choose_spec.choose_spec.2.2.1).trans
            tL.choose_spec.choose_spec.2.2.2)
      let ε := min εK εL
      have hε : 0 < ε := lt_min hεK hεL
      have hsubK' : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S :=
        (Set.prod_mono_left (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hsubK
      exact (slicePushforwardComp_compat hS p hKL hε hεL (min_le_right _ _) hsubK' hsubL).trans
        (slicePushforwardComp_eq_of_radii hS p K hε hεK hsubK' hsubK))

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
/-- Evaluating `slicePushforward hS p` on a compactly supported class supported in `K` using any
valid radius `ε > 0` with `closedBall 0 ε ×ˢ sliceCompact K ⊆ S`. -/
private lemma compactSupportCohomologyι_slicePushforward_eq {S : Set (F × H)} (hS : IsOpen S)
    (p : ℕ) (K : Compacts (TopCat.of ↥(sliceSet S))) {ε : ℝ} (hε : 0 < ε)
    (hsub : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S) :
    TopCat.compactSupportCohomologyι p K ≫ slicePushforward hS p =
      slicePushforwardComp hS p K hε hsub :=
  (TopCat.compactSupportCohomologyι_desc _ _ K).trans
    (slicePushforwardComp_eq_of_radii hS p K _ hε _ hsub)

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
/-- Evaluating `slicePushforward hS p` on a compactly supported class supported in `K` via
relative cross product with `thomClassBall F hε`, pushed into any compact `L ⊆ S` containing
`closedBall 0 ε ×ˢ sliceCompact K`. -/
theorem compactSupportCohomologyι_slicePushforward_eq_relProdCross {S : Set (F × H)}
    (hS : IsOpen S) (p : ℕ) (K : Compacts (TopCat.of ↥(sliceSet S)))
    {ε : ℝ} (hε : 0 < ε)
    (hsub : Metric.closedBall (0 : F) ε ×ˢ
      (K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S))) continuous_subtype_val :
        Set H) ⊆ S)
    (L : Compacts (TopCat.of ↥S))
    (hKL : ∀ x : ↥S, x.1.1 ∈ Metric.closedBall (0 : F) ε →
      x.1.2 ∈ (K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S)))
        continuous_subtype_val : Set H) → x ∈ L) :
    let K_H := K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S))) continuous_subtype_val
    let jS : TopCat.of ↥S ⟶ TopCat.of F ⊗ TopCat.of H :=
      TopCat.ofHom ⟨fun x ↦ x.1, continuous_subtype_val⟩
    let hmaps : Set.MapsTo jS (L : Set (TopCat.of ↥S))ᶜ
        (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
          snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ) := fun x hx ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
      exact hx (hKL x hnot.1 hnot.2)
    (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS)) K p).hom ≫
      TopCat.compactSupportCohomologyι p K ≫ slicePushforward hS p =
      ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
        Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
        (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε)) ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap jS hmaps) (Module.finrank ℝ F + p) ≫
      TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) L := by
  intro K_H jS hmaps
  have hle : ballProdCompact K hsub ≤ L := fun x hx ↦ hKL x hx.1 hx.2
  rw [compactSupportCohomologyι_slicePushforward_eq hS p K hε hsub,
    eK_hom_comp_slicePushforwardComp,
    ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (Module.finrank ℝ F + p) hle]
  congr 1
  rw [← Category.assoc, ← TopPair.singularCohomologyMap_comp]
  congr 2
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hmaps (Category.id_comp jS)

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
/-- **Naturality of `slicePushforward`** with respect to open inclusions `S' ⊆ S`: extending by zero
from `S'₀` to `S₀` and pushing forward equals pushing forward on `S'` and extending by zero from
`S'` to `S`. -/
theorem slicePushforward_naturality {S' S : Set (F × H)} (hS' : IsOpen S') (hS : IsOpen S)
    (hsub : S' ⊆ S) (p : ℕ) :
    have hsub₀ : sliceSet S' ⊆ sliceSet S := fun _ hx ↦ hsub hx
    have : T2Space (TopCat.of ↥(sliceSet S)) :=
      (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS)).isEmbedding.t2Space
    have : T2Space (TopCat.of ↥S) :=
      (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS).isEmbedding.t2Space
    TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod)
        (isOpenEmbedding_inclusion_hom hsub₀ (isOpen_sliceSet hS')) p ≫
      slicePushforward hS p =
      slicePushforward hS' p ≫
        TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod)
          (isOpenEmbedding_inclusion_hom hsub hS') (Module.finrank ℝ F + p) := by
  have hsub₀ : sliceSet S' ⊆ sliceSet S := fun _ hx ↦ hsub hx
  have hS₀ : IsOpen (sliceSet S) := isOpen_sliceSet hS
  have hS'₀ : IsOpen (sliceSet S') := isOpen_sliceSet hS'
  have : T2Space (TopCat.of ↥(sliceSet S)) :=
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀).isEmbedding.t2Space
  have : T2Space (TopCat.of ↥S) :=
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS).isEmbedding.t2Space
  let inc₀ := TopCat.ofHom (ContinuousMap.inclusion hsub₀)
  let inc := TopCat.ofHom (ContinuousMap.inclusion hsub)
  have hinc₀ : IsOpenEmbedding inc₀ := isOpenEmbedding_inclusion_hom hsub₀ hS'₀
  have hinc : IsOpenEmbedding inc := isOpenEmbedding_inclusion_hom hsub hS'
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  obtain ⟨ε, U_H, hε, _, hKUH, hball⟩ := exists_tube_of_compacts hS' K
  have hsubK' : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K : Set H) ⊆ S' :=
    (Set.prod_mono_left (Metric.closedBall_subset_ball (by linarith))).trans
      ((Set.prod_mono_right hKUH).trans hball)
  let K_S₀ : Compacts (TopCat.of ↥(sliceSet S)) := K.map inc₀ inc₀.hom.continuous
  have hKH_eq : sliceCompact K_S₀ = sliceCompact K := by
    ext x
    simp only [sliceCompact, K_S₀, inc₀, Compacts.coe_map, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hyS⟩, ⟨⟨z, hzS'⟩, hzK, hEq1⟩, hEq2⟩
      have hzy : z = y := congrArg Subtype.val hEq1
      subst hzy
      cases hEq2
      exact ⟨⟨z, hzS'⟩, hzK, rfl⟩
    · rintro ⟨⟨z, hzS'⟩, hzK, rfl⟩
      exact ⟨⟨z, hsub hzS'⟩, ⟨⟨z, hzS'⟩, hzK, rfl⟩, rfl⟩
  have hsubK : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K_S₀ : Set H) ⊆ S :=
    hKH_eq.symm ▸ hsubK'.trans hsub
  have hKS_le : (ballProdCompact K hsubK').map inc inc.hom.continuous ≤
      ballProdCompact K_S₀ hsubK := by
    rintro ⟨⟨v, x⟩, _⟩ ⟨⟨⟨v', x'⟩, _⟩, hmem, hEq⟩
    have hvx : (v', x') = (v, x) := congrArg Subtype.val hEq
    cases hvx
    change v ∈ Metric.closedBall (0 : F) ε ∧ x ∈ (sliceCompact K_S₀ : Set H)
    rw [hKH_eq]
    exact hmem
  -- Precompose with the excision isomorphism `(subVal S'₀)^* : H^p(H, K_Hᶜ) ≅ H^p(S'₀, Kᶜ)`.
  let eK' := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS'₀) K p
  let eK := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀) K_S₀ p
  refine (cancel_epi eK'.hom).1 ?_
  -- Left-hand side: factor `(subVal S'₀)^* = (subVal S₀)^* ≫ inc₀^*`.
  have hsub₀_fac : eK'.hom =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of H))
        (TopCat.mapsTo_id_compl_compacts hKH_eq.ge)) p ≫
      eK.hom ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap inc₀
        (TopCat.mapsTo_compl_compacts_map hinc₀.injective K)) p := by
    simp only [eK', eK, TopCat.singularCohomologyComplCompactsMapIso_hom,
      ← TopPair.singularCohomologyMap_comp]
    congr 1
    have hmaps1 : Set.MapsTo (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S')))
        (K : Set (TopCat.of ↥(sliceSet S')))ᶜ (sliceCompact K_S₀ : Set (TopCat.of H))ᶜ :=
      fun ⟨x, hxS'⟩ hx hmem ↦ hx (by
        have hmem' : x ∈ (sliceCompact K : Set H) := by rwa [← hKH_eq]
        rcases hmem' with ⟨⟨y, hy⟩, hyK, hEq⟩
        cases (hEq : y = x)
        exact hyK)
    have hcomp1 : TopPair.ofSubsetMap inc₀ (TopCat.mapsTo_compl_compacts_map hinc₀.injective K) ≫
        TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S)))
          (TopCat.mapsTo_compl_compacts_map
            (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀).injective K_S₀) =
        TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S'))) hmaps1 :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x; rfl)
    rw [hcomp1]
    exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
  -- Simplify LHS.
  have hlhs : eK'.hom ≫ TopCat.compactSupportCohomologyι p K ≫
      TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hinc₀ p ≫
      slicePushforward hS p =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of H))
          (TopCat.mapsTo_id_compl_compacts hKH_eq.ge)) p ≫
        ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
          Metric.isClosed_closedBall.isOpen_compl
          (sliceCompact K_S₀).isCompact.isClosed.isOpen_compl
          (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε)) ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (subProd S) (mapsTo_subProd_ballProdCompact K_S₀ hsubK))
          (Module.finrank ℝ F + p) ≫
        TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) (ballProdCompact K_S₀ hsubK) := by
    rw [hsub₀_fac, Category.assoc, Category.assoc,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend_assoc hinc₀ p K,
      compactSupportCohomologyι_slicePushforward_eq hS p K_S₀ hε hsubK]
    dsimp only [slicePushforwardComp]
    rw [Iso.hom_inv_id_assoc]
  -- Simplify RHS.
  have hmaps_subS : Set.MapsTo (subProd S)
      ((ballProdCompact K hsubK').map inc inc.hom.continuous : Set (TopCat.of ↥S))ᶜ
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (sliceCompact K : Set H)ᶜ) := by
    rintro ⟨⟨v, x⟩, _⟩ hnot
    change v ∉ Metric.closedBall (0 : F) ε ∨ x ∉ (sliceCompact K : Set H)
    rw [← not_and_or]
    rintro ⟨hv, hx⟩
    exact hnot ⟨⟨(v, x), hsubK' ⟨hv, hx⟩⟩, ⟨hv, hx⟩, rfl⟩
  have hsubS_fac : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (TopPair.ofSubsetMap (subProd S') (mapsTo_subProd_ballProdCompact K hsubK'))
        (Module.finrank ℝ F + p) =
      TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap (subProd S) hmaps_subS) (Module.finrank ℝ F + p) ≫
      TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap inc
          (TopCat.mapsTo_compl_compacts_map hinc.injective (ballProdCompact K hsubK')))
        (Module.finrank ℝ F + p) := by
    rw [← TopPair.singularCohomologyMap_comp]
    congr 1
    exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x <;> rfl)).symm
  have hrhs : eK'.hom ≫ TopCat.compactSupportCohomologyι p K ≫
      slicePushforward hS' p ≫
      TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hinc
        (Module.finrank ℝ F + p) =
      ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
          Metric.isClosed_closedBall.isOpen_compl
          (sliceCompact K).isCompact.isClosed.isOpen_compl
          (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε)) ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (subProd S) hmaps_subS)
          (Module.finrank ℝ F + p) ≫
        TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p)
          ((ballProdCompact K hsubK').map inc inc.hom.continuous) := by
    rw [← Category.assoc (TopCat.compactSupportCohomologyι p K),
      compactSupportCohomologyι_slicePushforward_eq hS' p K hε hsubK',
      ← Category.assoc eK'.hom, eK_hom_comp_slicePushforwardComp hS' p K hε hsubK',
      hsubS_fac]
    simp only [Category.assoc]
    rw [TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend hinc
      (Module.finrank ℝ F + p) (ballProdCompact K hsubK')]
  rw [hlhs, hrhs]
  -- Compare LHS and RHS using `relProdCross_naturality` for `𝟙 F`, `𝟙 H` and `hKS_le`.
  ext β
  simp only [ConcreteCategory.comp_apply]
  have hnat := relProdCross_naturality (X := TopCat.of F) (Y := TopCat.of H)
    (X' := TopCat.of F) (Y' := TopCat.of H)
    Metric.isClosed_closedBall.isOpen_compl (sliceCompact K_S₀).isCompact.isClosed.isOpen_compl
    Metric.isClosed_closedBall.isOpen_compl (sliceCompact K).isCompact.isClosed.isOpen_compl
    (𝟙 (TopCat.of F)) (𝟙 (TopCat.of H))
    (mapsTo_id_of_subset Set.Subset.rfl) (TopCat.mapsTo_id_compl_compacts hKH_eq.ge)
    (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε) β
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ModuleCat.id_apply] at hnat
  change TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p) (ballProdCompact K_S₀ hsubK)
      (TopPair.singularCohomologyMap _ (Module.finrank ℝ F + p)
        (relProdCross (TopCat.of F) (TopCat.of H) _ _ _ _ _ rfl (thomClassBall F hε)
          (TopPair.singularCohomologyMap _ p β))) =
    TopCat.compactSupportCohomologyι (Module.finrank ℝ F + p)
        ((ballProdCompact K hsubK').map inc inc.hom.continuous)
      (TopPair.singularCohomologyMap _ (Module.finrank ℝ F + p)
        (relProdCross (TopCat.of F) (TopCat.of H) _ _ _ _ _ rfl (thomClassBall F hε) β))
  rw [hnat, ← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (Module.finrank ℝ F + p)
    hKS_le]
  simp only [ConcreteCategory.comp_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
  refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ (Module.finrank ℝ F + p) _) ?_
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (by rw [id_tensorHom_id, Category.comp_id, Category.id_comp])

end SlicePushforward

/-! ### Half-Cap of the Euclidean Fundamental Class with a Closed-Ball Thom Class -/

section HalfCapFundamentalClass

variable (F H : Type 0) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Two classes in the 1-dimensional rational local homology `H_d(H, {0}ᶜ; ℚ)` are equal iff they
have the same Kronecker pairing with `thomClass H`. -/
private lemma eq_of_singularKronecker_thomClass_eq
    {z₁ z₂ : ↥((TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularHomology
      ratMod (Module.finrank ℝ H))}
    (h : (TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularKronecker ℚ
        (Module.finrank ℝ H) (thomClass H) z₁ =
      (TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularKronecker ℚ
        (Module.finrank ℝ H) (thomClass H) z₂) :
    z₁ = z₂ := by
  let e := TauCeti.singularHomologyComplSingletonFinrankIso ratMod (OpenPartialHomeomorph.refl H)
    (by simp : (0 : H) ∈ (OpenPartialHomeomorph.refl H).source)
  let a : ℚ := e.hom (z₁ - z₂)
  let b : ℚ := e.hom (euclidLocalClass H 0)
  have hb : b ≠ 0 := fun h0 ↦
    euclidLocalClass_ne_zero H 0 ((ConcreteCategory.bijective_of_isIso e.hom).1
      (h0.trans (map_zero e.hom.hom).symm))
  have hdiff : z₁ - z₂ = (a / b) • euclidLocalClass H 0 := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    rw [map_smul]
    change a = (a / b) * b
    exact (div_mul_cancel₀ a hb).symm
  have hpair : (TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularKronecker ℚ
      (Module.finrank ℝ H) (thomClass H) (z₁ - z₂) = 0 := by
    rw [map_sub, h, sub_self]
  rw [hdiff, map_smul] at hpair
  change (a / b) * ((TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularKronecker ℚ
    (Module.finrank ℝ H) (thomClass H) (euclidLocalClass H 0) : ℚ) = 0 at hpair
  rw [singularKronecker_thomClass_euclidLocalClass, mul_one] at hpair
  rw [hpair, zero_smul] at hdiff
  exact sub_eq_zero.1 hdiff

/-- **Euclidean half-cap formula**: for any `ε > 0` and any compact `K_H ⊆ H`, capping the product
fundamental class `euclidFundClass (closedBall 0 ε ×ˢ K_H)` with `fst^* (thomClassBall F hε)` and
projecting along `snd` recovers `thomProdConst F H • euclidFundClass K_H`. -/
private lemma snd_relHalfCap_thomClassBall_euclidFundClass {ε : ℝ} (hε : 0 < ε)
    (K_H : Compacts (TopCat.of H)) :
    let r := Module.finrank ℝ F
    let d := Module.finrank ℝ H
    let n := Module.finrank ℝ (F × H)
    let U_F : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
      fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ
    let U_H : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
      snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ
    have hUF : IsOpen U_F := Metric.isClosed_closedBall.isOpen_compl.preimage
      (fst (TopCat.of F) (TopCat.of H)).hom.continuous
    have hUH : IsOpen U_H := K_H.isCompact.isClosed.isOpen_compl.preimage
      (snd (TopCat.of F) (TopCat.of H)).hom.continuous
    let θ := TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
      r (thomClassBall F hε)
    let fK := TopPair.ofSubsetMap (prodToTensor F H)
      (mapsTo_prodToTensor_compl_prod (Metric.closedBall (0 : F) ε) (K_H : Set H))
    let μ := TopPair.singularHomologyMap fK ratMod n
      (euclidFundClass ((isCompact_closedBall (0 : F) ε).prod K_H.isCompact))
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
        ratMod d (relHalfCap hUF hUH r d n Module.finrank_prod.symm θ μ) =
      thomProdConst F H • euclidFundClass K_H.isCompact := by
  -- Step A: prove the formula first for a closed ball `D = closedBall 0 R` (`R > 0`).
  have hBall : ∀ (R : ℝ) (hR : 0 < R),
      let r := Module.finrank ℝ F
      let d := Module.finrank ℝ H
      let n := Module.finrank ℝ (F × H)
      let U_F : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
        fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ
      let U_D : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : H) R)ᶜ
      have hUF : IsOpen U_F := Metric.isClosed_closedBall.isOpen_compl.preimage
        (fst (TopCat.of F) (TopCat.of H)).hom.continuous
      have hUD : IsOpen U_D := Metric.isClosed_closedBall.isOpen_compl.preimage
        (snd (TopCat.of F) (TopCat.of H)).hom.continuous
      let θ := TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
        r (thomClassBall F hε)
      let fD := TopPair.ofSubsetMap (prodToTensor F H)
        (mapsTo_prodToTensor_compl_prod (Metric.closedBall (0 : F) ε) (Metric.closedBall (0 : H) R))
      let μ := TopPair.singularHomologyMap fD ratMod n
        (euclidFundClass ((isCompact_closedBall (0 : F) ε).prod (isCompact_closedBall (0 : H) R)))
      TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          ratMod d (relHalfCap hUF hUD r d n Module.finrank_prod.symm θ μ) =
        thomProdConst F H • euclidFundClass (isCompact_closedBall (0 : H) R) := by
    intro R hR r d n U_F U_D hUF hUD θ fD μ
    have h0D : (0 : H) ∈ Metric.closedBall (0 : H) R := Metric.mem_closedBall_self hR.le
    let resH := TopPair.ofSubsetMap (𝟙 (TopCat.of H))
      (B := (Metric.closedBall (0 : H) R)ᶜ) (B' := ({(0 : H)}ᶜ : Set (TopCat.of H)))
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h0D))
    have : IsIso (TopPair.singularHomologyMap resH ratMod d) :=
      TauCeti.isIso_singularHomologyMap_compl_of_starConvex ratMod
        ((convex_closedBall (0 : H) R).starConvex h0D) h0D Metric.isBounded_closedBall d
    apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap resH ratMod d)).1
    -- Restrict the RHS to `{0}`.
    have hrhs_res : TopPair.singularHomologyMap resH ratMod d
        (thomProdConst F H • euclidFundClass (isCompact_closedBall (0 : H) R)) =
        thomProdConst F H • euclidLocalClass H 0 := by
      rw [map_smul]
      congr 1
      have h1 := localHomologyRestriction_euclidFundClass (isCompact_closedBall (0 : H) R) h0D
      rw [TauCeti.localHomologyRestriction_def] at h1
      exact h1
    rw [hrhs_res]
    -- Restrict the LHS to `(F, {0}ᶜ)` and `(H, {0}ᶜ)` via `relHalfCap_naturality`.
    let U_F0 : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
      fst (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : F)}ᶜ : Set (TopCat.of F))
    let U_H0 : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
      snd (TopCat.of F) (TopCat.of H) ⁻¹' ({(0 : H)}ᶜ : Set (TopCat.of H))
    have hUF0 : IsOpen U_F0 := isOpen_compl_singleton.preimage
      (fst (TopCat.of F) (TopCat.of H)).hom.continuous
    have hUH0 : IsOpen U_H0 := isOpen_compl_singleton.preimage
      (snd (TopCat.of F) (TopCat.of H)).hom.continuous
    have h0F : (0 : F) ∈ Metric.closedBall (0 : F) ε := Metric.mem_closedBall_self hε.le
    have hmapsF : Set.MapsTo (𝟙 (TopCat.of F ⊗ TopCat.of H)) U_F U_F0 :=
      mapsTo_id_of_subset (Set.preimage_mono
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h0F)))
    have hmapsH : Set.MapsTo (𝟙 (TopCat.of F ⊗ TopCat.of H)) U_D U_H0 :=
      mapsTo_id_of_subset (Set.preimage_mono
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h0D)))
    let θ0 := TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
      r (thomClass F)
    have hθ_pull : TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H)) hmapsF) r θ0 = θ := by
      dsimp only [θ, θ0]
      rw [thomClassBall_def, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
      refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ r (thomClass F)) ?_
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    have hmaps0 : Set.MapsTo (prodToTensor F H)
        ({(0 : F × H)}ᶜ : Set (TopCat.of (F × H))) (U_F0 ∪ U_H0) := by
      rintro ⟨v, x⟩ hne
      change (v, x) ≠ (0, 0) at hne
      change v ≠ 0 ∨ x ≠ 0
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    let f0 := TopPair.ofSubsetMap (prodToTensor F H) hmaps0
    let μ0 := TopPair.singularHomologyMap f0 ratMod n (euclidLocalClass (F × H) 0)
    have hμ_push : TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H)) (hmapsF.union_union hmapsH))
        ratMod n μ = μ0 := by
      dsimp only [μ, μ0]
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
      have h0FH : (0 : F × H) ∈ Metric.closedBall (0 : F) ε ×ˢ Metric.closedBall (0 : H) R :=
        ⟨h0F, h0D⟩
      have h1 := localHomologyRestriction_euclidFundClass
        ((isCompact_closedBall (0 : F) ε).prod (isCompact_closedBall (0 : H) R)) h0FH
      rw [TauCeti.localHomologyRestriction_def] at h1
      have hfac : fD ≫
          TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H)) (hmapsF.union_union hmapsH) =
          TopPair.ofSubsetMap (𝟙 (TopCat.of (F × H)))
            (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h0FH)) ≫ f0 :=
        TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.id_comp, Category.comp_id])
      rw [hfac, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
      exact congrArg (TopPair.singularHomologyMap f0 ratMod n) h1
    have hnat := ConcreteCategory.congr_hom
      (relHalfCap_naturality hUF hUD hUF0 hUH0 (𝟙 (TopCat.of F ⊗ TopCat.of H)) hmapsF hmapsH
        r d n Module.finrank_prod.symm θ0) μ
    rw [hθ_pull] at hnat
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hμ_push] at hnat
    have hsnd_comm : TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _)
        ≫ resH =
        TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H)) hmapsH ≫
          TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _) :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.comp_id, Category.id_comp])
    have hlhs_res : TopPair.singularHomologyMap resH ratMod d
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          ratMod d (relHalfCap hUF hUD r d n Module.finrank_prod.symm θ μ)) =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          ratMod d (relHalfCap hUF0 hUH0 r d n Module.finrank_prod.symm θ0 μ0) := by
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hsnd_comm,
        TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, hnat]
    rw [hlhs_res]
    -- Compare in the 1-dimensional local homology `H_d(H, {0}ᶜ)` by pairing with `thomClass H`.
    apply eq_of_singularKronecker_thomClass_eq
    have hrhs_k : (TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularKronecker ℚ d
        (thomClass H) (thomProdConst F H • euclidLocalClass H 0) = thomProdConst F H := by
      rw [map_smul]
      change thomProdConst F H *
        ((TopPair.ofSubset ({(0 : H)}ᶜ : Set (TopCat.of H))).singularKronecker ℚ d
          (thomClass H) (euclidLocalClass H 0) : ℚ) = thomProdConst F H
      rw [singularKronecker_thomClass_euclidLocalClass, mul_one]
    rw [hrhs_k]
    have hk1 := ConcreteCategory.congr_hom
      (TopPair.singularKronecker_naturality (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
        d (thomClass H))
      (relHalfCap hUF0 hUH0 r d n Module.finrank_prod.symm θ0 μ0)
    simp only [ConcreteCategory.comp_apply] at hk1
    rw [← hk1]
    have hk2 := ConcreteCategory.congr_hom
      (relHalfCap_comp_singularKronecker hUF0 hUH0 r d n Module.finrank_prod.symm θ0
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          d (thomClass H))) μ0
    simp only [ConcreteCategory.comp_apply] at hk2
    rw [hk2, ← relProdCross_apply (hA := isClosed_singleton.isOpen_compl)
      (hB := isClosed_singleton.isOpen_compl)]
    have hk3 := singularKronecker_relProdCross_thomClass F H hmaps0
    dsimp only at hk3
    exact hk3
  -- Step B: enclose arbitrary compact `K_H` inside a closed ball `D = closedBall 0 R` (`R > 0`).
  intro r d n U_F U_H hUF hUH θ fK μ
  obtain ⟨R₀, hR₀⟩ := K_H.isCompact.isBounded.subset_closedBall (0 : H)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKD : (K_H : Set H) ⊆ Metric.closedBall (0 : H) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let U_D : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
    snd (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : H) R)ᶜ
  have hUD : IsOpen U_D := Metric.isClosed_closedBall.isOpen_compl.preimage
    (snd (TopCat.of F) (TopCat.of H)).hom.continuous
  let fD := TopPair.ofSubsetMap (prodToTensor F H)
    (mapsTo_prodToTensor_compl_prod (Metric.closedBall (0 : F) ε) (Metric.closedBall (0 : H) R))
  let μD := TopPair.singularHomologyMap fD ratMod n
    (euclidFundClass ((isCompact_closedBall (0 : F) ε).prod (isCompact_closedBall (0 : H) R)))
  let resDK := TopPair.ofSubsetMap (𝟙 (TopCat.of H))
    (mapsTo_id_of_subset (Set.compl_subset_compl.2 hKD))
  have hmapsD : Set.MapsTo (𝟙 (TopCat.of F ⊗ TopCat.of H)) U_D U_H :=
    mapsTo_id_of_subset (Set.preimage_mono (Set.compl_subset_compl.2 hKD))
  have hnat := ConcreteCategory.congr_hom
    (relHalfCap_naturality hUF hUD hUF hUH (𝟙 (TopCat.of F ⊗ TopCat.of H))
      (mapsTo_id_of_subset Set.Subset.rfl) hmapsD r d n Module.finrank_prod.symm θ) μD
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ModuleCat.id_apply] at hnat
  simp only [ConcreteCategory.comp_apply] at hnat
  have hμ_res : TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H))
        ((mapsTo_id_of_subset Set.Subset.rfl).union_union hmapsD)) ratMod n μD = μ := by
    dsimp only [μ, μD]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have hprod_sub : Metric.closedBall (0 : F) ε ×ˢ (K_H : Set H) ⊆
        Metric.closedBall (0 : F) ε ×ˢ Metric.closedBall (0 : H) R :=
      Set.prod_mono_right hKD
    have h1 := localHomologyRestriction_euclidFundClass_subset
      ((isCompact_closedBall (0 : F) ε).prod K_H.isCompact)
      ((isCompact_closedBall (0 : F) ε).prod (isCompact_closedBall (0 : H) R)) hprod_sub
    rw [TauCeti.localHomologyRestriction_def] at h1
    have hfac : fD ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H))
          ((mapsTo_id_of_subset Set.Subset.rfl).union_union hmapsD) =
        TopPair.ofSubsetMap (𝟙 (TopCat.of (F × H)))
          (mapsTo_id_of_subset (Set.compl_subset_compl.2 hprod_sub)) ≫ fK :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.id_comp, Category.comp_id])
    rw [hfac, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
    exact congrArg (TopPair.singularHomologyMap fK ratMod n) h1
  rw [hμ_res] at hnat
  have hsnd_comm : TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H)) hmapsD ≫
      TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _) =
      TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _) ≫ resDK :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.id_comp, Category.comp_id])
  calc TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
        ratMod d (relHalfCap hUF hUH r d n Module.finrank_prod.symm θ μ)
      = TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          ratMod d (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of F ⊗ TopCat.of H)) hmapsD) ratMod d
            (relHalfCap hUF hUD r d n Module.finrank_prod.symm θ μD)) :=
        congrArg _ hnat.symm
    _ = TopPair.singularHomologyMap resDK ratMod d
          (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
            ratMod d (relHalfCap hUF hUD r d n Module.finrank_prod.symm θ μD)) := by
        rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hsnd_comm,
          TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
    _ = TopPair.singularHomologyMap resDK ratMod d
          (thomProdConst F H • euclidFundClass (isCompact_closedBall (0 : H) R)) :=
        congrArg _ (hBall R hR)
    _ = thomProdConst F H • euclidFundClass K_H.isCompact := by
        rw [map_smul]
        congr 1
        have h1 := localHomologyRestriction_euclidFundClass_subset K_H.isCompact
          (isCompact_closedBall (0 : H) R) hKD
        rw [TauCeti.localHomologyRestriction_def] at h1
        exact h1

end HalfCapFundamentalClass

/-! ### Open Duality Compatibility and Homology Transfer -/

section OpenDualityCompatibility

variable {F H : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Projection `(v, x) ↦ x` from a tube `W = ball 0 (2 * ε) ×ˢ U_H` onto its zero-slice. -/
private def tubeProj {ε : ℝ} (hε : 0 < ε) (U_H : Set H) :
    TopCat.of ↥(Metric.ball (0 : F) (2 * ε) ×ˢ U_H) ⟶
      TopCat.of ↥(sliceSet (Metric.ball (0 : F) (2 * ε) ×ˢ U_H)) :=
  TopCat.ofHom ⟨fun z ↦ ⟨z.1.2, Metric.mem_ball_self (by linarith), z.2.2⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

/-- On a tube `W = ball 0 (2 * ε) ×ˢ U_H`, capping `openFundClass K_W_prod` with `θ_W` and
projecting along `tubeProj` yields `thomProdConst F H • openFundClass K_W`. -/
private lemma tube_relHalfCap_openFundClass {ε : ℝ} (hε : 0 < ε) {U_H : Set H} (hUH : IsOpen U_H)
    (K_W : Compacts (TopCat.of ↥(sliceSet (Metric.ball (0 : F) (2 * ε) ×ˢ U_H)))) :
    let W : Set (F × H) := Metric.ball (0 : F) (2 * ε) ×ˢ U_H
    have hW : IsOpen W := Metric.isOpen_ball.prod hUH
    let hjW := isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hW
    let hjW₀ := isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hW)
    have hsubKW : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K_W : Set H) ⊆ W := by
      rintro ⟨v, x⟩ ⟨hv, ⟨⟨x', hx'⟩, _, rfl⟩⟩
      exact ⟨Metric.closedBall_subset_ball (by linarith) hv, hx'.2⟩
    let pr₂W := tubeProj (F := F) hε U_H
    let K_W_prod := ballProdCompact K_W hsubKW
    let U_F_W : Set (TopCat.of ↥W) :=
      (subProd W ≫ fst (TopCat.of F) (TopCat.of H)) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ
    let U_H_W : Set (TopCat.of ↥W) := pr₂W ⁻¹' (K_W : Set (TopCat.of ↥(sliceSet W)))ᶜ
    have hUFW : IsOpen U_F_W := Metric.isClosed_closedBall.isOpen_compl.preimage
      (subProd W ≫ fst (TopCat.of F) (TopCat.of H)).hom.continuous
    have hUHW : IsOpen U_H_W := K_W.isCompact.isClosed.isOpen_compl.preimage pr₂W.hom.continuous
    have hUnionEq : (K_W_prod : Set (TopCat.of ↥W))ᶜ = U_F_W ∪ U_H_W := by
      ext ⟨⟨v, x⟩, hvx⟩
      change ¬ (v ∈ Metric.closedBall (0 : F) ε ∧ x ∈ (sliceCompact K_W : Set H)) ↔
        v ∉ Metric.closedBall (0 : F) ε ∨
          (⟨x, Metric.mem_ball_self (by linarith), hvx.2⟩ : ↥(sliceSet W)) ∉
            (K_W : Set ↥(sliceSet W))
      have hm : x ∈ (sliceCompact K_W : Set H) ↔
          (⟨x, Metric.mem_ball_self (by linarith), hvx.2⟩ : ↥(sliceSet W)) ∈
            (K_W : Set ↥(sliceSet W)) := by
        simp only [sliceCompact, Compacts.coe_map, Set.mem_image]
        exact ⟨fun ⟨⟨x', _⟩, hmem, hEq⟩ ↦ by cases (hEq : x' = x); exact hmem,
          fun hmem ↦ ⟨⟨x, Metric.mem_ball_self (by linarith), hvx.2⟩, hmem, rfl⟩⟩
      rw [hm]
      tauto
    let eU := pairIsoOfEq (Y := TopCat.of ↥W) hUnionEq
    let θ_W := TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (subProd W ≫ fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
      (Module.finrank ℝ F) (thomClassBall F hε)
    let μ_W := TopPair.singularHomologyMap eU.hom ratMod (Module.finrank ℝ (F × H))
      (openFundClass hjW K_W_prod)
    TopPair.singularHomologyMap (TopPair.ofSubsetMap pr₂W (Set.mapsTo_preimage _ _)) ratMod
        (Module.finrank ℝ H)
        (relHalfCap hUFW hUHW (Module.finrank ℝ F) (Module.finrank ℝ H)
          (Module.finrank ℝ (F × H)) Module.finrank_prod.symm θ_W μ_W) =
      thomProdConst F H • openFundClass hjW₀ K_W := by
  intro W hW hjW hjW₀ hsubKW pr₂W K_W_prod U_F_W U_H_W hUFW hUHW hUnionEq eU θ_W μ_W
  let r := Module.finrank ℝ F
  let d := Module.finrank ℝ H
  let n := Module.finrank ℝ (F × H)
  have hrdn : r + d = n := Module.finrank_prod.symm
  have hmapsF_W : Set.MapsTo (subProd W) U_F_W
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ) :=
    Set.mapsTo_preimage _ _
  have hmapsH_W : Set.MapsTo (subProd W) U_H_W
      (snd (TopCat.of F) (TopCat.of H) ⁻¹' (sliceCompact K_W : Set H)ᶜ) := by
    rintro ⟨⟨v, x⟩, hvx⟩ hnot hx
    rcases hx with ⟨⟨x', _⟩, hmem, hEq⟩
    cases (hEq : x' = x)
    exact hnot hmem
  apply (ConcreteCategory.bijective_of_isIso (openLocalHomologyIso hjW₀ K_W d).hom).1
  rw [map_smul, openLocalHomologyIso_hom, openFundClass_map_eq]
  have hpr_sub : TopPair.ofSubsetMap pr₂W (Set.mapsTo_preimage _ _) ≫
      TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet W)))
        (TopCat.mapsTo_compl_compacts_map hjW₀.injective K_W) =
      TopPair.ofSubsetMap (subProd W) hmapsH_W ≫
        TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by ext ⟨⟨v, x⟩, _⟩; rfl)
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hpr_sub,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
  let U_F : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
    fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ
  let U_H' : Set ↥(TopCat.of F ⊗ TopCat.of H) :=
    snd (TopCat.of F) (TopCat.of H) ⁻¹' (sliceCompact K_W : Set H)ᶜ
  have hUF : IsOpen U_F := Metric.isClosed_closedBall.isOpen_compl.preimage
    (fst (TopCat.of F) (TopCat.of H)).hom.continuous
  have hUH' : IsOpen U_H' := (sliceCompact K_W).isCompact.isClosed.isOpen_compl.preimage
    (snd (TopCat.of F) (TopCat.of H)).hom.continuous
  let θ := TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
    r (thomClassBall F hε)
  have hθ_pull : TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (subProd W) hmapsF_W) r θ = θ_W := by
    dsimp only [θ, θ_W]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ r (thomClassBall F hε)) ?_
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have hnat := ConcreteCategory.congr_hom
    (relHalfCap_naturality hUFW hUHW hUF hUH' (subProd W) hmapsF_W hmapsH_W r d n hrdn θ) μ_W
  rw [hθ_pull] at hnat
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [hnat]
  let fK := TopPair.ofSubsetMap (prodToTensor F H)
    (mapsTo_prodToTensor_compl_prod (Metric.closedBall (0 : F) ε) (sliceCompact K_W : Set H))
  have hμ_push : TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (subProd W) (hmapsF_W.union_union hmapsH_W)) ratMod n μ_W =
      TopPair.singularHomologyMap fK ratMod n
        (euclidFundClass ((isCompact_closedBall (0 : F) ε).prod
          (sliceCompact K_W).isCompact)) := by
    dsimp only [μ_W]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    have himg : ((K_W_prod.map (TopCat.ofHom (ContinuousMap.subtypeVal W))
        (TopCat.ofHom (ContinuousMap.subtypeVal W)).hom.continuous :
          Compacts (TopCat.of (F × H))) : Set (F × H)) =
        Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K_W : Set H) := by
      ext ⟨v, x⟩
      simp only [Compacts.coe_map, Set.mem_image, K_W_prod, ballProdCompact, Compacts.coe_mk,
        Set.mem_preimage]
      exact ⟨fun ⟨⟨p, _⟩, hp, hEq⟩ ↦ hEq ▸ hp, fun hp ↦ ⟨⟨(v, x), hsubKW hp⟩, hp, rfl⟩⟩
    have hfac : eU.hom ≫ TopPair.ofSubsetMap (subProd W) (hmapsF_W.union_union hmapsH_W) =
        TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal W))
          (TopCat.mapsTo_compl_compacts_map hjW.injective K_W_prod) ≫
          TopPair.ofSubsetMap (𝟙 (TopCat.of (F × H)))
            (mapsTo_id_of_subset (Set.compl_subset_compl.2 himg.superset)) ≫ fK := by
      rw [TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          ((mapsTo_prodToTensor_compl_prod _ _).comp
            (mapsTo_id_of_subset (Set.compl_subset_compl.2 himg.superset)))
          (Category.id_comp _)]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by
        rw [Category.id_comp]
        ext x <;> rfl)
    have hres := localHomologyRestriction_euclidFundClass_subset
      ((isCompact_closedBall (0 : F) ε).prod (sliceCompact K_W).isCompact)
      (K_W_prod.map (TopCat.ofHom (ContinuousMap.subtypeVal W))
        (TopCat.ofHom (ContinuousMap.subtypeVal W)).hom.continuous).isCompact himg.superset
    rw [TauCeti.localHomologyRestriction_def] at hres
    rw [hfac, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, openFundClass_map_eq, hres]
  rw [hμ_push]
  exact snd_relHalfCap_thomClassBall_euclidFundClass F H hε (sliceCompact K_W)

/-- Tube case of `slicePushforward_comp_openDualityMap` for `W = ball 0 (2 * ε) ×ˢ U_H` and a
compact `K_W ⊆ sliceSet W`. -/
private lemma tube_slicePushforward_comp_openDualityMap {ε : ℝ} (hε : 0 < ε)
    {U_H : Set H} (hUH : IsOpen U_H) (p q : ℕ) (hpq : p + q = Module.finrank ℝ H)
    (K_W : Compacts (TopCat.of ↥(sliceSet (Metric.ball (0 : F) (2 * ε) ×ˢ U_H)))) :
    let W : Set (F × H) := Metric.ball (0 : F) (2 * ε) ×ˢ U_H
    have hW : IsOpen W := Metric.isOpen_ball.prod hUH
    TopCat.compactSupportCohomologyι p K_W ≫ slicePushforward hW p ≫
        openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hW)
          (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega) =
      thomProdConst F H •
        (TopCat.compactSupportCohomologyι p K_W ≫
          openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hW))
            p q hpq ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl W)) := by
  intro W hW
  have hW₀ : IsOpen (sliceSet W) := isOpen_sliceSet hW
  let hjW := isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hW
  let hjW₀ := isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hW₀
  have hsubKW : Metric.closedBall (0 : F) ε ×ˢ (sliceCompact K_W : Set H) ⊆ W := by
    rintro ⟨v, x⟩ ⟨hv, ⟨⟨x', hx'⟩, _, rfl⟩⟩
    exact ⟨Metric.closedBall_subset_ball (by linarith) hv, hx'.2⟩
  -- Build the homotopy equivalence `eW : sliceSet W ≃ₕ W` with inverse `pr₂W : (v, x) ↦ x`.
  let pr₂W := tubeProj (F := F) hε U_H
  let eW : ContinuousMap.HomotopyEquiv ↥(sliceSet W) ↥W :=
    { toFun := (sliceIncl W).hom
      invFun := pr₂W.hom
      left_inv := ContinuousMap.Homotopic.refl _
      right_inv := ⟨{
        toFun := fun tz ↦
          ⟨((tz.1 : ℝ) • tz.2.1.1, tz.2.1.2), by
            refine ⟨?_, tz.2.2.2⟩
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg tz.1.2.1]
            calc (tz.1 : ℝ) * ‖tz.2.1.1‖ ≤ 1 * ‖tz.2.1.1‖ :=
                  mul_le_mul_of_nonneg_right tz.1.2.2 (norm_nonneg _)
              _ = ‖tz.2.1.1‖ := one_mul _
              _ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using tz.2.2.1⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact (continuous_subtype_val.comp continuous_fst).smul
              (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
          · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
        map_zero_left := fun z ↦ by
          apply Subtype.ext
          change ((0 : ℝ) • z.1.1, z.1.2) = (0, z.1.2)
          rw [zero_smul]
        map_one_left := fun z ↦ by
          apply Subtype.ext
          change ((1 : ℝ) • z.1.1, z.1.2) = z.1
          rw [one_smul] }⟩ }
  have hpr₂_eq : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map pr₂W =
      (eW.singularHomologyIso ratMod q).inv := by
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_inv]
    rfl
  have hpr₂_iso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map pr₂W) := by
    rw [hpr₂_eq]
    infer_instance
  have hpr₂_left :
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl W) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map pr₂W = 𝟙 _ := by
    have h1 : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl W) =
        (eW.singularHomologyIso ratMod q).hom := by
      rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
      rfl
    rw [h1, hpr₂_eq, Iso.hom_inv_id]
  -- Postcompose with `(pr₂W)_*` (an iso) and precompose with the excision iso `eKW`.
  apply (cancel_mono (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map pr₂W)).1
  let eKW := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod hjW₀ K_W p
  apply (cancel_epi eKW.hom).1
  have hlhs_step : eKW.hom ≫ TopCat.compactSupportCohomologyι p K_W ≫ slicePushforward hW p ≫
      openDualityMap hjW (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega) =
      ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
        Metric.isClosed_closedBall.isOpen_compl
        (sliceCompact K_W).isCompact.isClosed.isOpen_compl
        (Module.finrank ℝ F) p (Module.finrank ℝ F + p) rfl (thomClassBall F hε)) ≫
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (subProd W) (mapsTo_subProd_ballProdCompact K_W hsubKW))
        (Module.finrank ℝ F + p) ≫
      openDualityComp hjW (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega)
        (ballProdCompact K_W hsubKW) := by
    rw [← Category.assoc (TopCat.compactSupportCohomologyι p K_W),
      compactSupportCohomologyι_slicePushforward_eq hW p K_W hε hsubKW,
      ← Category.assoc eKW.hom, eK_hom_comp_slicePushforwardComp hW p K_W hε hsubKW,
      Category.assoc, Category.assoc, compactSupportCohomologyι_openDualityMap]
  have hrhs_step : eKW.hom ≫
      (thomProdConst F H •
        (TopCat.compactSupportCohomologyι p K_W ≫ openDualityMap hjW₀ p q hpq ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl W))) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map pr₂W =
      thomProdConst F H • (eKW.hom ≫ openDualityComp hjW₀ p q hpq K_W) := by
    rw [Linear.smul_comp, Linear.comp_smul]
    simp only [Category.assoc]
    rw [hpr₂_left, Category.comp_id, compactSupportCohomologyι_openDualityMap]
  rw [← Category.assoc eKW.hom _ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map
      pr₂W),
    hlhs_step, hrhs_step]
  -- Evaluate both sides on `β ∈ H^p(H, (sliceCompact K_W)ᶜ)`.
  let r := Module.finrank ℝ F
  let d := Module.finrank ℝ H
  let n := Module.finrank ℝ (F × H)
  have hrdn : r + d = n := Module.finrank_prod.symm
  have hrpq : (r + p) + q = n := by omega
  let K_W_prod := ballProdCompact K_W hsubKW
  let U_F_W : Set (TopCat.of ↥W) :=
    (subProd W ≫ fst (TopCat.of F) (TopCat.of H)) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ
  let U_H_W : Set (TopCat.of ↥W) := pr₂W ⁻¹' (K_W : Set (TopCat.of ↥(sliceSet W)))ᶜ
  have hUFW : IsOpen U_F_W := Metric.isClosed_closedBall.isOpen_compl.preimage
    (subProd W ≫ fst (TopCat.of F) (TopCat.of H)).hom.continuous
  have hUHW : IsOpen U_H_W := K_W.isCompact.isClosed.isOpen_compl.preimage pr₂W.hom.continuous
  have hUnionEq : (K_W_prod : Set (TopCat.of ↥W))ᶜ = U_F_W ∪ U_H_W := by
    ext ⟨⟨v, x⟩, hvx⟩
    change ¬ (v ∈ Metric.closedBall (0 : F) ε ∧ x ∈ (sliceCompact K_W : Set H)) ↔
      v ∉ Metric.closedBall (0 : F) ε ∨
        (⟨x, Metric.mem_ball_self (by linarith), hvx.2⟩ : ↥(sliceSet W)) ∉
          (K_W : Set ↥(sliceSet W))
    have hm : x ∈ (sliceCompact K_W : Set H) ↔
        (⟨x, Metric.mem_ball_self (by linarith), hvx.2⟩ : ↥(sliceSet W)) ∈
          (K_W : Set ↥(sliceSet W)) := by
      simp only [sliceCompact, Compacts.coe_map, Set.mem_image]
      exact ⟨fun ⟨⟨x', _⟩, hmem, hEq⟩ ↦ by cases (hEq : x' = x); exact hmem,
        fun hmem ↦ ⟨⟨x, Metric.mem_ball_self (by linarith), hvx.2⟩, hmem, rfl⟩⟩
    rw [hm]
    tauto
  let eU := pairIsoOfEq (Y := TopCat.of ↥W) hUnionEq
  let θ_W := TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (subProd W ≫ fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
    r (thomClassBall F hε)
  let μ_W := TopPair.singularHomologyMap eU.hom ratMod n (openFundClass hjW K_W_prod)
  have hmapsF_W : Set.MapsTo (subProd W) U_F_W
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ) :=
    Set.mapsTo_preimage _ _
  have hmapsH_W : Set.MapsTo (subProd W) U_H_W
      (snd (TopCat.of F) (TopCat.of H) ⁻¹' (sliceCompact K_W : Set H)ᶜ) := by
    rintro ⟨⟨v, x⟩, hvx⟩ hnot hx
    rcases hx with ⟨⟨x', _⟩, hmem, hEq⟩
    cases (hEq : x' = x)
    exact hnot hmem
  have hcap_hom := tube_relHalfCap_openFundClass hε hUH K_W
  dsimp only at hcap_hom
  -- Assemble the cap-product computation on any `β ∈ H^p(H, (sliceCompact K_W)ᶜ)`.
  ext β
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_smul, LinearMap.smul_apply]
  let α_W₀ := eKW.hom β
  let α_W := TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap pr₂W (Set.mapsTo_preimage _ _)) p α_W₀
  let uW := TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (subProd W) (mapsTo_subProd_ballProdCompact K_W hsubKW)) (r + p)
    (relProdCross (TopCat.of F) (TopCat.of H)
      Metric.isClosed_closedBall.isOpen_compl
      (sliceCompact K_W).isCompact.isClosed.isOpen_compl
      r p (r + p) rfl (thomClassBall F hε) β)
  -- Express `eU.inv^* uW` as the relative cup product `θ_W ⌣ α_W`.
  have hcup_eq : TopPair.singularCohomologyMap eU.inv (r + p) uW =
      TopCat.singularRelativeCup ℚ (λ_ ratMod).inv (λ_ ratMod).hom U_F_W U_H_W
        (hUFW.preimage continuous_subtype_val) (hUHW.preimage continuous_subtype_val)
        r p (r + p) rfl θ_W α_W := by
    dsimp only [uW]
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
    have hcomp_eq : eU.inv ≫
        TopPair.ofSubsetMap (subProd W) (mapsTo_subProd_ballProdCompact K_W hsubKW) =
        TopPair.ofSubsetMap (subProd W) (hmapsF_W.union_union hmapsH_W) :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)
    have hθ_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (subProd W) hmapsF_W) r
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (fst (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          r (thomClassBall F hε)) = θ_W := by
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp]
      refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ r (thomClassBall F hε)) ?_
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
    have hα_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (subProd W) hmapsH_W) p
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of H)) (Set.mapsTo_preimage _ _))
          p β) = α_W := by
      dsimp only [α_W, α_W₀, eKW]
      rw [TopCat.singularCohomologyComplCompactsMapIso_hom, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        ← TopPair.singularCohomologyMap_comp]
      refine congrArg (fun φ ↦ TopPair.singularCohomologyMap φ p β) ?_
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by ext ⟨⟨v, x⟩, _⟩; rfl)
    rw [hcomp_eq, relProdCross_apply,
      ← TopCat.singularRelativeCup_naturality (k := ℚ) (hfU := hmapsF_W) (hfV := hmapsH_W),
      hθ_eq, hα_eq]
  -- Shift the cap product from `(W, K_W_prodᶜ)` to `(W, U_F_W ∪ U_H_W)`.
  have hcap_eU := ConcreteCategory.congr_hom
    (TopPair.singularCap_naturality eU.hom ℚ (λ_ ratMod).inv (λ_ ratMod).hom (r + p) q n hrpq
      (TopPair.singularCohomologyMap eU.inv (r + p) uW)) (openFundClass hjW K_W_prod)
  simp only [ConcreteCategory.comp_apply] at hcap_eU
  have heU_fst : ∀ z, (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map
      (TopPair.Hom.fst eU.hom)) z = z := fun z ↦ by
    have h1 : TopPair.Hom.fst eU.hom = 𝟙 (TopCat.of ↥W) := by
      dsimp only [eU, pairIsoOfEq]
      exact TopPair.ofSubsetMap_fst _ _
    have h2 := (congrArg (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map)
      h1).trans (CategoryTheory.Functor.map_id _ _)
    exact (ConcreteCategory.congr_hom h2 z).trans rfl
  have huW_id : TopPair.singularCohomologyMap eU.hom (r + p)
      (TopPair.singularCohomologyMap eU.inv (r + p) uW) = uW := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp, eU.hom_inv_id,
      TopPair.singularCohomologyMap_id, ModuleCat.id_apply]
  rw [heU_fst, huW_id] at hcap_eU
  -- Apply relative cap-cup associativity and naturality of `singularCap` under `pr₂W`.
  have hassoc := ConcreteCategory.congr_hom
    (relHalfCap_comp_singularCap hUFW hUHW hrdn hpq θ_W α_W) μ_W
  simp only [ConcreteCategory.comp_apply] at hassoc
  have hcap_pr₂ := ConcreteCategory.congr_hom
    (TopPair.singularCap_naturality (TopPair.ofSubsetMap pr₂W (Set.mapsTo_preimage _ _))
      ℚ (λ_ ratMod).inv (λ_ ratMod).hom p q d hpq α_W₀)
    (relHalfCap hUFW hUHW r d n hrdn θ_W μ_W)
  simp only [ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst] at hcap_pr₂
  rw [openDualityComp_apply, openDualityComp_apply]
  have h1 : (TopPair.ofSubset (K_W_prod : Set (TopCat.of ↥W))ᶜ).singularCap ℚ (λ_ ratMod).inv
        (λ_ ratMod).hom (r + p) q n hrpq uW (openFundClass hjW K_W_prod) =
      (TopPair.ofSubset U_H_W).singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom p q d hpq α_W
        (relHalfCap hUFW hUHW r d n hrdn θ_W μ_W) :=
    hcap_eU.trans <|
      (congrArg (fun a ↦ (TopPair.ofSubset (U_F_W ∪ U_H_W)).singularCap ℚ (λ_ ratMod).inv
        (λ_ ratMod).hom (r + p) q n hrpq a μ_W) hcup_eq).trans hassoc.symm
  have h2 := (congrArg (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map pr₂W)
      h1).trans hcap_pr₂
  exact h2.trans ((congrArg ((TopPair.ofSubset (K_W : Set (TopCat.of ↥(sliceSet W)))ᶜ).singularCap
      ℚ (λ_ ratMod).inv (λ_ ratMod).hom p q d hpq α_W₀) hcap_hom).trans (map_smul _ _ _))

/-- **Compatibility of `slicePushforward` with open Poincaré duality**: for any open `S ⊆ F × H`
and complementary degrees `p + q = dim H`,
`slicePushforward hS p ≫ openDualityMap_S = thomProdConst F H • (openDualityMap_S₀ ≫ i_*)`. -/
theorem slicePushforward_comp_openDualityMap {S : Set (F × H)} (hS : IsOpen S)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ H) :
    slicePushforward hS p ≫
        openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS)
          (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega) =
      thomProdConst F H •
        (openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS))
            p q hpq ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have hS₀ : IsOpen (sliceSet S) := isOpen_sliceSet hS
  have : T2Space (TopCat.of ↥(sliceSet S)) :=
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀).isEmbedding.t2Space
  have : T2Space (TopCat.of ↥S) :=
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS).isEmbedding.t2Space
  let hjS := isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS
  let hjS₀ := isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  obtain ⟨ε, U_H, hε, hUH, hKUH, hWsub⟩ := exists_tube_of_compacts hS K
  let W : Set (F × H) := Metric.ball (0 : F) (2 * ε) ×ˢ U_H
  have hW : IsOpen W := Metric.isOpen_ball.prod hUH
  have hW₀ : IsOpen (sliceSet W) := isOpen_sliceSet hW
  have hWsub₀ : sliceSet W ⊆ sliceSet S := fun _ hx ↦ hWsub hx
  let incW := TopCat.ofHom (ContinuousMap.inclusion hWsub)
  let incW₀ := TopCat.ofHom (ContinuousMap.inclusion hWsub₀)
  have hincW : IsOpenEmbedding incW := isOpenEmbedding_inclusion_hom hWsub hW
  have hincW₀ : IsOpenEmbedding incW₀ := isOpenEmbedding_inclusion_hom hWsub₀ hW₀
  have h0ball : (0 : F) ∈ Metric.ball (0 : F) (2 * ε) := Metric.mem_ball_self (by linarith)
  -- Lift `K` to a compact subset `K_W ⊆ sliceSet W` with `K_W.map incW₀ = K`.
  let K_W : Compacts (TopCat.of ↥(sliceSet W)) :=
    { carrier := Subtype.val ⁻¹' (sliceCompact K : Set H)
      isCompact' := by
        have hsub_slice : (sliceCompact K : Set H) ⊆ sliceSet W := fun x hx ↦ ⟨h0ball, hKUH hx⟩
        rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
          Set.inter_eq_right.2 hsub_slice]
        exact (sliceCompact K).isCompact }
  have hKW_map : K_W.map incW₀ incW₀.hom.continuous = K := by
    ext ⟨x, hxS₀⟩
    simp only [Compacts.coe_map, Set.mem_image, K_W, Compacts.coe_mk, Set.mem_preimage,
      sliceCompact, incW₀]
    constructor
    · rintro ⟨⟨x', hx'⟩, ⟨⟨x'', hx''⟩, hmem, hEq1⟩, hEq2⟩
      change x'' = x' at hEq1
      have hEq : x' = x := congrArg Subtype.val hEq2
      subst hEq1; subst hEq
      exact hmem
    · intro hmem
      have hx_slice : x ∈ (sliceCompact K : Set H) := ⟨⟨x, hxS₀⟩, hmem, rfl⟩
      exact ⟨⟨x, h0ball, hKUH hx_slice⟩, hx_slice, rfl⟩
  have hιK : TopCat.compactSupportCohomologyι (R := ratMod) (k := ℚ) (M := ratMod) p K =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥(sliceSet S)))
        (TopCat.mapsTo_id_compl_compacts hKW_map.ge)) p ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap incW₀
        (TopCat.mapsTo_compl_compacts_map hincW₀.injective K_W)) p ≫
      TopCat.compactSupportCohomologyι p K_W ≫
      TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hincW₀ p := by
    rw [TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend hincW₀ p K_W,
      TopCat.singularCohomologyMap_comp_compactSupportCohomologyι p hKW_map.ge]
  -- Reduce from `S` to `W` via `slicePushforward_naturality` and duality naturality.
  have hred : TopCat.compactSupportCohomologyι p K_W ≫
      TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hincW₀ p ≫
      slicePushforward hS p ≫
      openDualityMap hjS (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega) =
      TopCat.compactSupportCohomologyι p K_W ≫
      TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hincW₀ p ≫
      (thomProdConst F H • (openDualityMap hjS₀ p q hpq ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S))) := by
    have hnat_sp := slicePushforward_naturality hW hS hWsub p
    have hnat_dS := compactSupportCohomologyExtend_comp_openDualityMap hincW hjS
      (isOpenEmbedding_comp_hom hincW hjS) (Module.finrank ℝ F + p) q
      (by rw [Module.finrank_prod]; omega)
    have hnat_dS₀ := compactSupportCohomologyExtend_comp_openDualityMap hincW₀ hjS₀
      (isOpenEmbedding_comp_hom hincW₀ hjS₀) p q hpq
    have hdW_congr := openDualityMap_congr (by ext x <;> rfl) (isOpenEmbedding_comp_hom hincW hjS)
      (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hW) (Module.finrank ℝ F + p) q
      (by rw [Module.finrank_prod]; omega)
    have hdW₀_congr := openDualityMap_congr (by ext x; rfl) (isOpenEmbedding_comp_hom hincW₀ hjS₀)
      (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hW₀) p q hpq
    have hsq_incl : incW₀ ≫ sliceIncl S = sliceIncl W ≫ incW := by
      ext x <;> rfl
    have hhom_sq :
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map incW₀ ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S) =
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl W) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map incW := by
      rw [← Functor.map_comp, ← Functor.map_comp, hsq_incl]
    calc TopCat.compactSupportCohomologyι p K_W ≫
          TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hincW₀ p ≫
          slicePushforward hS p ≫
          openDualityMap hjS (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega)
        = TopCat.compactSupportCohomologyι p K_W ≫
            (slicePushforward hW p ≫
              TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hincW
                (Module.finrank ℝ F + p)) ≫
            openDualityMap hjS (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega) := by
          rw [← Category.assoc (TopCat.compactSupportCohomologyExtend hincW₀ p), hnat_sp]
      _ = (TopCat.compactSupportCohomologyι p K_W ≫ slicePushforward hW p ≫
            openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hW)
              (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega)) ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map incW := by
          simp only [Category.assoc]
          rw [hnat_dS, hdW_congr]
      _ = (thomProdConst F H •
            (TopCat.compactSupportCohomologyι p K_W ≫
              openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hW₀) p q hpq ≫
              ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl W))) ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map incW := by
          rw [tube_slicePushforward_comp_openDualityMap hε hUH p q hpq K_W]
      _ = TopCat.compactSupportCohomologyι p K_W ≫
            TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hincW₀ p ≫
            (thomProdConst F H • (openDualityMap hjS₀ p q hpq ≫
              ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S))) := by
          rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
          congr 1
          simp only [Category.assoc]
          rw [← hhom_sq, ← Category.assoc (openDualityMap _ p q hpq), ← hdW₀_congr,
            ← hnat_dS₀, Category.assoc]
  rw [hιK]
  simp only [Category.assoc]
  rw [hred]

/-- The left conjugation isomorphism `H_q(S₀; ℚ) ≅ H^p_c(S₀; ℚ)` given by
`(thomProdConst F H)⁻¹ • (openDualityMap_S₀)⁻¹`. -/
private def sliceHomologyLeftIso {S : Set (F × H)} (hS : IsOpen S)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ H) :
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj (TopCat.of ↥(sliceSet S)) ≅
      (TopCat.of ↥(sliceSet S)).compactSupportCohomology ratMod ℚ ratMod p :=
  let hjS₀ := isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS)
  have : IsIso (openDualityMap hjS₀ p q hpq) := isIso_openDualityMap hjS₀ p q hpq
  { hom := (thomProdConst F H)⁻¹ • inv (openDualityMap hjS₀ p q hpq)
    inv := thomProdConst F H • openDualityMap hjS₀ p q hpq
    hom_inv_id := by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
        inv_mul_cancel₀ (thomProdConst_ne_zero F H), one_smul, IsIso.inv_hom_id]
    inv_hom_id := by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
        mul_inv_cancel₀ (thomProdConst_ne_zero F H), one_smul, IsIso.hom_inv_id] }

private lemma sliceIncl_homology_eq_conjugate {S : Set (F × H)} (hS : IsOpen S)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ H) :
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S) =
      (sliceHomologyLeftIso hS p q hpq).hom ≫
        slicePushforward hS p ≫
        openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS)
          (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega) := by
  have : IsIso (openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H)
      (isOpen_sliceSet hS)) p q hpq) := isIso_openDualityMap _ _ _ _
  dsimp only [sliceHomologyLeftIso]
  rw [slicePushforward_comp_openDualityMap hS p q hpq, Linear.smul_comp, Linear.comp_smul,
    smul_smul, inv_mul_cancel₀ (thomProdConst_ne_zero F H), one_smul, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

/-- If `slicePushforward hS p` is an epimorphism (`p + q = dim H`), then `(sliceIncl S)_*` on
`H_q(-; ℚ)` is an epimorphism. -/
theorem epi_sliceIncl_homology_of_epi_slicePushforward {S : Set (F × H)} (hS : IsOpen S)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ H) [Epi (slicePushforward hS p)] :
    Epi (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have := isIso_openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS)
    (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega)
  rw [sliceIncl_homology_eq_conjugate hS p q hpq]
  exact epi_comp _ _

/-- If `slicePushforward hS p` is a monomorphism (`p + q = dim H`), then `(sliceIncl S)_*` on
`H_q(-; ℚ)` is a monomorphism. -/
theorem mono_sliceIncl_homology_of_mono_slicePushforward {S : Set (F × H)} (hS : IsOpen S)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ H) [Mono (slicePushforward hS p)] :
    Mono (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have := isIso_openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS)
    (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega)
  rw [sliceIncl_homology_eq_conjugate hS p q hpq]
  exact mono_comp _ _

/-- If `slicePushforward hS p` is an isomorphism (`p + q = dim H`), then `(sliceIncl S)_*` on
`H_q(-; ℚ)` is an isomorphism. -/
theorem isIso_sliceIncl_homology_of_isIso_slicePushforward {S : Set (F × H)} (hS : IsOpen S)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ H) [IsIso (slicePushforward hS p)] :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have := isIso_openDualityMap (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS)
    (Module.finrank ℝ F + p) q (by rw [Module.finrank_prod]; omega)
  rw [sliceIncl_homology_eq_conjugate hS p q hpq]
  infer_instance

end OpenDualityCompatibility

end AlgebraicGeometry

end
