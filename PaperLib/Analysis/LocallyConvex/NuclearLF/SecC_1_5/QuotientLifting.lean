/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.LimitSubspace
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.SchwartzLifting

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Closed-Sum Detection of Limit Subspaces and Bounded-Set Lifting for Strict LF Quotients

This module establishes the closed-sum / strict-quotient and step-closed-image detection theorems
for limit subspaces of strict LF-spaces, together with bounded-set and compact-set lifting for
quotients and continuous linear surjections from strict Schwartz or nuclear LF-spaces onto strict
LF-spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.

## Main declarations

- `isEmbedding_mapQ_iff_isClosed_sup`, `isLimitSubspace_of_isClosed_sup_steps`,
  `isLimitSubspace_ker_of_isClosed_range_comp`, `isLimitSubspace_ker_of_range_comp_eq`
- `IsStrictLFSpacePresentation.exists_isCompact_subset_image_of_surjective_isSchwartz`,
  `IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_of_surjective_isSchwartz`,
  `IsStrictLFSpacePresentation.exists_isCompact_subset_image_of_surjective_isNuclear`,
  `IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_of_surjective_isNuclear`,
  `IsStrictLFSpacePresentation.exists_isCompact_subset_image_mkQ_of_isSchwartz`,
  `IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_mkQ_of_isSchwartz`,
  `IsStrictLFSpacePresentation.exists_isCompact_subset_image_mkQ_of_isNuclear`,
  `IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_mkQ_of_isNuclear`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity

universe u v

/-! ### Closed-sum and step-closed-image detection of limit subspaces -/

section ClosedSumDetection

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- For a strict LF-space `(L, f, ι)` and a closed submodule `F ≤ L`, the induced quotient step map
`E k ⧸ F.comap (ι k) → E (k + 1) ⧸ F.comap (ι (k + 1))` is a topological embedding if and only if
`LinearMap.range (f k) ⊔ F.comap (ι (k + 1))` is closed in `E (k + 1)`. -/
theorem isEmbedding_mapQ_iff_isClosed_sup {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L))
    (k : ℕ) :
    let Fk : Submodule 𝕜 (E k) := F.comap (ι k).toLinearMap
    let Fk1 : Submodule 𝕜 (E (k + 1)) := F.comap (ι (k + 1)).toLinearMap
    let fQ : (E k ⧸ Fk) →L[𝕜] (E (k + 1) ⧸ Fk1) :=
      ⟨Submodule.mapQ Fk Fk1 (f k).toLinearMap fun x hx ↦ by
          have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) x
          simp only [ContinuousLinearMap.comp_apply] at htr
          change ι (k + 1) (f k x) ∈ F
          rwa [htr],
        Fk.isQuotientMap_mkQ.continuous_iff.mpr (Fk1.continuous_mkQ.comp (f k).continuous)⟩
    Topology.IsEmbedding fQ ↔
      IsClosed ((LinearMap.range (f k).toLinearMap ⊔ Fk1 : Submodule 𝕜 (E (k + 1))) :
        Set (E (k + 1))) := by
  have _ : ∀ j, IsFrechetSpace 𝕜 (E j) := h.1
  have _ : ∀ j, IsUniformAddGroup (E j) := fun j ↦ (h.1 j).isUniformAddGroup
  dsimp only
  let Fk : Submodule 𝕜 (E k) := F.comap (ι k).toLinearMap
  let Fk1 : Submodule 𝕜 (E (k + 1)) := F.comap (ι (k + 1)).toLinearMap
  let fQ : (E k ⧸ Fk) →L[𝕜] (E (k + 1) ⧸ Fk1) :=
    ⟨Submodule.mapQ Fk Fk1 (f k).toLinearMap fun x hx ↦ by
        have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) x
        simp only [ContinuousLinearMap.comp_apply] at htr
        change ι (k + 1) (f k x) ∈ F
        rwa [htr],
      Fk.isQuotientMap_mkQ.continuous_iff.mpr (Fk1.continuous_mkQ.comp (f k).continuous)⟩
  let _ : UniformSpace (E k ⧸ Fk) := IsTopologicalAddGroup.rightUniformSpace (E k ⧸ Fk)
  let _ : UniformSpace (E (k + 1) ⧸ Fk1) :=
    IsTopologicalAddGroup.rightUniformSpace (E (k + 1) ⧸ Fk1)
  have _ : IsFrechetSpace 𝕜 (E k ⧸ Fk) := (h.1 k).quotient Fk (hF_closed.preimage (ι k).continuous)
  have _ : IsFrechetSpace 𝕜 (E (k + 1) ⧸ Fk1) :=
    (h.1 (k + 1)).quotient Fk1 (hF_closed.preimage (ι (k + 1)).continuous)
  have hfQ_inj : Injective fQ := fun q₁ q₂ hq ↦ by
    obtain ⟨x₁, rfl⟩ := Fk.mkQ_surjective q₁
    obtain ⟨x₂, rfl⟩ := Fk.mkQ_surjective q₂
    change Fk1.mkQ (f k x₁) = Fk1.mkQ (f k x₂) at hq
    rw [← sub_eq_zero, ← map_sub] at hq ⊢
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq ⊢
    rw [← map_sub] at hq
    change ι (k + 1) (f k (x₁ - x₂)) ∈ F at hq
    have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) (x₁ - x₂)
    simp only [ContinuousLinearMap.comp_apply] at htr
    rwa [htr] at hq
  have hpre_eq : Fk1.mkQ ⁻¹' Set.range fQ =
      ((LinearMap.range (f k).toLinearMap ⊔ Fk1 : Submodule 𝕜 (E (k + 1))) : Set (E (k + 1))) := by
    ext z
    simp only [mem_preimage, mem_range, SetLike.mem_coe, Submodule.mem_sup]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Fk.mkQ_surjective q
      change Fk1.mkQ (f k x) = Fk1.mkQ z at hq
      have hsub : z - f k x ∈ Fk1 := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
        exact sub_eq_zero.mpr hq.symm
      exact ⟨f k x, ⟨x, rfl⟩, z - f k x, hsub, add_sub_cancel _ _⟩
    · rintro ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩
      refine ⟨Fk.mkQ x, ?_⟩
      change Fk1.mkQ (f k x) = Fk1.mkQ (f k x + y)
      rw [map_add, show Fk1.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero Fk1).mpr hy, add_zero]
  have hclosed_iff : IsClosed (Set.range fQ) ↔
      IsClosed ((LinearMap.range (f k).toLinearMap ⊔ Fk1 : Submodule 𝕜 (E (k + 1))) :
        Set (E (k + 1))) := by
    rw [← hpre_eq, Fk1.isQuotientMap_mkQ.isClosed_preimage]
  rw [← hclosed_iff]
  have hhom := fQ.isInjectiveTopologicalHomomorphism_iff_injective_and_isClosed_range
  constructor
  · intro hemb
    exact (hhom.mp ⟨fQ.continuous, hemb⟩).2
  · intro hcl
    exact (hhom.mpr ⟨hfQ_inj, hcl⟩).isEmbedding

private lemma closed_sum_extension_step {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L))
    (k : ℕ)
    (hsum : IsClosed ((LinearMap.range (f k).toLinearMap ⊔ F.comap (ι (k + 1)).toLinearMap :
      Submodule 𝕜 (E (k + 1))) : Set (E (k + 1))))
    {U : Set F} (hU_abs : AbsConvex 𝕜 U)
    (hU_nhds : (limitSubspaceInclusion ι F (k + 1)) ⁻¹' U ∈
      𝓝 (0 : F.comap (ι (k + 1)).toLinearMap))
    {Vk : Set (E k)} (hVk_nhds : Vk ∈ 𝓝 (0 : E k)) (hVk_abs : AbsConvex 𝕜 Vk)
    (hVk_inter : Vk ∩ (F.comap (ι k).toLinearMap : Set (E k)) = ι k ⁻¹' (F.subtype '' U)) :
    ∃ Vk1 : Set (E (k + 1)), Vk1 ∈ 𝓝 (0 : E (k + 1)) ∧ AbsConvex 𝕜 Vk1 ∧
      f k '' Vk ⊆ Vk1 ∧
      Vk1 ∩ (F.comap (ι (k + 1)).toLinearMap : Set (E (k + 1))) =
        ι (k + 1) ⁻¹' (F.subtype '' U) := by
  have _ : ∀ j, IsFrechetSpace 𝕜 (E j) := h.1
  have _ : ∀ j, IsUniformAddGroup (E j) := fun j ↦ (h.1 j).isUniformAddGroup
  have _ : ∀ j, ContinuousSMul 𝕜 (E j) := fun j ↦
    (PolynormableSpace.withSeminorms 𝕜 (E j)).continuousSMul
  have _ : ∀ j, LocallyConvexSpace ℝ (E j) := fun j ↦ (h.1 j).locallyConvexSpace
  let Fk : Submodule 𝕜 (E k) := F.comap (ι k).toLinearMap
  let Fk1 : Submodule 𝕜 (E (k + 1)) := F.comap (ι (k + 1)).toLinearMap
  let Uk1 : Set (E (k + 1)) := ι (k + 1) ⁻¹' (F.subtype '' U)
  let M : Submodule 𝕜 (E (k + 1)) := LinearMap.range (f k).toLinearMap ⊔ Fk1
  have _ : IsFrechetSpace 𝕜 Fk1 :=
    (h.1 (k + 1)).submodule_of_isClosed (hF_closed.preimage (ι (k + 1)).continuous)
  have hM_fr : IsFrechetSpace 𝕜 M := (h.1 (k + 1)).submodule_of_isClosed hsum
  have _ : IsFrechetSpace 𝕜 (E k × Fk1) := IsFrechetSpace.prod
  have _ : WebbedSpace 𝕜 (E k × Fk1) := IsFrechetSpace.webbedSpace
  have _ : LocallyConvexSpace ℝ (E k × Fk1) := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜)
  have _ : IsUniformAddGroup (E k × Fk1) := IsFrechetSpace.isUniformAddGroup 𝕜
  have _ : ContinuousSMul 𝕜 (E k × Fk1) := (PolynormableSpace.withSeminorms 𝕜 _).continuousSMul
  have _ : IsUniformAddGroup M := hM_fr.isUniformAddGroup
  have _ : FirstCountableTopology M := hM_fr.firstCountableTopology
  have _ : T2Space M := hM_fr.t2Space
  have _ : BaireSpace M := hM_fr.baireSpace
  have _ : ContinuousSMul 𝕜 M := (PolynormableSpace.withSeminorms 𝕜 M).continuousSMul
  let Φ : (E k × Fk1) →L[𝕜] M :=
    { toFun := fun p ↦ ⟨f k p.1 + p.2.1,
        Submodule.add_mem M (Submodule.mem_sup_left ⟨p.1, rfl⟩) (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c p ↦ Subtype.ext (by simp [map_smul, smul_add])
      cont := (((f k).continuous.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have hΦ_surj : Surjective Φ := fun ⟨z, hz⟩ ↦ by
    obtain ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(x, ⟨y, hy⟩), Subtype.ext rfl⟩
  have hΦ_open : IsOpenMap Φ := Φ.isOpenMap_of_webbedSpace hΦ_surj
  have hU_img_abs : AbsConvex 𝕜 (F.subtype '' U) :=
    ⟨fun a ha _ ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦
      ⟨a • u, hU_abs.1 a ha (smul_mem_smul_set hu), hEq ▸ rfl⟩,
     hU_abs.2.linear_image F.subtype⟩
  have hUk1_abs : AbsConvex 𝕜 Uk1 :=
    ⟨hU_img_abs.1.mulActionHom_preimage (ι (k + 1)).toLinearMap.toMulActionHom,
     hU_img_abs.2.linear_preimage (ι (k + 1)).toLinearMap⟩
  have hfkVk_bal : Balanced 𝕜 (f k '' Vk) := fun a ha _ ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦
    ⟨a • u, hVk_abs.1 a ha (smul_mem_smul_set hu), hEq ▸ map_smul (f k) a u⟩
  have hfkVk_conv : Convex ℝ (f k '' Vk) :=
    (hVk_abs.2.lift ℝ).linear_image ((f k).toLinearMap.restrictScalars ℝ)
  have hUk1_conv : Convex ℝ Uk1 := hUk1_abs.2.lift ℝ
  let S : Set (E (k + 1)) := convexHull ℝ (f k '' Vk ∪ Uk1)
  have hS_eq_k : S = convexHull 𝕜 (f k '' Vk ∪ Uk1) := subset_antisymm
    (convexHull_min (subset_convexHull 𝕜 _)
      (convex_RCLike_iff_convex_real.mp (convex_convexHull ..)))
    (convexHull_min (subset_convexHull ℝ _)
      (convex_RCLike_iff_convex_real.mpr (convex_convexHull ..)))
  have hS_abs : AbsConvex 𝕜 S :=
    ⟨hS_eq_k ▸ (hfkVk_bal.union hUk1_abs.1).convexHull,
     convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ _)⟩
  let W₀ : Set M := M.subtype ⁻¹' S
  have hW₀_abs : AbsConvex 𝕜 W₀ :=
    ⟨hS_abs.1.mulActionHom_preimage M.subtype.toMulActionHom, hS_abs.2.linear_preimage M.subtype⟩
  have hW₀_nhds : W₀ ∈ 𝓝 (0 : M) := by
    have hhalf_ne : ((1 / 2 : ℝ) : 𝕜) ≠ 0 := by norm_num
    have h1 : ((1 / 2 : ℝ) : 𝕜) • Vk ∈ 𝓝 (0 : E k) :=
      (set_smul_mem_nhds_zero_iff hhalf_ne).mpr hVk_nhds
    have h2 : ((1 / 2 : ℝ) : 𝕜) • (limitSubspaceInclusion ι F (k + 1) ⁻¹' U) ∈ 𝓝 (0 : Fk1) :=
      (set_smul_mem_nhds_zero_iff hhalf_ne).mpr hU_nhds
    have hprod : (((1 / 2 : ℝ) : 𝕜) • Vk) ×ˢ
        (((1 / 2 : ℝ) : 𝕜) • (limitSubspaceInclusion ι F (k + 1) ⁻¹' U)) ∈ 𝓝 (0 : E k × Fk1) := by
      rw [show (0 : E k × Fk1) = (0, 0) from rfl, nhds_prod_eq]
      exact Filter.prod_mem_prod h1 h2
    refine Filter.mem_of_superset (by simpa only [map_zero] using hΦ_open.image_mem_nhds hprod) ?_
    rintro _ ⟨⟨x', y'⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    change f k (((1 / 2 : ℝ) : 𝕜) • x) + (((1 / 2 : ℝ) : 𝕜) • y).1 ∈ S
    have hyUk1 : (y : E (k + 1)) ∈ Uk1 := ⟨limitSubspaceInclusion ι F (k + 1) y, hy, rfl⟩
    rw [map_smul, Submodule.coe_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩))
      (subset_convexHull ℝ _ (Or.inr hyUk1)) (by norm_num) (by norm_num) (by norm_num)
  have hS_inter : S ∩ (Fk1 : Set (E (k + 1))) = Uk1 := by
    refine subset_antisymm ?_ fun z hz ↦ ⟨subset_convexHull ℝ _ (Or.inr hz), ?_⟩
    · intro z ⟨hzS, hzF⟩
      have h0Vk : (0 : E (k + 1)) ∈ f k '' Vk := ⟨0, mem_of_mem_nhds hVk_nhds, map_zero (f k)⟩
      have h0U : (0 : F) ∈ U := by
        simpa only [mem_preimage, map_zero] using mem_of_mem_nhds hU_nhds
      have h0Uk1 : (0 : E (k + 1)) ∈ Uk1 := ⟨0, h0U, (map_zero (ι (k + 1))).symm⟩
      dsimp only [S] at hzS
      rw [hfkVk_conv.convexHull_union hUk1_conv ⟨0, h0Vk⟩ ⟨0, h0Uk1⟩] at hzS
      rcases mem_convexJoin.mp hzS with ⟨_, ⟨x, hxVk, rfl⟩, y, hyUk1, a, b, ha, hb, hab, hzEq⟩
      by_cases ha0 : a = 0
      · rw [ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul] at hzEq
        exact hzEq ▸ hyUk1
      · have hyF : y ∈ Fk1 := by
          rcases hyUk1 with ⟨u, -, hu⟩
          change ι (k + 1) y ∈ F
          rw [← hu]
          exact u.2
        have hfxF : f k x ∈ Fk1 := by
          have hfx_eq : f k x = a⁻¹ • (z - b • y) := by
            rw [← hzEq, add_sub_cancel_right, inv_smul_smul₀ ha0]
          rw [hfx_eq, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          exact Fk1.smul_mem _ (Fk1.sub_mem hzF
            (by rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact Fk1.smul_mem _ hyF))
        have hxFk : x ∈ Fk := by
          have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) x
          simp only [ContinuousLinearMap.comp_apply] at htr
          change ι k x ∈ F
          rw [← htr]
          exact hfxF
        have hxUk : x ∈ ι k ⁻¹' (F.subtype '' U) := hVk_inter ▸ ⟨hxVk, hxFk⟩
        have hfxUk1 : f k x ∈ Uk1 := by
          have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) x
          simp only [ContinuousLinearMap.comp_apply] at htr
          change ι (k + 1) (f k x) ∈ F.subtype '' U
          rwa [htr]
        exact hzEq ▸ hUk1_conv hfxUk1 hyUk1 ha hb hab
    · rcases hz with ⟨u, -, hu⟩
      change ι (k + 1) z ∈ F
      rw [← hu]
      exact u.2
  obtain ⟨Vk1, hVk1_nhds, hVk1_abs, hVk1_pre⟩ :=
    Topology.IsEmbedding.subtypeVal.exists_absConvex_nhds_preimage_eq (f := M.subtypeL)
      hW₀_nhds hW₀_abs
  refine ⟨Vk1, hVk1_nhds, hVk1_abs, ?_, ?_⟩
  · rintro _ ⟨x, hxVk, rfl⟩
    have hm : f k x ∈ M := Submodule.mem_sup_left ⟨x, rfl⟩
    have hmemW₀ : (⟨f k x, hm⟩ : M) ∈ W₀ := subset_convexHull ℝ _ (Or.inl ⟨x, hxVk, rfl⟩)
    rw [← hVk1_pre] at hmemW₀
    exact hmemW₀
  · ext z
    constructor
    · rintro ⟨hzV, hzF⟩
      have hm : z ∈ M := Submodule.mem_sup_right hzF
      have hmemW₀ : (⟨z, hm⟩ : M) ∈ W₀ := by rw [← hVk1_pre]; exact hzV
      change z ∈ Uk1
      rw [← hS_inter]
      exact ⟨hmemW₀, hzF⟩
    · intro hzUk1
      change z ∈ Uk1 at hzUk1
      have hzS : z ∈ S := subset_convexHull ℝ _ (Or.inr hzUk1)
      have hzF : z ∈ Fk1 := by rw [← hS_inter] at hzUk1; exact hzUk1.2
      have hm : z ∈ M := Submodule.mem_sup_right hzF
      have hmemW₀ : (⟨z, hm⟩ : M) ∈ W₀ := hzS
      rw [← hVk1_pre] at hmemW₀
      exact ⟨hmemW₀, hzF⟩

/-- **Closed-sum / strict-quotient detection of limit subspaces**: if `F` is a closed submodule of
a strict LF-space `(L, f, ι)` such that `LinearMap.range (f k) ⊔ F.comap (ι (k + 1))` is closed in
`E (k + 1)` for every `k` (equivalently, the induced quotient step maps
`E k ⧸ F.comap (ι k) → E (k + 1) ⧸ F.comap (ι (k + 1))` are topological embeddings), then `F` is a
limit subspace of `(L, f, ι)`. -/
theorem isLimitSubspace_of_isClosed_sup_steps {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) {F : Submodule 𝕜 L} (hF_closed : IsClosed (F : Set L))
    (hsum : ∀ k, IsClosed ((LinearMap.range (f k).toLinearMap ⊔ F.comap (ι (k + 1)).toLinearMap :
      Submodule 𝕜 (E (k + 1))) : Set (E (k + 1)))) : IsLimitSubspace 𝕜 ι F := by
  classical
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (h.1 k).isUniformAddGroup
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : ∀ k, LocallyConvexSpace ℝ (E k) := fun k ↦ (h.1 k).locallyConvexSpace
  have _ : IsTopologicalAddGroup L := h.2.2.1.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L := h.2.2.1.isInductiveLimitTopology.continuousSMul
  have _ : ContinuousSMul ℝ L := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ L := h.2.2.1.isInductiveLimitTopology.locallyConvexSpace_real
  have _ : LocallyConvexSpace 𝕜 L := h.2.2.1.isInductiveLimitTopology.locallyConvexSpace
  have _ : IsTopologicalAddGroup F := Submodule.isTopologicalAddGroup F
  have _ : ContinuousSMul 𝕜 F := continuousSMul_induced F.subtype
  have _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ F := LocallyConvexSpace.induced (F.subtype.restrictScalars ℝ)
  rw [isLimitSubspace_iff_continuous_seminorm]
  intro qF hqF
  let U : Set F := qF.ball 0 1
  have hU_abs : AbsConvex 𝕜 U :=
    ⟨qF.balanced_ball_zero 1, convex_RCLike_iff_convex_real.mpr (qF.convex_ball 0 1)⟩
  have hU_pre : ∀ k, limitSubspaceInclusion ι F k ⁻¹' U ∈ 𝓝 (0 : F.comap (ι k).toLinearMap) :=
    fun k ↦ by
      have hball : limitSubspaceInclusion ι F k ⁻¹' U =
          (qF.comp (limitSubspaceInclusion ι F k).toLinearMap).ball 0 1 := by
        ext x; simp [U]
      rw [hball]
      exact Seminorm.ball_mem_nhds (hqF k) zero_lt_one
  -- Stage 0: extend `limitSubspaceInclusion ι F 0 ⁻¹' U` from `F.comap (ι 0)` to `E 0`.
  have hU0_abs : AbsConvex 𝕜 (limitSubspaceInclusion ι F 0 ⁻¹' U) :=
    ⟨hU_abs.1.mulActionHom_preimage (limitSubspaceInclusion ι F 0).toLinearMap.toMulActionHom,
     hU_abs.2.linear_preimage (limitSubspaceInclusion ι F 0).toLinearMap⟩
  have hV0_ex := Topology.IsEmbedding.subtypeVal.exists_absConvex_nhds_preimage_eq
    (f := (F.comap (ι 0).toLinearMap).subtypeL) (hU_pre 0) hU0_abs
  have hV0_inter : hV0_ex.choose ∩ (F.comap (ι 0).toLinearMap : Set (E 0)) =
      ι 0 ⁻¹' (F.subtype '' U) := by
    ext x
    constructor
    · rintro ⟨hxV, hxF⟩
      have hxU : (⟨x, hxF⟩ : F.comap (ι 0).toLinearMap) ∈ limitSubspaceInclusion ι F 0 ⁻¹' U := by
        rw [← hV0_ex.choose_spec.2.2]
        exact hxV
      exact ⟨limitSubspaceInclusion ι F 0 ⟨x, hxF⟩, hxU, rfl⟩
    · rintro ⟨u, hu, hux⟩
      have hxF : x ∈ F.comap (ι 0).toLinearMap := by change ι 0 x ∈ F; rw [← hux]; exact u.2
      have hxU : (⟨x, hxF⟩ : F.comap (ι 0).toLinearMap) ∈ limitSubspaceInclusion ι F 0 ⁻¹' U := by
        change limitSubspaceInclusion ι F 0 ⟨x, hxF⟩ ∈ U
        have heq : limitSubspaceInclusion ι F 0 ⟨x, hxF⟩ = u := Subtype.ext hux.symm
        rwa [heq]
      rw [← hV0_ex.choose_spec.2.2] at hxU
      exact ⟨hxU, hxF⟩
  let Stage : ℕ → Type _ := fun k ↦
    { Vk : Set (E k) // Vk ∈ 𝓝 (0 : E k) ∧ AbsConvex 𝕜 Vk ∧
      Vk ∩ (F.comap (ι k).toLinearMap : Set (E k)) = ι k ⁻¹' (F.subtype '' U) }
  let build : ∀ k, Stage k :=
    Nat.rec ⟨hV0_ex.choose, hV0_ex.choose_spec.1, hV0_ex.choose_spec.2.1, hV0_inter⟩ fun k prev ↦
      let hstep := closed_sum_extension_step h hF_closed k (hsum k) hU_abs (hU_pre (k + 1))
        prev.2.1 prev.2.2.1 prev.2.2.2
      ⟨hstep.choose, hstep.choose_spec.1, hstep.choose_spec.2.1, hstep.choose_spec.2.2.2⟩
  let Vseq : ∀ k, Set (E k) := fun k ↦ (build k).1
  have hV_step : ∀ k, f k '' Vseq k ⊆ Vseq (k + 1) := fun k ↦
    (closed_sum_extension_step h hF_closed k (hsum k) hU_abs (hU_pre (k + 1))
      (build k).2.1 (build k).2.2.1 (build k).2.2.2).choose_spec.2.2.1
  have hV_mono : ∀ {j k : ℕ}, j ≤ k → ι j '' Vseq j ⊆ ι k '' Vseq k := by
    intro j k hjk
    induction hjk with
    | refl => exact Subset.rfl
    | @step m hjm ih =>
      refine ih.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      have htr := DFunLike.congr_fun (h.2.2.1.comp_transition m) x
      simp only [ContinuousLinearMap.comp_apply] at htr
      exact ⟨f m x, hV_step m ⟨x, hx, rfl⟩, htr⟩
  let V : Set L := ⋃ k, ι k '' Vseq k
  have hV_abs : AbsConvex 𝕜 V := by
    refine ⟨fun a ha ↦ ?_, fun _ hx _ hy a b ha hb hab ↦ ?_⟩
    · rintro _ ⟨_, hyV, rfl⟩
      rcases mem_iUnion.mp hyV with ⟨k, u, hu, rfl⟩
      exact mem_iUnion.mpr
        ⟨k, a • u, (build k).2.2.1.1 a ha (smul_mem_smul_set hu), map_smul (ι k) a u⟩
    · rcases mem_iUnion.mp hx with ⟨j, u, hu, rfl⟩
      rcases mem_iUnion.mp hy with ⟨k, v, hv, rfl⟩
      obtain ⟨u', hu', hu'eq⟩ := hV_mono (le_max_left j k) ⟨u, hu, rfl⟩
      obtain ⟨v', hv', hv'eq⟩ := hV_mono (le_max_right j k) ⟨v, hv, rfl⟩
      refine mem_iUnion.mpr ⟨max j k, a • u' + b • v', (build _).2.2.1.2 hu' hv' ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, hu'eq, hv'eq]
  have hV_nhds : V ∈ 𝓝 (0 : L) := by
    have hV_pre : ∀ k, ι k ⁻¹' V ∈ 𝓝 (0 : E k) := fun k ↦
      Filter.mem_of_superset (build k).2.1 fun y hy ↦ mem_iUnion.mpr ⟨k, y, hy, rfl⟩
    have hV_abs_real : Absorbent ℝ V := fun x ↦ by
      obtain ⟨k, y, rfl⟩ := h.2.2.1.exists_eq_apply x
      have _ : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
      refine Filter.Eventually.mono (absorbent_nhds_zero (𝕜 := ℝ) (hV_pre k) y) fun r hr _ hxy ↦ ?_
      rcases mem_smul_set.mp (hr rfl) with ⟨u, hu, hru⟩
      rw [hxy]
      refine mem_smul_set.mpr ⟨ι k u, hu, ?_⟩
      rw [← hru, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
    let q : Seminorm 𝕜 L := gaugeSeminorm hV_abs.1 (hV_abs.2.lift ℝ) hV_abs_real
    have hq_cont : Continuous q :=
      (h.2.2.1.isInductiveLimitTopology.continuous_seminorm_iff q).mpr fun k ↦
        Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hV_pre k) fun y hy ↦ by
          rw [Seminorm.mem_closedBall_zero]; exact gauge_le_one_of_mem hy)
    exact Filter.mem_of_superset (q.ball_mem_nhds hq_cont zero_lt_one) fun x hx ↦
      setOfPred_gauge_lt_one_subset_self (hV_abs.2.lift ℝ) hV_abs_real.zero_mem hV_abs_real
        (q.mem_ball_zero.mp hx)
  refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hV_nhds)) fun x hx ↦ ?_)
  rcases mem_iUnion.mp hx with ⟨k, y, hyV, hyx⟩
  have hyF : y ∈ F.comap (ι k).toLinearMap := by change ι k y ∈ F; rw [hyx]; exact x.2
  have hyU : y ∈ ι k ⁻¹' (F.subtype '' U) := (build k).2.2.2 ▸ ⟨hyV, hyF⟩
  rcases hyU with ⟨u, huU, huy⟩
  have hux : u = x := Subtype.ext (huy.trans hyx)
  rw [Seminorm.mem_closedBall_zero]
  exact (qF.mem_ball_zero.mp (hux ▸ huU)).le

/-- **Step-closed-image kernel detection**: if `q : L →L[𝕜] Q` is a continuous linear map from a
strict LF-space `(L, f, ι)` into a Hausdorff space `Q` such that `Set.range (q.comp (ι k))` is
closed in `Q` for every `k`, then `LinearMap.ker q.toLinearMap` is a limit subspace of
`(L, f, ι)`. -/
theorem isLimitSubspace_ker_of_isClosed_range_comp {Q : Type*} [AddCommGroup Q] [Module 𝕜 Q]
    [TopologicalSpace Q] [T2Space Q] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsStrictLFSpacePresentation 𝕜 f ι) (q : L →L[𝕜] Q)
    (hclosed : ∀ k, IsClosed (Set.range (q.comp (ι k)))) :
    IsLimitSubspace 𝕜 ι (LinearMap.ker q.toLinearMap) := by
  have hker_closed : IsClosed (LinearMap.ker q.toLinearMap : Set L) :=
    isClosed_singleton.preimage q.continuous
  refine isLimitSubspace_of_isClosed_sup_steps h hker_closed fun k ↦ ?_
  have hEq : ((LinearMap.range (f k).toLinearMap ⊔
      (LinearMap.ker q.toLinearMap).comap (ι (k + 1)).toLinearMap : Submodule 𝕜 (E (k + 1))) :
      Set (E (k + 1))) = (q.comp (ι (k + 1))) ⁻¹' Set.range (q.comp (ι k)) := by
    ext z
    simp only [SetLike.mem_coe, Submodule.mem_sup, mem_preimage, mem_range,
      ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩
      refine ⟨x, ?_⟩
      have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) x
      simp only [ContinuousLinearMap.comp_apply] at htr
      have hy0 : q (ι (k + 1) y) = 0 := hy
      simp only [ContinuousLinearMap.coe_coe]
      rw [map_add, map_add, htr, hy0, add_zero]
    · rintro ⟨x, hx⟩
      have htr := DFunLike.congr_fun (h.2.2.1.comp_transition k) x
      simp only [ContinuousLinearMap.comp_apply] at htr
      refine ⟨f k x, ⟨x, rfl⟩, z - f k x, ?_, add_sub_cancel _ _⟩
      change q (ι (k + 1) (z - f k x)) = 0
      rw [map_sub, map_sub, htr, hx, sub_self]
  rw [hEq]
  exact (hclosed k).preimage (q.comp (ι (k + 1))).continuous

/-- **Levelwise-surjection kernel detection**: if `q : L →L[𝕜] Q` is a continuous linear map from
a strict LF-space `(L, f, ι)` into a strict LF-space `(Q, g, j)` satisfying
`Set.range (q.comp (ι k)) = Set.range (j k)` for every `k`, then `LinearMap.ker q.toLinearMap` is a
limit subspace of `(L, f, ι)`. -/
theorem isLimitSubspace_ker_of_range_comp_eq {G : ℕ → Type*} {Q : Type*}
    [∀ k, AddCommGroup (G k)] [∀ k, Module 𝕜 (G k)] [∀ k, Module ℝ (G k)]
    [∀ k, IsScalarTower ℝ 𝕜 (G k)] [∀ k, UniformSpace (G k)]
    [AddCommGroup Q] [Module 𝕜 Q] [Module ℝ Q] [IsScalarTower ℝ 𝕜 Q] [TopologicalSpace Q]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    {g : ∀ k, G k →L[𝕜] G (k + 1)} {j : ∀ k, G k →L[𝕜] Q}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (hQ : IsStrictLFSpacePresentation 𝕜 g j)
    (q : L →L[𝕜] Q) (hrange : ∀ k, Set.range (q.comp (ι k)) = Set.range (j k)) :
    IsLimitSubspace 𝕜 ι (LinearMap.ker q.toLinearMap) := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (G k) := hQ.1
  have _ : T2Space Q := hQ.2.1
  have _ : ∀ k, IsUniformAddGroup (G k) := fun k ↦ (hQ.1 k).isUniformAddGroup
  have _ : ∀ k, T2Space (G k) := fun k ↦ (hQ.1 k).t2Space
  have _ : ∀ k, CompleteSpace (G k) := fun k ↦ (hQ.1 k).completeSpace
  have _ : ∀ k, ContinuousSMul 𝕜 (G k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (G k)).continuousSMul
  have _ : ∀ k, LocallyConvexSpace ℝ (G k) := fun k ↦ (hQ.1 k).locallyConvexSpace
  exact isLimitSubspace_ker_of_isClosed_range_comp hE q fun k ↦ by
    rw [hrange k]
    exact hQ.2.2.isClosed_range_of_completeSpace k

end ClosedSumDetection

/-! ### Bounded-set lifting for quotients and surjections of strict Schwartz / nuclear LF-spaces -/

section StrictLFQuotientBoundedLifting

@[ext] private structure StrictStep {𝕜 Q : Type*} [RCLike 𝕜] [AddCommGroup Q] [Module 𝕜 Q]
    (S : Submodule 𝕜 Q) (u : UniformSpace S) where
  val : S

section StrictStepInsts
variable {𝕜 Q : Type*} [RCLike 𝕜] [AddCommGroup Q] [Module 𝕜 Q]
  (S : Submodule 𝕜 Q) (u : UniformSpace S)

private instance : AddCommGroup (StrictStep S u) :=
  Equiv.addCommGroup ⟨StrictStep.val, StrictStep.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : Module 𝕜 (StrictStep S u) where
  smul c x := ⟨c • x.val⟩
  one_smul x := StrictStep.ext (one_smul 𝕜 x.val)
  mul_smul c₁ c₂ x := StrictStep.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := StrictStep.ext (smul_zero c)
  smul_add c x y := StrictStep.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := StrictStep.ext (add_smul c₁ c₂ x.val)
  zero_smul x := StrictStep.ext (zero_smul 𝕜 x.val)

private instance [Module ℝ Q] [IsScalarTower ℝ 𝕜 Q] : Module ℝ (StrictStep S u) where
  smul r x := ⟨r • x.val⟩
  one_smul x := StrictStep.ext (one_smul ℝ x.val)
  mul_smul r₁ r₂ x := StrictStep.ext (mul_smul r₁ r₂ x.val)
  smul_zero r := StrictStep.ext (smul_zero r)
  smul_add r x y := StrictStep.ext (smul_add r x.val y.val)
  add_smul r₁ r₂ x := StrictStep.ext (add_smul r₁ r₂ x.val)
  zero_smul x := StrictStep.ext (zero_smul ℝ x.val)

private instance [Module ℝ Q] [IsScalarTower ℝ 𝕜 Q] : IsScalarTower ℝ 𝕜 (StrictStep S u) :=
  ⟨fun r c x ↦ StrictStep.ext (smul_assoc r c x.val)⟩

private instance : UniformSpace (StrictStep S u) := u.comap StrictStep.val

private def strictStepEquiv : StrictStep S u ≃ₗ[𝕜] S where
  toFun := StrictStep.val
  invFun := StrictStep.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma strictStep_isFrechetSpace (hFr : @IsFrechetSpace 𝕜 S _ _ _ u) :
    IsFrechetSpace 𝕜 (StrictStep S u) := by
  let _ : UniformSpace S := u
  have hue : IsUniformEmbedding (strictStepEquiv S u).toLinearMap :=
    ⟨⟨rfl⟩, fun _ _ h ↦ StrictStep.ext h⟩
  have := hFr.isUniformAddGroup
  have := hFr.firstCountableTopology
  have := hFr.t2Space
  have := hFr.completeSpace
  obtain ⟨p, -, hp⟩ := hFr.exists_monotone_nat
  exact ⟨(hue.isEmbedding.isInducing.withSeminorms hp).toPolynormableSpace,
    IsUniformAddGroup.comap (strictStepEquiv S u).toLinearMap.toAddMonoidHom,
    hue.isEmbedding.isInducing.firstCountableTopology, hue.isEmbedding.t2Space,
    (hue.isUniformInducing.completeSpace_congr fun y ↦ ⟨⟨y⟩, rfl⟩).mpr hFr.completeSpace⟩

end StrictStepInsts

private lemma strictStep_finalTopology_eq {𝕜 : Type*} {Q : Type v} [RCLike 𝕜]
    [AddCommGroup Q] [Module 𝕜 Q] [Module ℝ Q] [IsScalarTower ℝ 𝕜 Q]
    (S : ℕ → Submodule 𝕜 Q) (u : ∀ k, UniformSpace (S k)) :
    @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ S k) Q _ _
        (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ) =
      TauCeti.finalLocallyConvexTopology (fun k ↦
        ((S k).subtype.comp (strictStepEquiv (S k) (u k)).toLinearMap).restrictScalars ℝ) := by
  refine @TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor ℕ (fun k ↦ S k) Q _ _
    (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ)
    ℕ (fun k ↦ StrictStep (S k) (u k)) _ _ _ _ ?_ ?_
  · intro k
    refine ⟨{k}, fun j ↦ if hj : j = k then hj ▸
      (strictStepEquiv (S k) (u k)).symm.toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ ?_, by ext x; simp [strictStepEquiv]⟩
    obtain rfl := Finset.mem_singleton.mp hj
    simp only [↓reduceDIte]
    change @Continuous (S j) (StrictStep (S j) (u j)) (u j).toTopologicalSpace
      ((u j).comap StrictStep.val).toTopologicalSpace StrictStep.mk
    rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
    exact @continuous_id (S j) (u j).toTopologicalSpace
  · intro k
    refine ⟨{k}, fun j ↦ if hj : j = k then hj ▸
      (strictStepEquiv (S k) (u k)).toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ ?_, by ext x; simp [strictStepEquiv]⟩
    obtain rfl := Finset.mem_singleton.mp hj
    simp only [↓reduceDIte]
    exact (continuous_iff_le_induced (t₁ := ((u j).comap StrictStep.val).toTopologicalSpace)
      (t₂ := (u j).toTopologicalSpace) (f := StrictStep.val)).mpr
      (by rw [UniformSpace.toTopologicalSpace_comap])

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type u} {Q : Type v} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]
  [AddCommGroup Q] [Module 𝕜 Q] [Module ℝ Q] [IsScalarTower ℝ 𝕜 Q] [tQ : TopologicalSpace Q]

/-- **Compact and bounded lifting for surjections from strict Schwartz LF-spaces onto strict
LF-spaces**: if `(E, f, ι)` is a strict LF-space presentation of `L` with Schwartz Fréchet steps
`E k`, `Q` is a strict LF-space, and `q : L →L[𝕜] Q` is a continuous linear surjection, then every
von Neumann bounded subset `B ⊆ Q` is contained in `q '' K'` for some compact subset `K' ⊆ L`
(in fact, the image under `ι m` of a compact subset of a single step `E m`). -/
theorem IsStrictLFSpacePresentation.exists_isCompact_subset_image_of_surjective_isSchwartz
    [∀ k, IsSchwartzSpace 𝕜 (E k)] [hQ : IsStrictLFSpace 𝕜 Q]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (q : L →L[𝕜] Q) (hq : Surjective q)
    {B : Set Q} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set L, IsCompact K' ∧ B ⊆ q '' K' := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := hE.1
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (hE.1 k).isUniformAddGroup
  have _ : T2Space L := hE.2.1
  have _ : IsLFSpace 𝕜 L := (IsStrictLFSpace.of_presentation hE).toIsLFSpace
  have _ : IsLFSpace 𝕜 Q := hQ.toIsLFSpace
  have _ : T2Space Q := hQ.t2Space
  let F : Submodule 𝕜 L := LinearMap.ker q.toLinearMap
  have hF_closed : IsClosed (F : Set L) := isClosed_singleton.preimage q.continuous
  let e : (L ⧸ F) ≃L[𝕜] Q := q.quotientKerEquivLF hq
  let P : ℕ → Type _ := fun m ↦ E m ⧸ F.comap (ι m).toLinearMap
  let _ : ∀ m, UniformSpace (P m) := fun m ↦ IsTopologicalAddGroup.rightUniformSpace (P m)
  have hP_pres := (show IsLFSpacePresentation 𝕜 f ι from ⟨hE.1, hE.2.1, hE.2.2.1⟩).quotient F
    hF_closed
  have hP_fr : ∀ m, IsFrechetSpace 𝕜 (P m) := hP_pres.1
  let ιP : ∀ m, P m →L[𝕜] Q := fun m ↦
    e.toContinuousLinearMap.comp
      ⟨(F.comap (ι m).toLinearMap).liftQ (F.mkQ.comp (ι m).toLinearMap) fun x hx ↦ by
          simpa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx,
        (F.comap (ι m).toLinearMap).isQuotientMap_mkQ.continuous_iff.mpr
          (F.continuous_mkQ.comp (ι m).continuous)⟩
  have hιP_inj : ∀ m, Injective (ιP m) := fun m ↦ e.injective.comp (hP_pres.2.2.injective m)
  have hιP_cov : (⋃ m, Set.range (ιP m)) = univ := by
    ext y
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    obtain ⟨m, z, hz⟩ := hP_pres.2.2.exists_eq_apply (e.symm y)
    exact ⟨m, z, (congr_arg e hz).trans (e.apply_symm_apply y)⟩
  -- Unpack a strict LF-space presentation of `Q` and localize `B` into a single Fréchet step.
  obtain ⟨S, hS, u, hsup, hFrS, hembS, htQ⟩ := hQ.exists_presentation
  let Qstep : ℕ → Type v := fun k ↦ StrictStep (S k) (u k)
  have hFrQ : ∀ k, IsFrechetSpace 𝕜 (Qstep k) := fun k ↦ strictStep_isFrechetSpace _ _ (hFrS k)
  have _ : ∀ k, IsUniformAddGroup (Qstep k) := fun k ↦ (hFrQ k).isUniformAddGroup
  have _ : ∀ k, T2Space (Qstep k) := fun k ↦ (hFrQ k).t2Space
  have _ : ∀ k, CompleteSpace (Qstep k) := fun k ↦ (hFrQ k).completeSpace
  have _ : ∀ k, ContinuousSMul 𝕜 (Qstep k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (Qstep k)).continuousSMul
  have _ : ∀ k, LocallyConvexSpace ℝ (Qstep k) := fun k ↦ (hFrQ k).locallyConvexSpace
  have hval_emb : ∀ k, @Topology.IsEmbedding (Qstep k) (S k) _ (u k).toTopologicalSpace
      StrictStep.val := fun k ↦
    @Topology.IsEmbedding.mk _ _ _ (u k).toTopologicalSpace _
      (@Topology.IsInducing.mk _ _ _ (u k).toTopologicalSpace _
        UniformSpace.toTopologicalSpace_comap) (fun _ _ hxy ↦ StrictStep.ext hxy)
  let fQ : ∀ k, Qstep k →L[𝕜] Qstep (k + 1) := fun k ↦
    { toFun := fun x ↦ ⟨Submodule.inclusion (hS (Nat.le_succ k)) x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        change @Continuous (Qstep k) (Qstep (k + 1)) ((u k).comap StrictStep.val).toTopologicalSpace
          ((u (k + 1)).comap StrictStep.val).toTopologicalSpace _
        rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
        exact @Continuous.comp _ _ _ _ (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace
          StrictStep.val _ (@Topology.IsEmbedding.continuous _ _ _ (u k).toTopologicalSpace
            (u (k + 1)).toTopologicalSpace (hembS k))
          (@Topology.IsEmbedding.continuous _ _ _ _ (u k).toTopologicalSpace (hval_emb k)) }
  let gQ : ∀ k, Qstep k →ₗ[𝕜] Q :=
    fun k ↦ (S k).subtype.comp (strictStepEquiv (S k) (u k)).toLinearMap
  have htQ' : tQ = TauCeti.finalLocallyConvexTopology (fun k ↦ (gQ k).restrictScalars ℝ) :=
    htQ.trans (strictStep_finalTopology_eq S u)
  let ιQ : ∀ k, Qstep k →L[𝕜] Q := fun k ↦
    ⟨gQ k, htQ'.symm ▸ TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (gQ j).restrictScalars ℝ) k⟩
  have hstrictQ : IsStrictInductiveLimit 𝕜 fQ ιQ := by
    refine ⟨⟨fun k ↦ by ext x; rfl, fun k _ _ hxy ↦ StrictStep.ext (Subtype.val_injective hxy),
      ?_, htQ'⟩, fun k ↦ ?_⟩
    · ext y
      simp only [mem_iUnion, mem_range, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed S hS.directed_le).mp
        (show y ∈ ⨆ k, S k by rw [hsup]; trivial)
      exact ⟨k, ⟨⟨y, hk⟩⟩, rfl⟩
    · exact (@Topology.IsEmbedding.of_comp_iff (Qstep k) (Qstep (k + 1)) (S (k + 1)) (fQ k)
        StrictStep.val _ _ (u (k + 1)).toTopologicalSpace (hval_emb (k + 1))).mp
        (@Topology.IsEmbedding.comp (Qstep k) (S k) (S (k + 1)) StrictStep.val _ _
          (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace (hembS k) (hval_emb k))
  obtain ⟨k, hBk_sub, hBk_bdd⟩ := (hstrictQ.isVonNBounded_iff fun j ↦
    LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
      (A := (fQ j).toLinearMap) ⟨(fQ j).continuous, hstrictQ.2 j⟩).mp hB
  -- Factor `ιQ k : Qstep k →L[𝕜] Q` continuously through some `P m` via Grothendieck factorization.
  have _ : IsFrechetSpace 𝕜 (Qstep k) := hFrQ k
  obtain ⟨m, φ, hφ⟩ := (ιQ k).exists_factor_of_frechet_cover ιP hιP_inj hιP_cov
  have hB_Pm : IsVonNBounded 𝕜 (φ '' (ιQ k ⁻¹' B)) := hBk_bdd.image φ
  -- Lift the bounded subset of `P m = E m ⧸ F.comap (ι m)` to a compact subset of `E m`.
  obtain ⟨Km, hKm_compact, hKm_sub⟩ :=
    (hE.1 m).exists_isCompact_subset_image_mkQ_of_isVonNBounded (F.comap (ι m).toLinearMap)
      (hF_closed.preimage (ι m).continuous) hB_Pm
  refine ⟨ι m '' Km, hKm_compact.image (ι m).continuous, fun y hyB ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hBk_sub hyB
  have hφz : φ z ∈ (F.comap (ι m).toLinearMap).mkQ '' Km := hKm_sub ⟨z, hyB, rfl⟩
  obtain ⟨x, hxKm, hx_mkQ⟩ := hφz
  refine ⟨ι m x, ⟨x, hxKm, rfl⟩, ?_⟩
  have hstep1 : ιP m (φ z) = ιQ k z := DFunLike.congr_fun hφ z
  have hstep2 : ιP m ((F.comap (ι m).toLinearMap).mkQ x) = q (ι m x) := by
    change e (Submodule.Quotient.mk (ι m x)) = q (ι m x)
    exact q.quotientKerEquivLF_mk hq (ι m x)
  rw [← hstep2, hx_mkQ, hstep1]

/-- **Bounded-set lifting for surjections from strict Schwartz LF-spaces onto strict LF-spaces**:
every von Neumann bounded subset `B ⊆ Q` is contained in `q '' B'` for some von Neumann bounded
subset `B' ⊆ L`. -/
theorem IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_of_surjective_isSchwartz
    [∀ k, IsSchwartzSpace 𝕜 (E k)] [IsStrictLFSpace 𝕜 Q]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (q : L →L[𝕜] Q) (hq : Surjective q)
    {B : Set Q} (hB : IsVonNBounded 𝕜 B) :
    ∃ B' : Set L, IsVonNBounded 𝕜 B' ∧ B ⊆ q '' B' := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := hE.1
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : IsTopologicalAddGroup L := hE.2.2.1.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L := hE.2.2.1.isInductiveLimitTopology.continuousSMul
  obtain ⟨K', hK'_compact, hsub⟩ :=
    hE.exists_isCompact_subset_image_of_surjective_isSchwartz q hq hB
  exact ⟨K', hK'_compact.isVonNBounded 𝕜, hsub⟩

/-- **Compact lifting for surjections from strict nuclear LF-spaces onto strict LF-spaces**:
specialization of `exists_isCompact_subset_image_of_surjective_isSchwartz` to nuclear Fréchet steps
(using `IsNuclearSpace.toIsSchwartzSpace`). -/
theorem IsStrictLFSpacePresentation.exists_isCompact_subset_image_of_surjective_isNuclear
    [∀ k, IsNuclearSpace 𝕜 (E k)] [IsStrictLFSpace 𝕜 Q]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (q : L →L[𝕜] Q) (hq : Surjective q)
    {B : Set Q} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set L, IsCompact K' ∧ B ⊆ q '' K' :=
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := hE.1
  have _ : ∀ k, IsSchwartzSpace 𝕜 (E k) := fun _ ↦ IsNuclearSpace.toIsSchwartzSpace
  hE.exists_isCompact_subset_image_of_surjective_isSchwartz q hq hB

/-- **Bounded-set lifting for surjections from strict nuclear LF-spaces onto strict LF-spaces**:
specialization of `exists_isVonNBounded_subset_image_of_surjective_isSchwartz` to nuclear Fréchet
steps. -/
theorem IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_of_surjective_isNuclear
    [∀ k, IsNuclearSpace 𝕜 (E k)] [IsStrictLFSpace 𝕜 Q]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (q : L →L[𝕜] Q) (hq : Surjective q)
    {B : Set Q} (hB : IsVonNBounded 𝕜 B) :
    ∃ B' : Set L, IsVonNBounded 𝕜 B' ∧ B ⊆ q '' B' :=
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := hE.1
  have _ : ∀ k, IsSchwartzSpace 𝕜 (E k) := fun _ ↦ IsNuclearSpace.toIsSchwartzSpace
  hE.exists_isVonNBounded_subset_image_of_surjective_isSchwartz q hq hB

/-- **Compact lifting for strict LF-space quotients of strict Schwartz LF-spaces**: if `(E, f, ι)`
is a strict LF-space presentation of `L` with Schwartz Fréchet steps and `F ≤ L` is a closed
submodule such that `L ⧸ F` is a strict LF-space, then every von Neumann bounded subset of `L ⧸ F`
is contained in `F.mkQ '' K'` for some compact subset `K' ⊆ L`. -/
theorem IsStrictLFSpacePresentation.exists_isCompact_subset_image_mkQ_of_isSchwartz
    [∀ k, IsSchwartzSpace 𝕜 (E k)] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (F : Submodule 𝕜 L) [IsStrictLFSpace 𝕜 (L ⧸ F)]
    {B : Set (L ⧸ F)} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set L, IsCompact K' ∧ B ⊆ F.mkQ '' K' :=
  hE.exists_isCompact_subset_image_of_surjective_isSchwartz
    ⟨F.mkQ, F.continuous_mkQ⟩ F.mkQ_surjective hB

/-- **Bounded-set lifting for strict LF-space quotients of strict Schwartz LF-spaces**: every von
Neumann bounded subset of `L ⧸ F` lifts into the image of a von Neumann bounded subset of `L`. -/
theorem IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_mkQ_of_isSchwartz
    [∀ k, IsSchwartzSpace 𝕜 (E k)] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (F : Submodule 𝕜 L) [IsStrictLFSpace 𝕜 (L ⧸ F)]
    {B : Set (L ⧸ F)} (hB : IsVonNBounded 𝕜 B) :
    ∃ B' : Set L, IsVonNBounded 𝕜 B' ∧ B ⊆ F.mkQ '' B' :=
  hE.exists_isVonNBounded_subset_image_of_surjective_isSchwartz
    ⟨F.mkQ, F.continuous_mkQ⟩ F.mkQ_surjective hB

/-- **Compact lifting for strict LF-space quotients of strict nuclear LF-spaces**: specialization
to nuclear Fréchet steps. -/
theorem IsStrictLFSpacePresentation.exists_isCompact_subset_image_mkQ_of_isNuclear
    [∀ k, IsNuclearSpace 𝕜 (E k)] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (F : Submodule 𝕜 L) [IsStrictLFSpace 𝕜 (L ⧸ F)]
    {B : Set (L ⧸ F)} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set L, IsCompact K' ∧ B ⊆ F.mkQ '' K' :=
  hE.exists_isCompact_subset_image_of_surjective_isNuclear
    ⟨F.mkQ, F.continuous_mkQ⟩ F.mkQ_surjective hB

/-- **Bounded-set lifting for strict LF-space quotients of strict nuclear LF-spaces**:
specialization to nuclear Fréchet steps. -/
theorem IsStrictLFSpacePresentation.exists_isVonNBounded_subset_image_mkQ_of_isNuclear
    [∀ k, IsNuclearSpace 𝕜 (E k)] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hE : IsStrictLFSpacePresentation 𝕜 f ι) (F : Submodule 𝕜 L) [IsStrictLFSpace 𝕜 (L ⧸ F)]
    {B : Set (L ⧸ F)} (hB : IsVonNBounded 𝕜 B) :
    ∃ B' : Set L, IsVonNBounded 𝕜 B' ∧ B ⊆ F.mkQ '' B' :=
  hE.exists_isVonNBounded_subset_image_of_surjective_isNuclear
    ⟨F.mkQ, F.continuous_mkQ⟩ F.mkQ_surjective hB

end StrictLFQuotientBoundedLifting
