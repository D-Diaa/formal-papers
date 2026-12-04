/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearKernel
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.InductiveTensor

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.Multilinear
import TauCeti.Analysis.Normed.Module.HahnBanach

/-!
# Nuclear Fréchet Embedding Permanence and Exactness for Projective and Inductive Tensor Products

This module proves layerwise nuclear embedding permanence and short-exactness theorems for completed
projective and completed inductive tensor products over `[RCLike 𝕜]`, without requiring nuclearity
of the auxiliary factor:

1. **Left-nuclear projective tensor embedding permanence**: if `E₁` is nuclear and
   `u : E₁ →L[𝕜] E₂` is an injective topological homomorphism into a polynormable space `E₂`, then
   `CompletedProjectiveTensor.map u (id 𝕜 F)` is an injective topological homomorphism for any
   topological vector space `F`, together with symmetric right-nuclear and two-sided forms.
2. **Short exact sequence for a submodule of a nuclear space**: for any submodule `E₁ ≤ E₂` of a
   nuclear polynormable space `E₂` and any polynormable space `F`, the kernel of
   `map qE (id 𝕜 F) : E₂ ⊗̂_π F → (E₂ ⧸ E₁) ⊗̂_π F` equals the range of
   `map E₁.subtypeL (id 𝕜 F) : E₁ ⊗̂_π F → E₂ ⊗̂_π F`; when `E₂` and `F` are Fréchet and `E₁` is
   closed, `map qE (id 𝕜 F)` is an open surjective quotient map.
3. **Transport to `CompletedInductiveTensorProduct` on Fréchet spaces**: via Fréchet coincidence
   `CompletedInductiveTensorProduct.toProjectiveCLE` and symmetric swap
   `CompletedInductiveTensorProduct.commCLE`, the same embedding permanence and topological
   short-exactness theorems hold for `CompletedInductiveTensorProduct`.

## Main declarations

- `CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear`
- `CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_left_of_right_nuclear`
- `CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_of_left_nuclear`
- `CompletedProjectiveTensor.ker_map_mkQL_id_right_of_left_nuclear`
- `CompletedProjectiveTensor.isQuotientMap_map_mkQL_id_right`
- `CompletedInductiveTensorProduct.isInjectiveTopologicalHomomorphism_map_id_left_frechet`
- `CompletedInductiveTensorProduct.isInjectiveTopologicalHomomorphism_map_id_right_frechet`
- `CompletedInductiveTensorProduct.isInjectiveTopologicalHomomorphism_map_frechet`
- `CompletedInductiveTensorProduct.exact_of_closed_submodule_frechet`
- `CompletedInductiveTensorProduct.exact_of_closed_submodule_frechet_left`

## Source correspondence

- Coordinated GRH prerequisite Section C.2.3 (part 3/3, Subsection C.2.3.4):
  - Layerwise nuclear embedding permanence and short exact sequences for closed submodules of
    nuclear Fréchet spaces tensored with an arbitrary Fréchet space.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

namespace LocallyConvex

/-! ### Section 1: Left-nuclear projective tensor embedding permanence -/

private lemma injectiveTensor_comp_le_map_id
    {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜] [AddCommGroup E₁] [Module 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [AddCommGroup F] [Module 𝕜 F]
    (u : E₁ →ₗ[𝕜] E₂) (q : Seminorm 𝕜 E₂) (r : Seminorm 𝕜 F) (z : E₁ ⊗[𝕜] F) :
    ((q.comp u).injectiveTensor r) z ≤
      (q.injectiveTensor r) (TensorProduct.map u LinearMap.id z) := by
  let p : Seminorm 𝕜 E₁ := q.comp u
  rw [Seminorm.injectiveTensor_def,
    TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ _)]
  intro φ ψ hφ hψ
  let f₀ : p.Pre →L[𝕜] q.LocalQuotient :=
    (q.toLocalQuotient.comp (u.comp p.ofPre.toLinearMap)).mkContinuous 1 fun x ↦ by
      change ‖q.toLocalQuotient (u x.toCarrier)‖ ≤ 1 * ‖x‖
      rw [one_mul, Seminorm.norm_toLocalQuotient]; exact le_rfl
  let vCLM : p.LocalQuotient →L[𝕜] q.LocalQuotient :=
    SeparationQuotient.liftCLM f₀ fun x y hxy ↦ by
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      apply eq_of_sub_eq_zero; rw [← map_sub, ← norm_eq_zero]
      change ‖q.toLocalQuotient (u (x - y).toCarrier)‖ = 0
      rw [Seminorm.norm_toLocalQuotient]; exact hxy
  let v : p.LocalQuotient →ₗᵢ[𝕜] q.LocalQuotient := ⟨vCLM.toLinearMap, fun w ↦ by
    obtain ⟨x, rfl⟩ := p.surjective_toLocalQuotient w
    change ‖q.toLocalQuotient (u x)‖ = ‖p.toLocalQuotient x‖
    rw [Seminorm.norm_toLocalQuotient, Seminorm.norm_toLocalQuotient]; rfl⟩
  let φQ : StrongDual 𝕜 p.LocalQuotient := SeparationQuotient.liftCLM φ fun x y hxy ↦ by
    rw [Metric.inseparable_iff, dist_eq_norm] at hxy
    apply eq_of_sub_eq_zero; rw [← map_sub, ← norm_eq_zero]
    exact le_antisymm ((φ.le_opNorm _).trans_eq (by rw [hxy, mul_zero])) (norm_nonneg _)
  have hφQ_norm : ‖φQ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    obtain ⟨x, rfl⟩ := p.surjective_toLocalQuotient w
    change ‖φ (p.toPre x)‖ ≤ 1 * ‖p.toLocalQuotient x‖
    rw [one_mul, Seminorm.norm_toLocalQuotient]; refine (φ.le_opNorm _).trans ?_
    rw [Seminorm.norm_toPre]; exact mul_le_of_le_one_left (apply_nonneg p x) hφ
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := v.exists_extension_norm_eq φQ
  let Φ : StrongDual 𝕜 q.Pre := Ψ.comp (SeparationQuotient.mkCLM 𝕜 q.Pre)
  have hΦ_norm : ‖Φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]
    calc ‖Ψ (SeparationQuotient.mk y)‖ ≤ ‖Ψ‖ * ‖SeparationQuotient.mk y‖ := Ψ.le_opNorm _
      _ = ‖φQ‖ * ‖y‖ := by rw [hΨ_norm, SeparationQuotient.norm_mk]
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _
  have hΦ_apply : ∀ x : E₁, Φ (q.toPre (u x)) = φ (p.toPre x) := fun x ↦
    DFunLike.congr_fun hΨ_ext (p.toLocalQuotient x)
  have hcontract : TensorProduct.contractStrongDual 𝕜 p.Pre r.Pre
      (TensorProduct.congr p.toPre r.toPre z) φ =
      TensorProduct.contractStrongDual 𝕜 q.Pre r.Pre
        (TensorProduct.congr q.toPre r.toPre (TensorProduct.map u LinearMap.id z)) Φ := by
    induction z with | tmul x y => simp [hΦ_apply] | add a b ha hb => simp [ha, hb]
  rw [hcontract]
  exact ((TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ _)).mp
    le_rfl) Φ ψ hΦ_norm hψ

namespace CompletedProjectiveTensor

section LeftNuclearEmbeddingRightId

/-- **Left-nuclear projective tensor embedding permanence**: if `E₁` is nuclear, `E₂` is
polynormable, and `u : E₁ →L[𝕜] E₂` is an injective topological homomorphism, then
`map u (id 𝕜 F)` is an injective topological homomorphism for any topological vector space `F`. -/
theorem isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear
    {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsNuclearSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {u : E₁ →L[𝕜] E₂} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map u (ContinuousLinearMap.id 𝕜 F)).toLinearMap := by
  let T := map u (ContinuousLinearMap.id 𝕜 F)
  let famSrc : SeminormFamily 𝕜 (CompletedProjectiveTensor 𝕜 E₁ F) _ :=
    fun pr : {p : Seminorm 𝕜 E₁ // Continuous p} × {r : Seminorm 𝕜 F // Continuous r} ↦
      seminorm pr.1.2 pr.2.2
  let famDst : SeminormFamily 𝕜 (CompletedProjectiveTensor 𝕜 E₂ F) _ :=
    fun qr : {q : Seminorm 𝕜 E₂ // Continuous q} × {r : Seminorm 𝕜 F // Continuous r} ↦
      seminorm qr.1.2 qr.2.2
  have hws_comp : WithSeminorms (SeminormFamily.comp famDst T.toLinearMap) := by
    refine ((ProjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion : WithSeminorms famSrc).congr ?_ ?_
    · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
      have hqu : Continuous (q.comp u.toLinearMap) := hq.comp u.continuous
      refine ⟨{(⟨q.comp u.toLinearMap, hqu⟩, ⟨r, hr⟩)}, 1, fun z ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]; change seminorm hq hr (T z) ≤ seminorm hqu hr z
      simpa only [one_mul] using seminorm_map_le (p₁ := q.comp u.toLinearMap) (p₂ := q) hqu hq
        hr hr (f := u) (g := ContinuousLinearMap.id 𝕜 F) (C₁ := 1) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) z
    · rintro ⟨⟨p, hp⟩, ⟨r, hr⟩⟩
      obtain ⟨p', hp', _, C, hC, hpi⟩ :=
        IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor hp r
      obtain ⟨q', hq', hp'_le⟩ :=
        Seminorm.exists_le_comp_of_isInducing hp' hu.isEmbedding.isInducing
      refine ⟨{(⟨q', hq'⟩, ⟨r, hr⟩)}, C.toNNReal, fun z ↦ ?_⟩
      rw [Finset.sup_singleton]
      change seminorm hp hr z ≤ (C.toNNReal : ℝ) * seminorm hq' hr (T z)
      rw [Real.coe_toNNReal C hC]
      induction z using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_le (continuous_seminorm hp hr)
                (continuous_const.mul ((continuous_seminorm hq' hr).comp T.continuous))
      | ih a =>
        rw [map_coe, seminorm_coe, seminorm_coe, ProjectiveTensor.map_apply]
        calc (p.projectiveTensor r) a.toTensorProduct
            ≤ C * (p'.injectiveTensor r) a.toTensorProduct := hpi _
          _ ≤ C * ((q'.comp u.toLinearMap).injectiveTensor r) a.toTensorProduct :=
              mul_le_mul_of_nonneg_left
                (Seminorm.injectiveTensor_mono hp'_le le_rfl a.toTensorProduct) hC
          _ ≤ C * (q'.injectiveTensor r)
                (TensorProduct.map u.toLinearMap LinearMap.id a.toTensorProduct) :=
              mul_le_mul_of_nonneg_left (injectiveTensor_comp_le_map_id u.toLinearMap q' r _) hC
          _ ≤ C * (q'.projectiveTensor r)
                (TensorProduct.map u.toLinearMap LinearMap.id a.toTensorProduct) :=
              mul_le_mul_of_nonneg_left (Seminorm.injectiveTensor_le_projectiveTensor q' r _) hC
  have hind : Topology.IsInducing T := (LinearMap.isInducing_iff_withSeminorms_comp
    ((ProjectiveTensor.withSeminorms (𝕜 := 𝕜)).completion : WithSeminorms famDst)
    T.toLinearMap).mpr hws_comp
  exact ⟨T.continuous, ⟨hind, hind.injective⟩⟩

/-- **Right-nuclear projective tensor embedding permanence (symmetric form)**: if `F₁` is nuclear,
`F₂` is polynormable, and `v : F₁ →L[𝕜] F₂` is an injective topological homomorphism, then
`map (id 𝕜 E) v` is an injective topological homomorphism for any topological vector space `E`. -/
theorem isInjectiveTopologicalHomomorphism_map_id_left_of_right_nuclear
    {𝕜 E F₁ F₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [IsNuclearSpace 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [PolynormableSpace 𝕜 F₂]
    {v : F₁ →L[𝕜] F₂} (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map (ContinuousLinearMap.id 𝕜 E) v).toLinearMap := by
  rw [map_eq_commCLE_comp_map]
  exact LinearMap.IsInjectiveTopologicalHomomorphism.comp
    ⟨(commCLE 𝕜 F₂ E).continuous, (commCLE 𝕜 F₂ E).toHomeomorph.isEmbedding⟩
    ((isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear hv).comp
      ⟨(commCLE 𝕜 E F₁).continuous, (commCLE 𝕜 E F₁).toHomeomorph.isEmbedding⟩)

/-- **Two-sided projective tensor embedding permanence**: if `E₁` is nuclear and `u : E₁ →L[𝕜] E₂`,
`v : F₁ →L[𝕜] F₂` are injective topological homomorphisms into polynormable spaces `E₂, F₂`, then
`map u v` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map_of_left_nuclear
    {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [IsNuclearSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [PolynormableSpace 𝕜 F₂]
    {u : E₁ →L[𝕜] E₂} {v : F₁ →L[𝕜] F₂}
    (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap)
    (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism (map u v).toLinearMap := by
  rw [show map u v =
    (map u (ContinuousLinearMap.id 𝕜 F₂)).comp (map (ContinuousLinearMap.id 𝕜 E₁) v) by
    rw [← map_comp]; simp]
  exact (isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear hu).comp
    (isInjectiveTopologicalHomomorphism_map_id_left hv)

end LeftNuclearEmbeddingRightId

/-! ### Section 2: Short exact sequence for a closed subspace of a nuclear Fréchet space -/

private lemma isOpenMap_of_surjective_frechet {𝕜 E₁ F₁ : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
    (q : E₁ →L[𝕜] F₁) (hq : Function.Surjective q) : IsOpenMap q := by
  have := hE₁.isUniformAddGroup; have := hE₁.firstCountableTopology
  have := hE₁.t2Space; have := hE₁.completeSpace
  have := hF₁.isUniformAddGroup; have := hF₁.firstCountableTopology
  have := hF₁.t2Space; have := hF₁.baireSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E₁).continuousSMul
  have := (PolynormableSpace.withSeminorms 𝕜 F₁).continuousSMul
  let _ : Module ℝ E₁ := Module.restrictScalars ℝ 𝕜 E₁
  let _ : Module ℝ F₁ := Module.restrictScalars ℝ 𝕜 F₁
  have _ : IsScalarTower ℝ 𝕜 E₁ := IsScalarTower.restrictScalars ℝ 𝕜 E₁
  have _ : IsScalarTower ℝ 𝕜 F₁ := IsScalarTower.restrictScalars ℝ 𝕜 F₁
  have _ : LocallyConvexSpace ℝ E₁ := hE₁.locallyConvexSpace
  have _ : WebbedSpace 𝕜 E₁ := WebbedSpace.of_complete_firstCountable_polynormable
  exact q.isOpenMap_of_webbedSpace hq

section ProjectiveLeftNuclearExact

variable {𝕜 E₂ F : Type*} [RCLike 𝕜]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [PolynormableSpace 𝕜 E₂]
  [IsNuclearSpace 𝕜 E₂]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]

/-- **Projective tensor exactness for a submodule of a nuclear polynormable space**: if `E₁` is a
submodule of a nuclear polynormable space `E₂` and `F` is any polynormable space, then the kernel
of `map qE (id 𝕜 F) : E₂ ⊗̂_π F → (E₂ ⧸ E₁) ⊗̂_π F` equals the range of
`map E₁.subtypeL (id 𝕜 F) : E₁ ⊗̂_π F → E₂ ⊗̂_π F`. -/
theorem ker_map_mkQL_id_right_of_left_nuclear (E₁ : Submodule 𝕜 E₂) :
    let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    LinearMap.ker (map qE (ContinuousLinearMap.id 𝕜 F)).toLinearMap =
      LinearMap.range (map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F)).toLinearMap := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E₂
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have _ : IsNuclearSpace 𝕜 E₁ := IsNuclearSpace.submodule E₁
  let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
  let j := map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F)
  let q := map qE (ContinuousLinearMap.id 𝕜 F)
  refine le_antisymm (fun u hu ↦ ?_) (by
    rintro _ ⟨w, rfl⟩
    exact DFunLike.congr_fun (show q.comp j = 0 by
      simp only [q, j, ← map_comp]
      rw [show qE.comp E₁.subtypeL = 0 by
        ext ⟨x, hx⟩; exact (Submodule.Quotient.mk_eq_zero E₁).mpr hx, map_zero_left]) w)
  have hj_hom : LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap :=
    isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear
      ⟨continuous_subtype_val, Topology.IsEmbedding.subtypeVal⟩
  have hR_closed : IsClosed (LinearMap.range j.toLinearMap :
      Set (CompletedProjectiveTensor 𝕜 E₂ F)) := by
    simpa [LinearMap.coe_range] using hj_hom.isClosed_range_of_completeSpace
  by_contra huR
  obtain ⟨L, t, hRt, htu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    ((LinearMap.range j.toLinearMap).restrictScalars ℝ).convex hR_closed huR
  have hL_zero : ∀ w ∈ LinearMap.range j.toLinearMap, L w = 0 := fun w hw ↦ by
    by_contra hne
    have hlt := hRt _ ((LinearMap.range j.toLinearMap).smul_mem (((t + 1 : ℝ) : 𝕜) / L w) hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, RCLike.ofReal_re] at hlt; linarith
  have hLu_ne : L u ≠ 0 := fun h0 ↦ by
    have ht0 : (0 : ℝ) < t := by simpa using hRt 0 (Submodule.zero_mem _)
    rw [h0, map_zero] at htu; linarith
  let B : E₂ →ₗ[𝕜] F →ₗ[𝕜] 𝕜 := (tmul 𝕜 E₂ F).compr₂ L.toLinearMap
  have hB_ker : E₁ ≤ LinearMap.ker B := fun x hx ↦ by
    ext y; exact hL_zero _ ⟨tmul 𝕜 E₁ F ⟨x, hx⟩ y, by simp [j]⟩
  let Bbar : (E₂ ⧸ E₁) →ₗ[𝕜] F →ₗ[𝕜] 𝕜 := E₁.liftQ B hB_ker
  have hBbar_cont : Continuous fun z : (E₂ ⧸ E₁) × F ↦ Bbar z.1 z.2 := by
    have hpE₂ := PolynormableSpace.withSeminorms 𝕜 E₂
    have hpF := PolynormableSpace.withSeminorms 𝕜 F
    obtain ⟨s₁, s₂, C, hbound⟩ := TauCeti.exists_bilinearMap_seminorm_bound
      (fun p : {p : Seminorm 𝕜 E₂ // Continuous p} ↦ p.1)
      (fun r : {r : Seminorm 𝕜 F // Continuous r} ↦ r.1)
      hpE₂ hpF (normSeminorm 𝕜 𝕜) continuous_norm B
      (L.continuous.comp (continuous_tmul (𝕜 := 𝕜) (E := E₂) (F := F)))
    let p : Seminorm 𝕜 E₂ := s₁.sup fun p ↦ p.1
    let r : Seminorm 𝕜 F := s₂.sup fun r ↦ r.1
    let pQ : Seminorm 𝕜 (E₂ ⧸ E₁) := p.quotient E₁
    have hpQ_cont : Continuous pQ :=
      Seminorm.continuous_quotient (hpE₂.continuous_finsetSup_seminorm s₁) E₁
    have hr_cont : Continuous r := hpF.continuous_finsetSup_seminorm s₂
    have hBbar_le : ∀ v y, ‖Bbar v y‖ ≤ (C : ℝ) * pQ v * r y := fun v y ↦ by
      obtain ⟨x, rfl⟩ := E₁.mkQ_surjective v
      have hstep : ∀ w ∈ E₁, ‖B x y‖ ≤ (C : ℝ) * p (x + w) * r y := fun w hw ↦ by
        have hBw : B w y = 0 := by simpa using LinearMap.congr_fun (hB_ker hw) y
        have hadd : B (x + w) y = B x y := by rw [map_add, LinearMap.add_apply, hBw, add_zero]
        simpa only [hadd, coe_normSeminorm] using hbound (x + w) y
      change ‖B x y‖ ≤ (C : ℝ) * p.quotient E₁ (E₁.mkQ x) * r y
      rw [p.quotient_mkQ_eq_sInf E₁ x]
      by_cases hCr : (C : ℝ) * r y = 0
      · have h0 := hstep 0 E₁.zero_mem
        rw [add_zero, mul_right_comm, hCr, zero_mul] at h0
        rw [mul_right_comm, hCr, zero_mul]; exact h0
      · have hCr_pos : 0 < (C : ℝ) * r y :=
          lt_of_le_of_ne (mul_nonneg C.coe_nonneg (apply_nonneg r y)) (Ne.symm hCr)
        rw [mul_right_comm, mul_comm ((C : ℝ) * r y), ← div_le_iff₀ hCr_pos]
        refine le_csInf ⟨p (x + 0), 0, E₁.zero_mem, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        exact (div_le_iff₀ hCr_pos).mpr (by linarith [hstep w hw])
    rw [continuous_iff_continuousAt]
    rintro ⟨v₀, y₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hp1 : Continuous fun z : (E₂ ⧸ E₁) × F ↦ pQ (z.1 - v₀) :=
      hpQ_cont.comp (continuous_fst.sub continuous_const)
    have hr1 : Continuous fun z : (E₂ ⧸ E₁) × F ↦ r (z.2 - y₀) :=
      hr_cont.comp (continuous_snd.sub continuous_const)
    have haux : Continuous fun z : (E₂ ⧸ E₁) × F ↦
        (C : ℝ) * pQ (z.1 - v₀) * r (z.2 - y₀) + (C : ℝ) * pQ (z.1 - v₀) * r y₀ +
        (C : ℝ) * pQ v₀ * r (z.2 - y₀) :=
      (((continuous_const.mul hp1).mul hr1).add ((continuous_const.mul hp1).mul continuous_const)
        ).add ((continuous_const.mul continuous_const).mul hr1)
    have h0 : (C : ℝ) * pQ (v₀ - v₀) * r (y₀ - y₀) + (C : ℝ) * pQ (v₀ - v₀) * r y₀ +
        (C : ℝ) * pQ v₀ * r (y₀ - y₀) = 0 := by simp
    filter_upwards [(haux.tendsto (v₀, y₀)).eventually_lt_const (h0 ▸ hε)] with ⟨v, y⟩ hlt
    rw [dist_eq_norm, show Bbar v y - Bbar v₀ y₀ =
        Bbar (v - v₀) (y - y₀) + Bbar (v - v₀) y₀ + Bbar v₀ (y - y₀) by
      have : Bbar v y = Bbar ((v - v₀) + v₀) ((y - y₀) + y₀) := by simp
      rw [this]; simp only [map_add, LinearMap.add_apply]; abel]
    linarith [norm_add_le (Bbar (v - v₀) (y - y₀) + Bbar (v - v₀) y₀) (Bbar v₀ (y - y₀)),
      norm_add_le (Bbar (v - v₀) (y - y₀)) (Bbar (v - v₀) y₀),
      hBbar_le (v - v₀) (y - y₀), hBbar_le (v - v₀) y₀, hBbar_le v₀ (y - y₀)]
  have _ : PolynormableSpace 𝕜 (E₂ ⧸ E₁) := PolynormableSpace.quotient E₁
  let Lbar : CompletedProjectiveTensor 𝕜 (E₂ ⧸ E₁) F →L[𝕜] 𝕜 :=
    CompletedProjectiveTensor.liftContinuousBilin Bbar hBbar_cont
  have hcomp : Lbar.comp q = L := continuousLinearMap_ext fun x y ↦ by
    simp only [ContinuousLinearMap.comp_apply, q, map_tmul, ContinuousLinearMap.id_apply,
      Lbar, CompletedProjectiveTensor.liftContinuousBilin_tmul]; rfl
  exact hLu_ne (by rw [← hcomp, ContinuousLinearMap.comp_apply, show q u = 0 from hu, map_zero])

end ProjectiveLeftNuclearExact

section ProjectiveFrechetQuotient

variable {𝕜 E₂ F : Type*} [RCLike 𝕜]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]

/-- **Projective tensor quotient map permanence on Fréchet spaces**: for a closed submodule `E₁`
of a Fréchet space `E₂` and any Fréchet space `F`, the induced map
`map qE (id 𝕜 F) : E₂ ⊗̂_π F → (E₂ ⧸ E₁) ⊗̂_π F` is surjective, a topological quotient map, and
open. -/
theorem isQuotientMap_map_mkQL_id_right (E₁ : Submodule 𝕜 E₂) (hE₁ : IsClosed (E₁ : Set E₂)) :
    let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    Function.Surjective (map qE (ContinuousLinearMap.id 𝕜 F)) ∧
      Topology.IsQuotientMap (map qE (ContinuousLinearMap.id 𝕜 F)) ∧
      IsOpenMap (map qE (ContinuousLinearMap.id 𝕜 F)) := by
  have := hE₂.isUniformAddGroup
  let _ : UniformSpace (E₂ ⧸ E₁) := IsTopologicalAddGroup.rightUniformSpace (E₂ ⧸ E₁)
  have _ : IsFrechetSpace 𝕜 (E₂ ⧸ E₁) := IsFrechetSpace.quotient E₁ hE₁
  have _ : IsFrechetSpace 𝕜 (CompletedProjectiveTensor 𝕜 E₂ F) :=
    IsFrechetSpace.completedProjectiveTensor
  have _ : IsFrechetSpace 𝕜 (CompletedProjectiveTensor 𝕜 (E₂ ⧸ E₁) F) :=
    IsFrechetSpace.completedProjectiveTensor
  let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
  let q := map qE (ContinuousLinearMap.id 𝕜 F)
  have hsurj : Function.Surjective q := surjective_map_mkQL_id_right E₁ hE₁
  have hopen : IsOpenMap q := isOpenMap_of_surjective_frechet q hsurj
  exact ⟨hsurj, hopen.isQuotientMap q.continuous hsurj, hopen⟩

end ProjectiveFrechetQuotient

end CompletedProjectiveTensor

/-! ### Section 3: Transport to `CompletedInductiveTensorProduct` on Fréchet spaces -/

namespace CompletedInductiveTensorProduct

private lemma map_eq_toProjectiveCLE_symm_comp_map
    {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [hF₂ : IsFrechetSpace 𝕜 F₂]
    (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    have := hE₁.isUniformAddGroup; have := hE₂.isUniformAddGroup
    have := hF₁.isUniformAddGroup; have := hF₂.isUniformAddGroup
    map f g = (toProjectiveCLE (𝕜 := 𝕜) (E := E₂) (F := F₂)).symm.toContinuousLinearMap.comp
      ((CompletedProjectiveTensor.map f g).comp
        (toProjectiveCLE (𝕜 := 𝕜) (E := E₁) (F := F₁)).toContinuousLinearMap) := by
  have := hE₁.isUniformAddGroup; have := hE₂.isUniformAddGroup
  have := hF₁.isUniformAddGroup; have := hF₂.isUniformAddGroup
  exact continuousLinearMap_ext fun _ _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_tmul,
      toProjectiveCLE_tmul, CompletedProjectiveTensor.map_tmul, toProjectiveCLE_symm_tmul]

private lemma isInjectiveTopologicalHomomorphism_conj_of_cle
    {𝕜 A A' B B' : Type*} [SeminormedRing 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup A'] [Module 𝕜 A'] [TopologicalSpace A']
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B]
    [AddCommGroup B'] [Module 𝕜 B'] [TopologicalSpace B']
    (e₁ : A ≃L[𝕜] A') (e₂ : B ≃L[𝕜] B') {j : A →L[𝕜] B} {j' : A' →L[𝕜] B'}
    (hj_eq : j = e₂.symm.toContinuousLinearMap.comp (j'.comp e₁.toContinuousLinearMap))
    (hj' : LinearMap.IsInjectiveTopologicalHomomorphism j'.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap := by
  rw [hj_eq]
  exact LinearMap.IsInjectiveTopologicalHomomorphism.comp
    ⟨e₂.symm.continuous, e₂.symm.toHomeomorph.isEmbedding⟩
    (hj'.comp ⟨e₁.continuous, e₁.toHomeomorph.isEmbedding⟩)

private lemma exact_conj_of_cle
    {𝕜 A A' B B' C C' : Type*} [SeminormedRing 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup A'] [Module 𝕜 A'] [TopologicalSpace A']
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B]
    [AddCommGroup B'] [Module 𝕜 B'] [TopologicalSpace B']
    [AddCommGroup C] [Module 𝕜 C] [TopologicalSpace C]
    [AddCommGroup C'] [Module 𝕜 C'] [TopologicalSpace C']
    (e₁ : A ≃L[𝕜] A') (e₂ : B ≃L[𝕜] B') (e₃ : C ≃L[𝕜] C')
    {j : A →L[𝕜] B} {j' : A' →L[𝕜] B'} {q : B →L[𝕜] C} {q' : B' →L[𝕜] C'}
    (hj_eq : j = e₂.symm.toContinuousLinearMap.comp (j'.comp e₁.toContinuousLinearMap))
    (hq_eq : q = e₃.symm.toContinuousLinearMap.comp (q'.comp e₂.toContinuousLinearMap))
    (hj' : LinearMap.IsInjectiveTopologicalHomomorphism j'.toLinearMap)
    (hclosed' : IsClosed (Set.range j')) (hsurj' : Function.Surjective q')
    (hquot' : Topology.IsQuotientMap q') (hopen' : IsOpenMap q')
    (hexact' : LinearMap.range j'.toLinearMap = LinearMap.ker q'.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  refine ⟨isInjectiveTopologicalHomomorphism_conj_of_cle e₁ e₂ hj_eq hj', ?_, ?_, ?_, ?_, ?_⟩
  · have hrange : Set.range j = e₂.symm '' Set.range j' := by
      rw [hj_eq]; change Set.range (e₂.symm ∘ j' ∘ e₁) = e₂.symm '' Set.range j'
      rw [Set.range_comp, Set.range_comp, e₁.surjective.range_eq, Set.image_univ]
    exact hrange ▸ e₂.symm.toHomeomorph.isClosedMap _ hclosed'
  · rw [hq_eq]; exact e₃.symm.surjective.comp (hsurj'.comp e₂.surjective)
  · rw [hq_eq]
    exact e₃.symm.toHomeomorph.isQuotientMap.comp (hquot'.comp e₂.toHomeomorph.isQuotientMap)
  · rw [hq_eq]
    exact e₃.symm.toHomeomorph.isOpenMap.comp (hopen'.comp e₂.toHomeomorph.isOpenMap)
  · ext u; constructor
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker]; change q (j a) = 0; rw [hj_eq, hq_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [show q' (j' (e₁ a)) = 0 from show j' (e₁ a) ∈ LinearMap.ker q'.toLinearMap from
        hexact' ▸ ⟨e₁ a, rfl⟩, map_zero]
    · intro hu
      have hq0 : q u = 0 := hu; rw [hq_eq] at hq0
      have hq'0 : q' (e₂ u) = 0 := e₃.symm.injective (hq0.trans (map_zero e₃.symm).symm)
      obtain ⟨a', ha'⟩ : e₂ u ∈ LinearMap.range j'.toLinearMap := hexact'.symm ▸ hq'0
      refine ⟨e₁.symm a', ?_⟩
      change j (e₁.symm a') = u; rw [hj_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      exact e₂.injective (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact ha')

section FrechetInductiveEmbedding

/-- **Inductive tensor embedding permanence (left nuclear Fréchet factor)**: if `E` is nuclear
Fréchet and `v : F₁ →L[𝕜] F₂` is an injective topological homomorphism between Fréchet spaces, then
`CompletedInductiveTensorProduct.map (id 𝕜 E) v` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map_id_left_frechet
    {𝕜 E F₁ F₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [hF₂ : IsFrechetSpace 𝕜 F₂]
    {v : F₁ →L[𝕜] F₂} (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    have := hE.isUniformAddGroup; have := hF₁.isUniformAddGroup; have := hF₂.isUniformAddGroup
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map (ContinuousLinearMap.id 𝕜 E) v).toLinearMap := by
  dsimp only
  have := hE.isUniformAddGroup; have := hF₁.isUniformAddGroup; have := hF₂.isUniformAddGroup
  exact isInjectiveTopologicalHomomorphism_conj_of_cle
    (toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F₁)) (toProjectiveCLE (𝕜 := 𝕜) (E := E) (F := F₂))
    (map_eq_toProjectiveCLE_symm_comp_map (ContinuousLinearMap.id 𝕜 E) v)
    (CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_left hv)

/-- **Inductive tensor embedding permanence (left nuclear Fréchet morphism)**: if `E₁` is nuclear
Fréchet, `E₂` and `F` are Fréchet, and `u : E₁ →L[𝕜] E₂` is an injective topological homomorphism,
then `CompletedInductiveTensorProduct.map u (id 𝕜 F)` is an injective topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map_id_right_frechet
    {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
    [IsNuclearSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    {u : E₁ →L[𝕜] E₂} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    have := hE₁.isUniformAddGroup; have := hE₂.isUniformAddGroup; have := hF.isUniformAddGroup
    LinearMap.IsInjectiveTopologicalHomomorphism
      (map u (ContinuousLinearMap.id 𝕜 F)).toLinearMap := by
  dsimp only
  have := hE₁.isUniformAddGroup; have := hE₂.isUniformAddGroup; have := hF.isUniformAddGroup
  exact isInjectiveTopologicalHomomorphism_conj_of_cle
    (toProjectiveCLE (𝕜 := 𝕜) (E := E₁) (F := F)) (toProjectiveCLE (𝕜 := 𝕜) (E := E₂) (F := F))
    (map_eq_toProjectiveCLE_symm_comp_map u (ContinuousLinearMap.id 𝕜 F))
    (CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear hu)

/-- **Two-sided inductive tensor embedding permanence on Fréchet spaces**: if `E₁` is nuclear
Fréchet, `E₂, F₁, F₂` are Fréchet, and `u : E₁ →L[𝕜] E₂`, `v : F₁ →L[𝕜] F₂` are injective
topological homomorphisms, then `CompletedInductiveTensorProduct.map u v` is an injective
topological homomorphism. -/
theorem isInjectiveTopologicalHomomorphism_map_frechet
    {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace 𝕜 E₁]
    [IsNuclearSpace 𝕜 E₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [UniformSpace F₂] [hF₂ : IsFrechetSpace 𝕜 F₂]
    {u : E₁ →L[𝕜] E₂} {v : F₁ →L[𝕜] F₂}
    (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap)
    (hv : LinearMap.IsInjectiveTopologicalHomomorphism v.toLinearMap) :
    have := hE₁.isUniformAddGroup; have := hE₂.isUniformAddGroup
    have := hF₁.isUniformAddGroup; have := hF₂.isUniformAddGroup
    LinearMap.IsInjectiveTopologicalHomomorphism (map u v).toLinearMap := by
  dsimp only
  have := hE₁.isUniformAddGroup; have := hE₂.isUniformAddGroup
  have := hF₁.isUniformAddGroup; have := hF₂.isUniformAddGroup
  exact isInjectiveTopologicalHomomorphism_conj_of_cle
    (toProjectiveCLE (𝕜 := 𝕜) (E := E₁) (F := F₁)) (toProjectiveCLE (𝕜 := 𝕜) (E := E₂) (F := F₂))
    (map_eq_toProjectiveCLE_symm_comp_map u v)
    (CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_of_left_nuclear hu hv)

end FrechetInductiveEmbedding

section FrechetInductiveExactness

variable {𝕜 E₂ F : Type*} [RCLike 𝕜]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂]
  [IsNuclearSpace 𝕜 E₂]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]

/-- **Short exactness of `CompletedInductiveTensorProduct` for a closed submodule of a nuclear
Fréchet space**: for a closed submodule `E₁ ≤ E₂` of a nuclear Fréchet space `E₂` and any Fréchet
space `F`, the sequence `0 → E₁ ⊗̂_ι F → E₂ ⊗̂_ι F → (E₂ ⧸ E₁) ⊗̂_ι F → 0` is topologically exact,
with closed-range embedding on the left and open quotient surjection on the right. -/
theorem exact_of_closed_submodule_frechet (E₁ : Submodule 𝕜 E₂) (hE₁ : IsClosed (E₁ : Set E₂)) :
    have := hE₂.isUniformAddGroup; have := hF.isUniformAddGroup
    let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    let j := map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F)
    let q := map qE (ContinuousLinearMap.id 𝕜 F)
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  dsimp only
  have := hE₂.isUniformAddGroup; have := hF.isUniformAddGroup
  have _ : IsFrechetSpace 𝕜 E₁ := hE₂.submodule_of_isClosed hE₁
  have _ : IsNuclearSpace 𝕜 E₁ := IsNuclearSpace.submodule E₁
  let _ : UniformSpace (E₂ ⧸ E₁) := IsTopologicalAddGroup.rightUniformSpace (E₂ ⧸ E₁)
  have _ : IsFrechetSpace 𝕜 (E₂ ⧸ E₁) := IsFrechetSpace.quotient E₁ hE₁
  let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
  have hj' : LinearMap.IsInjectiveTopologicalHomomorphism
      (CompletedProjectiveTensor.map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F)).toLinearMap :=
    CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_right_of_left_nuclear
      ⟨continuous_subtype_val, Topology.IsEmbedding.subtypeVal⟩
  obtain ⟨hsurj', hquot', hopen'⟩ :=
    CompletedProjectiveTensor.isQuotientMap_map_mkQL_id_right (F := F) E₁ hE₁
  exact exact_conj_of_cle
    (toProjectiveCLE (𝕜 := 𝕜) (E := E₁) (F := F)) (toProjectiveCLE (𝕜 := 𝕜) (E := E₂) (F := F))
    (toProjectiveCLE (𝕜 := 𝕜) (E := E₂ ⧸ E₁) (F := F))
    (map_eq_toProjectiveCLE_symm_comp_map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F))
    (map_eq_toProjectiveCLE_symm_comp_map qE (ContinuousLinearMap.id 𝕜 F))
    hj' hj'.isClosed_range_of_completeSpace hsurj' hquot' hopen'
    (CompletedProjectiveTensor.ker_map_mkQL_id_right_of_left_nuclear (F := F) E₁).symm

/-- **Symmetric short exactness of `CompletedInductiveTensorProduct` on the left factor**: for a
closed submodule `E₁ ≤ E₂` of a nuclear Fréchet space `E₂` and any Fréchet space `F`, the sequence
`0 → F ⊗̂_ι E₁ → F ⊗̂_ι E₂ → F ⊗̂_ι (E₂ ⧸ E₁) → 0` is topologically exact. -/
theorem exact_of_closed_submodule_frechet_left (E₁ : Submodule 𝕜 E₂)
    (hE₁ : IsClosed (E₁ : Set E₂)) :
    have := hE₂.isUniformAddGroup; have := hF.isUniformAddGroup
    let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    let j := map (ContinuousLinearMap.id 𝕜 F) E₁.subtypeL
    let q := map (ContinuousLinearMap.id 𝕜 F) qE
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  dsimp only
  have := hE₂.isUniformAddGroup; have := hF.isUniformAddGroup
  let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
  obtain ⟨hj', hclosed', hsurj', hquot', hopen', hexact'⟩ :=
    exact_of_closed_submodule_frechet (F := F) E₁ hE₁
  exact exact_conj_of_cle (commCLE 𝕜 F E₁) (commCLE 𝕜 F E₂) (commCLE 𝕜 F (E₂ ⧸ E₁))
    (continuousLinearMap_ext fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, commCLE_symm_eq,
        map_tmul, commCLE_tmul])
    (continuousLinearMap_ext fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, commCLE_symm_eq,
        map_tmul, commCLE_tmul])
    hj' hclosed' hsurj' hquot' hopen' hexact'

end FrechetInductiveExactness

end CompletedInductiveTensorProduct

end LocallyConvex
