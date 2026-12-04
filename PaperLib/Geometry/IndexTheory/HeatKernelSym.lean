/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HeatKernelProps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hodge-Star Commutation and Symmetry of the Heat Kernel

Building on the uniqueness, `C^∞` regularity, and semigroup properties in `HeatKernelProps.lean`,
this module proves the two symmetry identities of `heatOp C` and `formHeatKernel C`:

1. **Hodge-star commutation**: `⋆ (heatOp C t α) = heatOp C t (⋆ α)` and
   `(formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x y) =`
   `(formHeatKernel C t x y).comp (formHodgeStarCLMFormKernelOps o y)`.
2. **Symmetry / self-adjointness**: `∫ ⟨heatOp C t α, β⟩ = ∫ ⟨α, heatOp C t β⟩` and
   `formKernelAdjoint (formHeatKernel C t x y) = formHeatKernel C t y x`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

section HeatKernelSymmetry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-! ### 1. Hodge-star commutation -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- `formNorm` is preserved by the pointwise Hodge star `formHodgeStarCLMFormKernelOps`. -/
private theorem formNorm_hodgeStar (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (formHodgeStarCLMFormKernelOps o x v) =
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) v := by
  have hsq : (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (formHodgeStarCLMFormKernelOps o x v)) ^ 2 =
      (formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) v) ^ 2 := by
    rw [formNorm_sq, formNorm_sq, alternatingFormInner_apply_left,
      formKernelAdjoint_formHodgeStarCLM, ← ContinuousLinearMap.comp_apply,
      formHodgeStarCLM_comp_self, ContinuousLinearMap.id_apply]
  have hnn1 := formNorm_nonneg (2 * k) (formHodgeStarCLMFormKernelOps o x v)
  have hnn2 := formNorm_nonneg (2 * k) v
  nlinarith

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The middle-degree Hodge star preserves `C^n` regularity for any `n ≤ ∞`. -/
theorem isSmoothForm_hodgeStar_mid {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k)))
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) n α) :
    IsSmoothForm 𝓘(ℝ, E) n (RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  have hle : n + 1 ≤ ∞ := by
    cases n with
    | top => exact absurd hn (by simp)
    | coe a => cases a with | top => simp | coe _ => simp
  let _ : IsManifold 𝓘(ℝ, E) (n + 1) M := IsManifold.of_le hle
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le hn
  exact IsSmoothForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) hα

/-- **Operator Hodge-star commutation**: `⋆ (heatOp C t α) = heatOp C t (⋆ α)`. -/
theorem hodgeStar_heatOp (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) (heatOp C t α) =
      heatOp C t (RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α) := by
  let hkk : 2 * k + 2 * k = 4 * k := by omega
  let N₀ : ℕ := 2 * k + 3
  have hαs : IsSmoothForm 𝓘(ℝ, E) 0 (RoughForm.hodgeStar o hkk α) :=
    isSmoothForm_hodgeStar_mid (by simp) o hα
  let u : ℝ → RoughForm 𝓘(ℝ, E) M ℝ (2 * k) := fun s ↦
    RoughForm.hodgeStar o hkk (heatOp C s α) - heatOp C s (RoughForm.hodgeStar o hkk α)
  have hu_sm : ∀ {s : ℝ}, 0 < s → IsSmoothForm 𝓘(ℝ, E) 2 (u s) := fun {s} hs ↦
    isSmoothForm_sub_mid
      (isSmoothForm_hodgeStar_mid (by simp) o ((isSmoothForm_heatOp hk C hs hα).of_le (by simp)))
      ((isSmoothForm_heatOp hk C hs hαs).of_le (by simp))
  have hu_pde : ∀ {s : ℝ}, 0 < s → ∀ x : M,
      HasDerivAt (fun τ ↦ u τ x) (-roughMidLaplacian hk o (u s) x) s := fun {s} hs x ↦ by
    have h1_base := hasDerivAt_heatOpApprox hk C (le_refl N₀) hs hα x
    have h1 := (formHodgeStarCLMFormKernelOps o x).hasFDerivAt.comp_hasDerivAt s h1_base
    have h1_eq : (fun τ ↦ formHodgeStarCLMFormKernelOps o x (heatOpApprox C N₀ τ α x)) =
        fun τ ↦ RoughForm.hodgeStar o hkk (heatOp C τ α) x :=
      funext fun τ ↦ formHodgeStarCLM_apply_form_kernel_ops o x (heatOp C τ α)
    have h1_d : formHodgeStarCLMFormKernelOps o x
          (-roughMidLaplacian hk o (heatOpApprox C N₀ s α) x) =
        -roughMidLaplacian hk o (RoughForm.hodgeStar o hkk (heatOp C s α)) x := by
      rw [← heatOp_eq C s α, map_neg,
        formHodgeStarCLM_apply_form_kernel_ops o x (roughMidLaplacian hk o (heatOp C s α))]
      exact congrArg (fun f : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) ↦ -f x)
        (hodgeStar_roughMidLaplacian hk o (heatOp C s α))
    dsimp only [Function.comp_def] at h1
    rw [h1_eq, h1_d] at h1
    have h2 := hasDerivAt_heatOpApprox hk C (le_refl N₀) hs hαs x
    have hsm1 : IsSmoothForm 𝓘(ℝ, E) 2 (RoughForm.hodgeStar o hkk (heatOp C s α)) :=
      isSmoothForm_hodgeStar_mid (by simp) o ((isSmoothForm_heatOp hk C hs hα).of_le (by simp))
    have hsm2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s (RoughForm.hodgeStar o hkk α)) :=
      (isSmoothForm_heatOp hk C hs hαs).of_le (by simp)
    have hlap : roughMidLaplacian hk o (u s) x =
        roughMidLaplacian hk o (RoughForm.hodgeStar o hkk (heatOp C s α)) x -
          roughMidLaplacian hk o (heatOp C s (RoughForm.hodgeStar o hkk α)) x := by
      have hsub : u s = RoughForm.hodgeStar o hkk (heatOp C s α) +
          (-1 : ℝ) • heatOp C s (RoughForm.hodgeStar o hkk α) := by
        funext z; simp [u, sub_eq_add_neg]
      rw [hsub, roughMidLaplacian_add hk o hsm1 (hsm2.smul (-1)),
        roughMidLaplacian_smul hk o, Pi.add_apply, Pi.smul_apply, neg_one_smul]
      abel
    have hd := h1.sub h2
    have hEq_d : -roughMidLaplacian hk o (RoughForm.hodgeStar o hkk (heatOp C s α)) x -
        -roughMidLaplacian hk o (heatOpApprox C N₀ s (RoughForm.hodgeStar o hkk α)) x =
        -roughMidLaplacian hk o (u s) x := by
      rw [← heatOp_eq C s _, hlap]; abel
    rw [hEq_d] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hu_bd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₁ t₂, ∀ x : M,
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) ≤ B ∧
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (roughMidLaplacian hk o (u s) x) ≤ B := by
    intro t₁ t₂ ht₁ ht₁₂
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) ht₁ ht₁₂ hα
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) ht₁ ht₁₂ hαs
    refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hsm1 : IsSmoothForm 𝓘(ℝ, E) 2 (RoughForm.hodgeStar o hkk (heatOp C s α)) :=
      isSmoothForm_hodgeStar_mid (by simp) o ((isSmoothForm_heatOp hk C hs_pos hα).of_le (by simp))
    have hsm2 : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s (RoughForm.hodgeStar o hkk α)) :=
      (isSmoothForm_heatOp hk C hs_pos hαs).of_le (by simp)
    refine ⟨?_, ?_⟩
    · have htr : u s x = RoughForm.hodgeStar o hkk (heatOp C s α) x +
          (-heatOp C s (RoughForm.hodgeStar o hkk α) x) := by simp [u, sub_eq_add_neg]
      rw [htr]
      refine (formNorm_add_le (2 * k) _ _).trans ?_
      rw [← formHodgeStarCLM_apply_form_kernel_ops o x, formNorm_hodgeStar, formNorm_neg]
      exact add_le_add (hB₁ s hs x).1 (hB₂ s hs x).1
    · have hlap : roughMidLaplacian hk o (u s) x =
          RoughForm.hodgeStar o hkk (roughMidLaplacian hk o (heatOp C s α)) x +
            (-roughMidLaplacian hk o (heatOp C s (RoughForm.hodgeStar o hkk α)) x) := by
        have hsub : u s = RoughForm.hodgeStar o hkk (heatOp C s α) +
            (-1 : ℝ) • heatOp C s (RoughForm.hodgeStar o hkk α) := by
          funext z; simp [u, sub_eq_add_neg]
        rw [hsub, roughMidLaplacian_add hk o hsm1 (hsm2.smul (-1)),
          roughMidLaplacian_smul hk o, Pi.add_apply, Pi.smul_apply, neg_one_smul,
          ← hodgeStar_roughMidLaplacian hk o (heatOp C s α)]
      rw [hlap]
      refine (formNorm_add_le (2 * k) _ _).trans ?_
      rw [← formHodgeStarCLM_apply_form_kernel_ops o x, formNorm_hodgeStar, formNorm_neg, heatOp_eq,
        heatOp_eq]
      exact add_le_add (hB₁ s hs x).2 (hB₂ s hs x).2
  have hu_init : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (u s x) < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_heatOpApprox C (N := N₀)
      (by omega) (by omega) hα (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_approx_id_heatOpApprox C (N := N₀)
      (by omega) (by omega) hαs (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs x ↦ ?_⟩
    have hsplit : u s x =
        (RoughForm.hodgeStar o hkk (heatOp C s α) x - RoughForm.hodgeStar o hkk α x) +
          -(heatOp C s (RoughForm.hodgeStar o hkk α) x - RoughForm.hodgeStar o hkk α x) := by
      simp [u]
    rw [hsplit]
    have h1 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (RoughForm.hodgeStar o hkk (heatOp C s α) x - RoughForm.hodgeStar o hkk α x) < ε / 2 := by
      rw [← formHodgeStarCLM_apply_form_kernel_ops o x (heatOp C s α),
        ← formHodgeStarCLM_apply_form_kernel_ops o x α,
        ← map_sub, formNorm_hodgeStar]
      exact hδ₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ x
    have h2 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C s (RoughForm.hodgeStar o hkk α) x - RoughForm.hodgeStar o hkk α x) < ε / 2 :=
      hδ₂ s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ x
    calc formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((RoughForm.hodgeStar o hkk (heatOp C s α) x - RoughForm.hodgeStar o hkk α x) +
              -(heatOp C s (RoughForm.hodgeStar o hkk α) x - RoughForm.hodgeStar o hkk α x))
        ≤ formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (RoughForm.hodgeStar o hkk (heatOp C s α) x - RoughForm.hodgeStar o hkk α x) +
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (-(heatOp C s (RoughForm.hodgeStar o hkk α) x - RoughForm.hodgeStar o hkk α x)) :=
          formNorm_add_le (2 * k) _ _
      _ = formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (RoughForm.hodgeStar o hkk (heatOp C s α) x - RoughForm.hodgeStar o hkk α x) +
            formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C s (RoughForm.hodgeStar o hkk α) x - RoughForm.hodgeStar o hkk α x) := by
          rw [formNorm_neg]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact sub_eq_zero.mp (eq_zero_of_heat_solution hk hu_sm hu_pde hu_bd hu_init ht)

/-- **Kernel Hodge-star commutation**:
`(formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x y) =`
`(formHeatKernel C t x y).comp (formHodgeStarCLMFormKernelOps o y)`. -/
theorem formHodgeStarCLM_comp_heatKernel (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    (formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x y) =
      (formHeatKernel C t x y).comp (formHodgeStarCLMFormKernelOps o y) := by
  let hkk : 2 * k + 2 * k = 4 * k := by omega
  let N₀ : ℕ := 2 * k + 3
  refine eq_of_integral_apply_eq C
    (A := fun z ↦ (formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x z))
    (B := fun z ↦ (formHeatKernel C t x z).comp (formHodgeStarCLMFormKernelOps o z)) ?_ ?_ ?_ y
  · intro β hβ
    have hfun :
        (fun z ↦ ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x z)) (β z)) =
        fun z ↦ formHodgeStarCLMFormKernelOps o x (heatKernelApprox C N₀ t x z (β z)) :=
      funext fun z ↦ by rw [ContinuousLinearMap.comp_apply]; rfl
    rw [hfun]
    exact (formHodgeStarCLMFormKernelOps o x).continuous.comp
      (continuous_heatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht
        (hβ.of_le (by simp)) x)
  · intro β hβ
    have hβs : IsSmoothForm 𝓘(ℝ, E) 0 (RoughForm.hodgeStar o hkk β) :=
      (isSmoothForm_hodgeStar_mid le_rfl o hβ).of_le (by simp)
    have hEq : (fun z ↦ ((formHeatKernel C t x z).comp (formHodgeStarCLMFormKernelOps o z)) (β z)) =
        fun z ↦ heatKernelApprox C N₀ t x z (RoughForm.hodgeStar o hkk β z) :=
      funext fun z ↦ by
        rw [ContinuousLinearMap.comp_apply, formHodgeStarCLM_apply_form_kernel_ops]
        rfl
    rw [hEq]
    exact continuous_heatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht hβs x
  · intro α hα
    have hα0 : IsSmoothForm 𝓘(ℝ, E) 0 α := hα.of_le (by simp)
    have hop := congr_fun (hodgeStar_heatOp hk C ht hα0) x
    have hint := integrable_heatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht hα0 x
    have hlhs : ∫ z, ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x z)) (α z)
          ∂riemannianVolume 𝓘(ℝ, E) M =
        formHodgeStarCLMFormKernelOps o x (heatOp C t α x) := by
      have hfun :
          (fun z ↦ ((formHodgeStarCLMFormKernelOps o x).comp (formHeatKernel C t x z)) (α z)) =
          fun z ↦ formHodgeStarCLMFormKernelOps o x (heatKernelApprox C N₀ t x z (α z)) :=
        funext fun z ↦ by rw [ContinuousLinearMap.comp_apply]; rfl
      rw [hfun]
      exact (formHodgeStarCLMFormKernelOps o x).integral_comp_comm hint
    have hrhs : ∫ z, ((formHeatKernel C t x z).comp (formHodgeStarCLMFormKernelOps o z)) (α z)
          ∂riemannianVolume 𝓘(ℝ, E) M =
        heatOp C t (RoughForm.hodgeStar o hkk α) x := by
      change _ = ∫ z, heatKernelApprox C N₀ t x z (RoughForm.hodgeStar o hkk α z)
        ∂riemannianVolume 𝓘(ℝ, E) M
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        change formHeatKernel C t x z (formHodgeStarCLMFormKernelOps o z (α z)) =
          formHeatKernel C t x z (RoughForm.hodgeStar o hkk α z)
        rw [formHodgeStarCLM_apply_form_kernel_ops])
    rw [hlhs, hrhs, formHodgeStarCLM_apply_form_kernel_ops]
    exact hop

/-! ### 2. `L²` and pointwise symmetry -/

/-- **Operator `L²` symmetry**: `∫ ⟨heatOp C t α, β⟩ dV = ∫ ⟨α, heatOp C t β⟩ dV`. -/
theorem integral_inner_heatOp_comm (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C t α x) (β x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (α x) (heatOp C t β x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  let N₀ : ℕ := 2 * k + 3
  let g : ℝ → ℝ := fun s ↦
    ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (heatOp C s α x) (heatOp C (t - s) β x) ∂μ
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g 0 s := fun s hs ↦ by
    let δ : ℝ := min s (t - s) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hs.1 (sub_pos.mpr hs.2))
    have hball_sub1 : ∀ τ ∈ Metric.ball s δ, τ ∈ Set.Icc (s - δ) (s + δ) := fun τ hτ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; exact ⟨by linarith, by linarith⟩
    have hball_sub2 : ∀ τ ∈ Metric.ball s δ, t - τ ∈ Set.Icc (t - s - δ) (t - s + δ) :=
      fun τ hτ ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; exact ⟨by linarith, by linarith⟩
    have hs1_pos : 0 < s - δ := by
      have : δ ≤ s / 2 := by dsimp only [δ]; linarith [min_le_left s (t - s)]
      linarith [hs.1]
    have hs2_pos : 0 < t - s - δ := by
      have : δ ≤ (t - s) / 2 := by dsimp only [δ]; linarith [min_le_right s (t - s)]
      linarith [hs.2]
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) hs1_pos (by linarith : s - δ ≤ s + δ) hα
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) hs2_pos (by linarith : t - s - δ ≤ t - s + δ) hβ
    let F : ℝ → M → ℝ := fun τ x ↦
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C τ α x) (heatOp C (t - τ) β x)
    let F' : ℝ → M → ℝ := fun τ x ↦
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (-roughMidLaplacian hk o (heatOp C τ α) x) (heatOp C (t - τ) β x) +
      alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C τ α x) (roughMidLaplacian hk o (heatOp C (t - τ) β) x)
    have hF_meas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (F τ) μ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with τ hτ
      have hτ1 : 0 < τ := hs1_pos.trans_le (hball_sub1 τ hτ).1
      have hτ2 : 0 < t - τ := hs2_pos.trans_le (hball_sub2 τ hτ).1
      exact (continuous_alternatingFormInner
        ((isSmoothForm_heatOp hk C hτ1 hα).of_le (by simp))
        ((isSmoothForm_heatOp hk C hτ2 hβ).of_le (by simp))).aestronglyMeasurable
    have hF_int : Integrable (F s) μ :=
      (continuous_alternatingFormInner
        ((isSmoothForm_heatOp hk C hs.1 hα).of_le (by simp))
        ((isSmoothForm_heatOp hk C (sub_pos.mpr hs.2) hβ).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsm_a : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C s α) :=
      (isSmoothForm_heatOp hk C hs.1 hα).of_le (by simp)
    have hsm_b : IsSmoothForm 𝓘(ℝ, E) 2 (heatOp C (t - s) β) :=
      (isSmoothForm_heatOp hk C (sub_pos.mpr hs.2) hβ).of_le (by simp)
    have hlap_a0 : IsSmoothForm 𝓘(ℝ, E) 0 (roughMidLaplacian hk o (heatOp C s α)) := by
      exact_mod_cast isSmoothForm_roughMidLaplacian hk o (n := (0 : ℕ∞)) (by simpa using hsm_a)
    have hlap_b0 : IsSmoothForm 𝓘(ℝ, E) 0 (roughMidLaplacian hk o (heatOp C (t - s) β)) := by
      exact_mod_cast isSmoothForm_roughMidLaplacian hk o (n := (0 : ℕ∞)) (by simpa using hsm_b)
    have hF'_meas : AEStronglyMeasurable (F' s) μ := by
      have hc1 := continuous_alternatingFormInner hlap_a0.neg (hsm_b.of_le (by simp))
      have hc2 := continuous_alternatingFormInner (hsm_a.of_le (by simp)) hlap_b0
      exact (hc1.add hc2).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball s δ, ‖F' τ x‖ ≤ 2 * (B₁ * B₂) :=
      ae_of_all _ fun x τ hτ ↦ by
        obtain ⟨ha1, ha2⟩ := hB₁ τ (hball_sub1 τ hτ) x
        obtain ⟨hb1, hb2⟩ := hB₂ (t - τ) (hball_sub2 τ hτ) x
        have h1 : |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (-roughMidLaplacian hk o (heatOp C τ α) x) (heatOp C (t - τ) β x)| ≤ B₁ * B₂ := by
          refine (abs_alternatingFormInner_le _ _ _).trans ?_
          rw [formNorm_neg, heatOp_eq]
          exact mul_le_mul ha2 hb1 (formNorm_nonneg _ _) hB₁_nn
        have h2 : |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C τ α x) (roughMidLaplacian hk o (heatOp C (t - τ) β) x)| ≤ B₁ * B₂ := by
          refine (abs_alternatingFormInner_le _ _ _).trans ?_
          rw [heatOp_eq]
          exact mul_le_mul ha1 hb2 (formNorm_nonneg _ _) hB₁_nn
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by linarith)
    have hpt : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball s δ, HasDerivAt (F · x) (F' τ x) τ :=
      ae_of_all _ fun x τ hτ ↦ by
        have hτ1 : 0 < τ := hs1_pos.trans_le (hball_sub1 τ hτ).1
        have hτ2 : 0 < t - τ := hs2_pos.trans_le (hball_sub2 τ hτ).1
        have hd1_raw := hasDerivAt_heatOpApprox hk C (le_refl N₀) hτ1 hα x
        rw [← heatOp_eq C τ α] at hd1_raw
        have hd1 : HasDerivAt (fun r ↦ heatOp C r α x)
            (-roughMidLaplacian hk o (heatOp C τ α) x) τ :=
          hd1_raw
        have hsub_d : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ :=
          (hasDerivAt_const τ t).sub (hasDerivAt_id τ) |>.congr_deriv (by ring)
        have hd2_raw := (hasDerivAt_heatOpApprox hk C (le_refl N₀) hτ2 hβ x).scomp τ hsub_d
        rw [neg_one_smul, neg_neg, ← heatOp_eq C (t - τ) β] at hd2_raw
        have hd2 : HasDerivAt (fun r ↦ heatOp C (t - r) β x)
            (roughMidLaplacian hk o (heatOp C (t - τ) β) x) τ :=
          hd2_raw
        exact hasDerivAt_alternatingFormInner hd1 hd2
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
      hF_meas hF_int hF'_meas hbound (integrable_const _) hpt).2
    have h1_int : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (roughMidLaplacian hk o (heatOp C s α) x) (heatOp C (t - s) β x)) μ :=
      (continuous_alternatingFormInner hlap_a0
        (hsm_b.of_le (by simp))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h2_int : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C s α x) (roughMidLaplacian hk o (heatOp C (t - s) β) x)) μ :=
      (continuous_alternatingFormInner (hsm_a.of_le (by simp))
        hlap_b0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hneg_eq : (fun x ↦ F' s x) =
        fun x ↦ -alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (roughMidLaplacian hk o (heatOp C s α) x) (heatOp C (t - s) β x) +
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x) (roughMidLaplacian hk o (heatOp C (t - s) β) x) :=
      funext fun x ↦ by
        simp only [F', map_neg, LinearMap.neg_apply]
    have h1_neg : Integrable (fun x ↦ -alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (roughMidLaplacian hk o (heatOp C s α) x) (heatOp C (t - s) β x)) μ := h1_int.neg
    have hzero : ∫ x, F' s x ∂μ = 0 := by
      rw [hneg_eq, integral_add h1_neg h2_int, integral_neg,
        integral_inner_roughMidLaplacian_comm hk o hsm_a hsm_b, neg_add_cancel]
    simpa only [hzero] using hmain
  have hg_const : ∀ s₁ ∈ Set.Ioo (0 : ℝ) t, ∀ s₂ ∈ Set.Ioo (0 : ℝ) t, g s₁ = g s₂ :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt)
        (fun _ _ ↦ by simp) (convex_Ioo 0 t) hs₁ hs₂
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
      exact hmvt.symm
  let L_rhs : ℝ := ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
    (α x) (heatOp C t β x) ∂μ
  let L_lhs : ℝ := ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
    (heatOp C t α x) (β x) ∂μ
  have hbound_form : ∀ {γ : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}, IsSmoothForm 𝓘(ℝ, E) 0 γ →
      ∃ Mγ : ℝ, 0 ≤ Mγ ∧ ∀ x : M, formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (γ x) ≤ Mγ :=
    fun {γ} hγ ↦ by
      obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_formNorm_of_isSmoothForm hγ).continuousOn
      refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
      have h1 := hM₀ x (Set.mem_univ x)
      rw [Real.norm_of_nonneg (formNorm_nonneg _ _)] at h1
      exact h1.trans (le_max_left _ _)
  have hclose_left : ∀ ε > 0, ∃ s ∈ Set.Ioo (0 : ℝ) t, |g s - L_rhs| < ε := fun ε hε ↦ by
    let vol : ℝ := μ.real Set.univ
    obtain ⟨Mα, hMα_nn, hMα⟩ := hbound_form hα
    obtain ⟨Bβ, hBβ_nn, hBβ⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) (half_pos ht) (by linarith : t / 2 ≤ t) hβ
    obtain ⟨Lβ, hLβ_nn, hLβ⟩ :=
      exists_lipschitz_heatOp_on_Icc hk C (half_pos ht) (by linarith : t / 2 ≤ t) hβ
    let η : ℝ := ε / (2 * (vol + 1) * (Bβ + 1))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_heatOpApprox C (N := N₀)
      (by omega) (by omega) hα (by positivity : 0 < η)
    let δ₂ : ℝ := min (t / 2) (ε / (2 * (vol + 1) * (Mα * Lβ + 1)))
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos ht) (by positivity)
    let s : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    have hs_lt_t2 : s < t / 2 :=
      (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_left _ _))
    have hs_lt_t : s < t := by linarith
    refine ⟨s, ⟨hs_pos, hs_lt_t⟩, ?_⟩
    have hts_Icc : t - s ∈ Set.Icc (t / 2) t := ⟨by linarith, by linarith⟩
    have hint1 : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C s α x) (heatOp C (t - s) β x)) μ :=
      (continuous_alternatingFormInner ((isSmoothForm_heatOp hk C hs_pos hα).of_le (by simp))
        ((isSmoothForm_heatOp hk C (sub_pos.mpr hs_lt_t) hβ).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (α x) (heatOp C t β x)) μ :=
      (continuous_alternatingFormInner hα ((isSmoothForm_heatOp hk C ht hβ).of_le
        (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x : M,
        |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x) (heatOp C (t - s) β x) -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (heatOp C t β x)| ≤
        η * Bβ + Mα * (Lβ * s) := fun x ↦ by
      have hdecomp : alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x) (heatOp C (t - s) β x) -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (heatOp C t β x) =
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x - α x) (heatOp C (t - s) β x) +
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (α x) (heatOp C (t - s) β x - heatOp C t β x) := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      rw [hdecomp]
      have ha_lt : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C s α x - α x) ≤ η :=
        (hδ₁ s ⟨hs_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)⟩ x).le
      have hb_lip : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatOp C (t - s) β x - heatOp C t β x) ≤ Lβ * s := by
        have h := hLβ t ⟨by linarith, le_rfl⟩ (t - s) hts_Icc x
        have habs : |(t - s) - t| = s := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
        rwa [habs] at h
      calc _ ≤ |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
                (heatOp C s α x - α x) (heatOp C (t - s) β x)| +
              |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
                (α x) (heatOp C (t - s) β x - heatOp C t β x)| := abs_add_le _ _
        _ ≤ formNorm _ (2 * k) (heatOp C s α x - α x) *
              formNorm _ (2 * k) (heatOp C (t - s) β x) +
            formNorm _ (2 * k) (α x) *
              formNorm _ (2 * k) (heatOp C (t - s) β x - heatOp C t β x) :=
            add_le_add (abs_alternatingFormInner_le _ _ _) (abs_alternatingFormInner_le _ _ _)
        _ ≤ η * Bβ + Mα * (Lβ * s) := add_le_add
            (mul_le_mul ha_lt (hBβ (t - s) hts_Icc x).1
              (formNorm_nonneg _ _) (by positivity))
            (mul_le_mul (hMα x) hb_lip (formNorm_nonneg _ _) hMα_nn)
    have hdiff : |g s - L_rhs| ≤ vol * (η * Bβ + Mα * (Lβ * s)) := by
      rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      calc ‖∫ x, (alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C s α x) (heatOp C (t - s) β x) -
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (heatOp C t β x)) ∂μ‖
          ≤ ∫ x, |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C s α x) (heatOp C (t - s) β x) -
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (α x) (heatOp C t β x)| ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, (η * Bβ + Mα * (Lβ * s)) ∂μ :=
            integral_mono (hint1.sub hint2).norm (integrable_const _) hpt
        _ = vol * (η * Bβ + Mα * (Lβ * s)) := by rw [integral_const, smul_eq_mul]
    have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
    have h1_lt : vol * (η * Bβ) < ε / 2 := by
      have hη_pos : 0 < η := by positivity
      have hprod : vol * Bβ < (vol + 1) * (Bβ + 1) := by nlinarith
      calc vol * (η * Bβ) = η * (vol * Bβ) := by ring
        _ < η * ((vol + 1) * (Bβ + 1)) := mul_lt_mul_of_pos_left hprod hη_pos
        _ = ε / 2 := by
            dsimp only [η]
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith, show (Bβ + 1 : ℝ) ≠ 0 by linarith]
    have h2_lt : vol * (Mα * (Lβ * s)) < ε / 2 := by
      have hs_lt_r : s < ε / (2 * (vol + 1) * (Mα * Lβ + 1)) :=
        (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_right _ _))
      have hML_nn : 0 ≤ Mα * Lβ := mul_nonneg hMα_nn hLβ_nn
      have hprod2 : vol * (Mα * Lβ) ≤ (vol + 1) * (Mα * Lβ + 1) := by nlinarith
      calc vol * (Mα * (Lβ * s)) = (vol * (Mα * Lβ)) * s := by ring
        _ ≤ ((vol + 1) * (Mα * Lβ + 1)) * s := mul_le_mul_of_nonneg_right hprod2 hs_pos.le
        _ = (vol + 1) * ((Mα * Lβ + 1) * s) := by ring
        _ < (vol + 1) * ((Mα * Lβ + 1) * (ε / (2 * (vol + 1) * (Mα * Lβ + 1)))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs_lt_r (by linarith)) (by linarith)
        _ = ε / 2 := by
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith,
              show (Mα * Lβ + 1 : ℝ) ≠ 0 by linarith]
    calc |g s - L_rhs| ≤ vol * (η * Bβ + Mα * (Lβ * s)) := hdiff
      _ = vol * (η * Bβ) + vol * (Mα * (Lβ * s)) := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  have hclose_right : ∀ ε > 0, ∃ s ∈ Set.Ioo (0 : ℝ) t, |g s - L_lhs| < ε := fun ε hε ↦ by
    let vol : ℝ := μ.real Set.univ
    obtain ⟨Mβ, hMβ_nn, hMβ⟩ := hbound_form hβ
    obtain ⟨Bα, hBα_nn, hBα⟩ := exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc hk C
      (le_refl N₀) (half_pos ht) (by linarith : t / 2 ≤ t) hα
    obtain ⟨Lα, hLα_nn, hLα⟩ :=
      exists_lipschitz_heatOp_on_Icc hk C (half_pos ht) (by linarith : t / 2 ≤ t) hα
    let η : ℝ := ε / (2 * (vol + 1) * (Bα + 1))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_approx_id_heatOpApprox C (N := N₀)
      (by omega) (by omega) hβ (by positivity : 0 < η)
    let δ₂ : ℝ := min (t / 2) (ε / (2 * (vol + 1) * (Mβ * Lα + 1)))
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos ht) (by positivity)
    let r : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
    have hr_lt_t2 : r < t / 2 :=
      (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_left _ _))
    let s : ℝ := t - r
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt_t : s < t := by dsimp only [s]; linarith
    refine ⟨s, ⟨hs_pos, hs_lt_t⟩, ?_⟩
    have hs_Icc : s ∈ Set.Icc (t / 2) t :=
      ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hts_eq : t - s = r := by dsimp only [s]; ring
    have hint1 : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C s α x) (heatOp C (t - s) β x)) μ :=
      (continuous_alternatingFormInner ((isSmoothForm_heatOp hk C hs_pos hα).of_le (by simp))
        ((isSmoothForm_heatOp hk C (sub_pos.mpr hs_lt_t) hβ).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (heatOp C t α x) (β x)) μ :=
      (continuous_alternatingFormInner ((isSmoothForm_heatOp hk C ht hα).of_le (by simp))
        hβ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x : M,
        |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x) (heatOp C (t - s) β x) -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t α x) (β x)| ≤
        Bα * η + (Lα * r) * Mβ := fun x ↦ by
      have hdecomp : alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x) (heatOp C (t - s) β x) -
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t α x) (β x) =
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x) (heatOp C (t - s) β x - β x) +
          alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            (heatOp C s α x - heatOp C t α x) (β x) := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      rw [hdecomp]
      have hb_lt : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C (t - s) β x - β x) ≤ η := by
        rw [hts_eq]
        exact (hδ₁ r ⟨hr_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)⟩ x).le
      have ha_lip : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (heatOp C s α x - heatOp C t α x) ≤ Lα * r := by
        have h := hLα t ⟨by linarith, le_rfl⟩ s hs_Icc x
        have habs : |s - t| = r := by
          dsimp only [s]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
        rwa [habs] at h
      calc _ ≤ |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
                (heatOp C s α x) (heatOp C (t - s) β x - β x)| +
              |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
                (heatOp C s α x - heatOp C t α x) (β x)| := abs_add_le _ _
        _ ≤ formNorm _ (2 * k) (heatOp C s α x) *
              formNorm _ (2 * k) (heatOp C (t - s) β x - β x) +
            formNorm _ (2 * k) (heatOp C s α x - heatOp C t α x) *
              formNorm _ (2 * k) (β x) :=
            add_le_add (abs_alternatingFormInner_le _ _ _) (abs_alternatingFormInner_le _ _ _)
        _ ≤ Bα * η + (Lα * r) * Mβ := add_le_add
            (mul_le_mul (hBα s hs_Icc x).1 hb_lt (formNorm_nonneg _ _) hBα_nn)
            (mul_le_mul ha_lip (hMβ x) (formNorm_nonneg _ _) (mul_nonneg hLα_nn hr_pos.le))
    have hdiff : |g s - L_lhs| ≤ vol * (Bα * η + (Lα * r) * Mβ) := by
      rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      calc ‖∫ x, (alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C s α x) (heatOp C (t - s) β x) -
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t α x) (β x)) ∂μ‖
          ≤ ∫ x, |alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k)
              (heatOp C s α x) (heatOp C (t - s) β x) -
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOp C t α x) (β x)| ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, (Bα * η + (Lα * r) * Mβ) ∂μ :=
            integral_mono (hint1.sub hint2).norm (integrable_const _) hpt
        _ = vol * (Bα * η + (Lα * r) * Mβ) := by rw [integral_const, smul_eq_mul]
    have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
    have h1_lt : vol * (Bα * η) < ε / 2 := by
      have hη_pos : 0 < η := by positivity
      have hprod : vol * Bα < (vol + 1) * (Bα + 1) := by nlinarith
      calc vol * (Bα * η) = η * (vol * Bα) := by ring
        _ < η * ((vol + 1) * (Bα + 1)) := mul_lt_mul_of_pos_left hprod hη_pos
        _ = ε / 2 := by
            dsimp only [η]
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith, show (Bα + 1 : ℝ) ≠ 0 by linarith]
    have h2_lt : vol * ((Lα * r) * Mβ) < ε / 2 := by
      have hr_lt_r : r < ε / (2 * (vol + 1) * (Mβ * Lα + 1)) :=
        (min_le_right _ _).trans_lt ((half_lt_self hδ₂_pos).trans_le (min_le_right _ _))
      have hML_nn : 0 ≤ Mβ * Lα := mul_nonneg hMβ_nn hLα_nn
      have hprod2 : vol * (Mβ * Lα) ≤ (vol + 1) * (Mβ * Lα + 1) := by nlinarith
      calc vol * ((Lα * r) * Mβ) = (vol * (Mβ * Lα)) * r := by ring
        _ ≤ ((vol + 1) * (Mβ * Lα + 1)) * r := mul_le_mul_of_nonneg_right hprod2 hr_pos.le
        _ = (vol + 1) * ((Mβ * Lα + 1) * r) := by ring
        _ < (vol + 1) * ((Mβ * Lα + 1) * (ε / (2 * (vol + 1) * (Mβ * Lα + 1)))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr_lt_r (by linarith)) (by linarith)
        _ = ε / 2 := by
            field_simp [show (vol + 1 : ℝ) ≠ 0 by linarith,
              show (Mβ * Lα + 1 : ℝ) ≠ 0 by linarith]
    calc |g s - L_lhs| ≤ vol * (Bα * η + (Lα * r) * Mβ) := hdiff
      _ = vol * (Bα * η) + vol * ((Lα * r) * Mβ) := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_lt h2_lt
      _ = ε := add_halves ε
  by_contra hne
  have hpos : 0 < |L_lhs - L_rhs| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨s₁, hs₁, h1⟩ := hclose_left (|L_lhs - L_rhs| / 2) (half_pos hpos)
  obtain ⟨s₂, hs₂, h2⟩ := hclose_right (|L_lhs - L_rhs| / 2) (half_pos hpos)
  have heq_g := hg_const s₁ hs₁ s₂ hs₂
  have htri : |L_lhs - L_rhs| ≤ |L_lhs - g s₂| + |g s₁ - L_rhs| := by
    rw [heq_g]; exact abs_sub_le L_lhs (g s₂) L_rhs
  rw [abs_sub_comm L_lhs (g s₂)] at htri
  linarith

/-- Continuity of `x ↦ formKernelAdjoint (formHeatKernel C t x y) (β x)` for fixed `y` and
`C^0` `β`. -/
private theorem continuous_adjoint_heatKernel_apply (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (y : M) {β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    Continuous (fun x ↦ formKernelAdjoint (formHeatKernel C t x y) (β x)) := by
  let N₀ : ℕ := 2 * k + 3
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Py := C.patch iy
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  let back := (extToForm (Py.frameBasisAt hy) (2 * k)).toContinuousLinearMap
  have hdecomp : (fun x ↦ formKernelAdjoint (formHeatKernel C t x y) (β x)) =
      fun x ↦ back (∑ S : Finset (Fin (4 * k)),
        ((formToExt (Py.frameBasisAt hy) (2 * k)
          (formKernelAdjoint (formHeatKernel C t x y) (β x))) S) • extBasis S) := by
    funext x
    rw [← exteriorSpace_eq_sum_extBasis]
    exact (extToForm_formToExt (Py.frameBasisAt hy) (2 * k) _).symm
  rw [hdecomp]
  refine back.continuous.comp
    (continuous_finsetSum (Finset.univ : Finset (Finset (Fin (4 * k)))) fun S _ ↦ ?_)
  refine Continuous.smul
    (f := fun x ↦ (formToExt (Py.frameBasisAt hy) (2 * k)
      (formKernelAdjoint (formHeatKernel C t x y) (β x))) S)
    ?_ (continuous_const : Continuous fun _ : M ↦ extBasis S)
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  let Px := C.patch ix
  have hx₀ : x₀ ∈ Px.frameSet := Px.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hjt := continuousOn_kernelInFrame_heatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < t + 1 by linarith) Px Py
  have hk_eq : formHeatKernel C t = heatKernelApprox C N₀ t := rfl
  have hK : ContinuousAt
      (fun x ↦ kernelInFrame Px Py (formHeatKernel C t) (Px.chartToV x) y) x₀ := by
    rw [hk_eq]
    have hc : ContinuousOn
        (fun x ↦ kernelInFrame Px Py (heatKernelApprox C N₀ t) (Px.chartToV x)
          (Py.chartFromV (Py.chartToV y)))
        Px.frameSet := by
      refine hjt.comp (continuousOn_const.prodMk (Px.contMDiffOn_chartToV.continuousOn.prodMk
        continuousOn_const)) ?_
      intro x hx
      exact ⟨⟨ht, by linarith⟩, Px.chartToV_mem_frameCoord hx, Py.chartToV_mem_frameCoord hy⟩
    exact (hc.congr fun x _ ↦ by rw [Py.chartFromV_chartToV hy]).continuousAt
      (Px.isOpen_frameSet.mem_nhds hx₀)
  have hβ_c : ContinuousAt (fun x ↦ formToExtFrame Px.frame (2 * k) β x) x₀ :=
    (PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Px (by simp)
      hβ).continuousOn.continuousAt (Px.isOpen_frameSet.mem_nhds hx₀)
  by_cases hS : S.card = 2 * k
  · have hc_inner : ContinuousAt (fun x ↦
        ⟪kernelInFrame Px Py (formHeatKernel C t) (Px.chartToV x) y (extBasis S),
          formToExtFrame Px.frame (2 * k) β x⟫_ℝ) x₀ :=
      ((ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k))
        (extBasis S)).continuous.continuousAt.comp hK).inner hβ_c
    refine hc_inner.congr ?_
    filter_upwards [Px.isOpen_frameSet.mem_nhds hx₀] with x hx
    rw [← inner_extBasis_left]
    have hbas : extBasis S = formToExt (Py.frameBasisAt hy) (2 * k)
        (extToForm (Py.frameBasisAt hy) (2 * k) (extBasis S)) := by
      rw [formToExt_extToForm, extDegProj_apply_extBasis]; simp only [hS, ↓reduceIte]
    conv_rhs => rw [hbas, inner_formToExt (Py.frameBasisAt hy) (2 * k),
      ← alternatingFormInner_apply_left]
    rw [formToExtFrame_eq_formToExt Px.isLocalFrame Px.orthonormal (2 * k) β hx,
      frameOrthonormalBasis_eq_frameBasisAt Px hx]
    have h1 := formToExtFrame_kernel_apply_eq Px Py (formHeatKernel C t)
      (Px.chartToV_mem_frameCoord hx) hy (extToForm (Py.frameBasisAt hy) (2 * k) (extBasis S))
    rw [Px.chartFromV_chartToV hx, ← hbas] at h1
    rw [← h1, formToExtFrame_eq_formToExt Px.isLocalFrame Px.orthonormal (2 * k) _ hx,
      frameOrthonormalBasis_eq_frameBasisAt Px hx, inner_formToExt (Px.frameBasisAt hx) (2 * k)]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    exact Eventually.of_forall fun x ↦ by
      dsimp only
      rw [formToExt_apply_coord]; simp [hS]

/-- Joint continuity of `(x, y) ↦ ⟨formHeatKernel C t x y (α y), β x⟩` on `M × M`. -/
private theorem continuous_inner_heatKernel_apply (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    Continuous (fun p : M × M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) p.1) (2 * k)
      (formHeatKernel C t p.1 p.2 (α p.2)) (β p.1)) := by
  let N₀ : ℕ := 2 * k + 3
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y₀
  let Px := C.patch ix
  let Py := C.patch iy
  have hx₀ : x₀ ∈ Px.frameSet := Px.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hy₀ : y₀ ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  have hjt := continuousOn_kernelInFrame_heatKernelApprox_joint C (N := N₀)
    (by omega) (by omega) (show 0 < t + 1 by linarith) Px Py
  have hk_eq : formHeatKernel C t = heatKernelApprox C N₀ t := rfl
  have hK : ContinuousAt
      (fun p : M × M ↦ kernelInFrame Px Py (formHeatKernel C t) (Px.chartToV p.1) p.2) (x₀,
        y₀) := by
    rw [hk_eq]
    have hc : ContinuousOn
        (fun p : M × M ↦ kernelInFrame Px Py (heatKernelApprox C N₀ t) (Px.chartToV p.1)
          (Py.chartFromV (Py.chartToV p.2)))
        (Px.frameSet ×ˢ Py.frameSet) := by
      refine hjt.comp (continuousOn_const.prodMk
        ((Px.contMDiffOn_chartToV.continuousOn.comp continuousOn_fst
          (fun (p : M × M) (h : p ∈ Px.frameSet ×ˢ Py.frameSet) ↦ h.1)).prodMk
          (Py.contMDiffOn_chartToV.continuousOn.comp continuousOn_snd
            (fun (p : M × M) (h : p ∈ Px.frameSet ×ˢ Py.frameSet) ↦ h.2)))) ?_
      intro p hp
      exact ⟨⟨ht, by linarith⟩, Px.chartToV_mem_frameCoord hp.1, Py.chartToV_mem_frameCoord hp.2⟩
    exact (hc.congr fun p hp ↦ by rw [Py.chartFromV_chartToV hp.2]).continuousAt
      ((Px.isOpen_frameSet.prod Py.isOpen_frameSet).mem_nhds ⟨hx₀, hy₀⟩)
  have hα_c : ContinuousAt (fun y ↦ formToExtFrame Py.frame (2 * k) α y) y₀ :=
    (PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Py (by simp)
      hα).continuousOn.continuousAt (Py.isOpen_frameSet.mem_nhds hy₀)
  have hβ_c : ContinuousAt (fun x ↦ formToExtFrame Px.frame (2 * k) β x) x₀ :=
    (PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Px (by simp)
      hβ).continuousOn.continuousAt (Px.isOpen_frameSet.mem_nhds hx₀)
  have hin : ContinuousAt (fun p : M × M ↦
      ⟪kernelInFrame Px Py (formHeatKernel C t) (Px.chartToV p.1) p.2
          (formToExtFrame Py.frame (2 * k) α p.2),
        formToExtFrame Px.frame (2 * k) β p.1⟫_ℝ) (x₀, y₀) :=
    (isBoundedBilinearMap_apply.continuous.continuousAt.comp
      (hK.prodMk (hα_c.comp continuous_snd.continuousAt))).inner
        (hβ_c.comp continuous_fst.continuousAt)
  refine hin.congr ?_
  filter_upwards [(Px.isOpen_frameSet.prod Py.isOpen_frameSet).mem_nhds ⟨hx₀, hy₀⟩] with p hp
  rw [formToExtFrame_eq_formToExt Py.isLocalFrame Py.orthonormal (2 * k) α hp.2,
    frameOrthonormalBasis_eq_frameBasisAt Py hp.2,
    formToExtFrame_eq_formToExt Px.isLocalFrame Px.orthonormal (2 * k) β hp.1,
    frameOrthonormalBasis_eq_frameBasisAt Px hp.1]
  have h1 := formToExtFrame_kernel_apply_eq Px Py (formHeatKernel C t)
    (Px.chartToV_mem_frameCoord hp.1) hp.2 (α p.2)
  rw [Px.chartFromV_chartToV hp.1] at h1
  rw [← h1, formToExtFrame_eq_formToExt Px.isLocalFrame Px.orthonormal (2 * k) _ hp.1,
    frameOrthonormalBasis_eq_frameBasisAt Px hp.1, inner_formToExt (Px.frameBasisAt hp.1) (2 * k)]

/-- **Pointwise symmetry of the heat kernel**:
`formKernelAdjoint (formHeatKernel C t x y) = formHeatKernel C t y x`. -/
theorem formKernelAdjoint_heatKernel (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    formKernelAdjoint (formHeatKernel C t x y) = formHeatKernel C t y x := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  let N₀ : ℕ := 2 * k + 3
  have hstep : ∀ (y₀ : M) (β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)), IsSmoothForm 𝓘(ℝ, E) ∞ β →
      ∫ z, formKernelAdjoint (formHeatKernel C t z y₀) (β z) ∂μ =
        ∫ z, formHeatKernel C t y₀ z (β z) ∂μ := fun y₀ β hβ ↦ by
    have hβ0 : IsSmoothForm 𝓘(ℝ, E) 0 β := hβ.of_le (by simp)
    have hcont_adj : ∀ z : M,
      Continuous (fun w ↦ formKernelAdjoint (formHeatKernel C t w z) (β w)) :=
      fun z ↦ continuous_adjoint_heatKernel_apply C ht z hβ0
    have hint_adj : ∀ α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k), IsSmoothForm 𝓘(ℝ, E) ∞ α →
        ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ -
              heatOp C t β z) ∂μ = 0 := fun α hα ↦ by
      have hα0 : IsSmoothForm 𝓘(ℝ, E) 0 α := hα.of_le (by simp)
      have hcomm := integral_inner_heatOp_comm hk C ht hα0 hβ0
      have hprod : Integrable (fun p : M × M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) p.1)
          (2 * k) (formHeatKernel C t p.1 p.2 (α p.2)) (β p.1)) (μ.prod μ) :=
        (continuous_inner_heatKernel_apply C ht hα0 hβ0).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hlhs_fub : ∀ w : M, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
            (heatOp C t α w) (β w) =
          ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
            (formHeatKernel C t w z (α z)) (β w) ∂μ := fun w ↦ by
        let L : (TangentSpace 𝓘(ℝ, E) w [⋀^Fin (2 * k)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          let e := (alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) w) (2 * k)).symm
          (innerSL ℝ (e (β w))).comp e.toContinuousLinearEquiv.toContinuousLinearMap
        have hLw : ∀ v, L v = alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k) v (β w) :=
          fun v ↦ by
            simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
              alternatingFormInner_apply, real_inner_comm]
            rfl
        rw [← hLw]
        change L (∫ z, heatKernelApprox C (2 * k + 3) t w z (α z)
          ∂riemannianVolume 𝓘(ℝ, E) M) = _
        have hcomp := (L.integral_comp_comm
          (integrable_heatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht hα0 w)).symm
        dsimp only [N₀] at hcomp
        rw [hcomp]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          change L (formHeatKernel C t w z (α z)) = _
          rw [hLw])
      have hrhs_fub : ∀ z : M, alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k)
            (α z) (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ) =
          ∫ w, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
            (formHeatKernel C t w z (α z)) (β w) ∂μ := fun z ↦ by
        let L : (TangentSpace 𝓘(ℝ, E) z [⋀^Fin (2 * k)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          let e := (alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) z) (2 * k)).symm
          (innerSL ℝ (e (α z))).comp e.toContinuousLinearEquiv.toContinuousLinearMap
        have hLz : ∀ v, L v = alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) v :=
          fun v ↦ by
            simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
              alternatingFormInner_apply]
            rfl
        rw [← hLz]
        have hint_w : Integrable (fun w ↦ formKernelAdjoint (formHeatKernel C t w z) (β w)) μ :=
          (hcont_adj z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [(L.integral_comp_comm hint_w).symm]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [hLz, ← alternatingFormInner_apply_left])
      have hEq_int : ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ) ∂μ =
          ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (heatOp C t β z) ∂μ := by
        calc ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
                (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ) ∂μ
            = ∫ z, ∫ w, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
                (formHeatKernel C t w z (α z)) (β w) ∂μ ∂μ :=
              integral_congr_ae (ae_of_all _ hrhs_fub)
          _ = ∫ w, ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
                (formHeatKernel C t w z (α z)) (β w) ∂μ ∂μ :=
              (integral_integral_swap hprod).symm
          _ = ∫ w, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
                (heatOp C t α w) (β w) ∂μ :=
              integral_congr_ae (ae_of_all _ fun w ↦ (hlhs_fub w).symm)
          _ = ∫ z, alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
                (heatOp C t β z) ∂μ := hcomm
      have hi1 : Integrable (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
          (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ)) μ := by
        have hEq1 : (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
              (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ)) =
            fun z ↦ ∫ w, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
              (formHeatKernel C t w z (α z)) (β w) ∂μ := funext hrhs_fub
        rw [hEq1]
        exact hprod.integral_prod_right
      have hi2 : Integrable (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
          (heatOp C t β z)) μ :=
        (continuous_alternatingFormInner hα0 ((isSmoothForm_heatOp hk C ht hβ0).of_le
          (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub_fun : (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ - heatOp C t β z)) =
          fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ) -
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) (heatOp C t β z) :=
        funext fun z ↦ by simp only [map_sub]
      rw [hsub_fun, integral_sub hi1 hi2, hEq_int, sub_self]
    let d_y₀ := ∫ w, formKernelAdjoint (formHeatKernel C t w y₀) (β w) ∂μ - heatOp C t β y₀
    obtain ⟨α, hα_sm, hα_val⟩ := exists_isSmoothForm_eq_at C y₀ d_y₀
    have hα0 : IsSmoothForm 𝓘(ℝ, E) 0 α := hα_sm.of_le (by simp)
    have hcont_F : Continuous (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k)
        (α z) (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ - heatOp C t β z)) := by
      have h1_c : Continuous (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
          (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ)) := by
        have hprod_c := continuous_inner_heatKernel_apply C ht hα0 hβ0
        obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hprod_c.continuousOn
        have hEq1 : (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
              (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ)) =
            fun z ↦ ∫ w, alternatingFormInner (TangentSpace 𝓘(ℝ, E) w) (2 * k)
              (formHeatKernel C t w z (α z)) (β w) ∂μ := funext fun z ↦ by
          let L : (TangentSpace 𝓘(ℝ, E) z [⋀^Fin (2 * k)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
            let e := (alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) z) (2 * k)).symm
            (innerSL ℝ (e (α z))).comp e.toContinuousLinearEquiv.toContinuousLinearMap
          have hLz : ∀ v, L v = alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) v :=
            fun v ↦ by
              simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
                alternatingFormInner_apply]; rfl
          rw [← hLz, (L.integral_comp_comm ((hcont_adj z).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm]
          exact integral_congr_ae (ae_of_all _ fun w ↦ by
            dsimp only; rw [hLz, ← alternatingFormInner_apply_left])
        rw [hEq1]
        refine continuous_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
        · intro z
          exact (hprod_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        · intro z
          exact ae_of_all _ fun w ↦ (hB (w, z) (Set.mem_univ _)).trans (le_max_left _ _)
        · exact ae_of_all _ fun w ↦ hprod_c.comp (continuous_const.prodMk continuous_id)
      have h2_c : Continuous (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k)
          (α z) (heatOp C t β z)) :=
        continuous_alternatingFormInner hα0 ((isSmoothForm_heatOp hk C ht hβ0).of_le (by simp))
      have hEq_sub : (fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ - heatOp C t β z)) =
          fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
              (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ) -
            alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) (heatOp C t β z) :=
        funext fun z ↦ by simp only [map_sub]
      rw [hEq_sub]
      exact h1_c.sub h2_c
    have hzero_y₀ := eq_zero_of_integral_smul_eq_zero C hcont_F (fun χ hχ _ ↦ by
      have hEq_s : (fun z ↦ χ z • alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ - heatOp C t β z)) =
          fun z ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (χ z • α z)
            (∫ w, formKernelAdjoint (formHeatKernel C t w z) (β w) ∂μ - heatOp C t β z) :=
        funext fun z ↦ by
          simp only [map_smul, LinearMap.smul_apply]
      rw [hEq_s]
      exact hint_adj (fun z ↦ χ z • α z) (hα_sm.fun_smul hχ)) y₀
    rw [hα_val] at hzero_y₀
    have hd_zero : d_y₀ = 0 := alternatingFormInner_self_eq_zero.mp hzero_y₀
    have hEq_sub : ∫ w, formKernelAdjoint (formHeatKernel C t w y₀) (β w) ∂μ = heatOp C t β y₀ :=
      sub_eq_zero.mp hd_zero
    exact hEq_sub
  exact eq_of_integral_apply_eq C
    (A := fun z ↦ formKernelAdjoint (formHeatKernel C t z y))
    (B := fun z ↦ formHeatKernel C t y z)
    (fun β hβ ↦ continuous_adjoint_heatKernel_apply C ht y (hβ.of_le (by simp)))
    (fun β hβ ↦ continuous_heatKernelApprox_apply C (N := N₀) (by omega) (by omega) ht
      (hβ.of_le (by simp)) y)
    (fun β hβ ↦ hstep y β hβ) x

end HeatKernelSymmetry

end TauCeti
