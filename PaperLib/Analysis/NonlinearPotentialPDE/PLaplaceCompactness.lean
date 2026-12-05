/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCampanato

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness and Weak-Limit Stability for `C^1` Weak `p`-Laplace Solutions

Compactness and weak-limit stability for `C^1` weak solutions of `-Δ_p u = f` (`1 < p < ∞`) on
balls and expanding domains in `E := EuclideanSpace ℝ (Fin (n + 1))`:

1. **Test-function density & `W^{1,p}` bridge**: `metricPLaplaceVec_id`,
   `integral_inner_eq_of_testFunction`, `weakPLaplace_testFunction_iff_contDiff_one`,
   `weakPLaplace_mono_opens`, `exists_w1p_weakMetricPLaplace_of_contDiffOn_of_isCompact`,
   `exists_w1p_weakMetricPLaplace_of_contDiffOn_ball`.
2. **Uniform `C^{1,α}` estimate**: `exists_holderOnWith_gradient_of_weakPLaplace` with universal
   exponent `α(n, p) ∈ (0, 1)` and constant `K(n, p, R, M₁, M_f)` independent of `x₀, u, f`.
3. **`C^1_{loc}(E)` compactness**: `contDiff_one_of_tendstoUniformlyOn_ball`,
   `exists_subseq_tendstoUniformlyOn_c1_of_equicontinuous`,
   `exists_subseq_tendstoUniformlyOn_c1_of_weakPLaplace`.
4. **Weak-limit stability**: `weakPLaplace_limit_of_tendstoUniformlyOn_dominated`,
   `weakPLaplace_limit_of_tendstoUniformlyOn_bounded`,
   `exists_subseq_global_weakPLaplace_of_continuous_reaction`.
5. **Witnesses**: `isWeakPHarmonic_affine`, `exists_affine_pHarmonic_compactness_witness`,
   `exists_unbounded_forcing_not_equicontinuous_grad`,
   `exists_unbounded_grad_pHarmonic_not_tendsto_c1`.

## Main declarations

All 17 theorems listed in items 1–5 above under `TauCeti.PDE`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### 1. Metric Flux Identity, Test-Function Density, and `W^{1,p}` Bridge -/

section TestDensity

private lemma setIntegral_inner_grad_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {F : E → E}
    {ψ : E → ℝ} {s t : Set E} (hs : tsupport ψ ⊆ s) (ht : tsupport ψ ⊆ t) :
    ∫ x in s, ⟪F x, ∇ ψ x⟫_ℝ ∂μ = ∫ x in t, ⟪F x, ∇ ψ x⟫_ℝ ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hs h)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (ht h)]]

private lemma setIntegral_mul_eq_setIntegral {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {f ψ : E → ℝ} {s t : Set E} (hs : tsupport ψ ⊆ s) (ht : tsupport ψ ⊆ t) :
    ∫ x in s, f x * ψ x ∂μ = ∫ x in t, f x * ψ x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h), mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ht h), mul_zero]]

/-- With the identity metric `G = id`, `metricPLaplaceVec p id ξ` reduces to `pLaplaceVec p ξ`. -/
@[simp]
theorem metricPLaplaceVec_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (ξ : E) :
    metricPLaplaceVec p (ContinuousLinearMap.id ℝ E) ξ = pLaplaceVec p ξ := by
  rw [metricPLaplaceVec_def, pLaplaceVec_def, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ)]
  congr 2; ring

/-- Any weak divergence equation `∫_Ω ⟪F, ∇φ⟫ = ∫_Ω f φ` valid for smooth test functions
`φ : 𝓓(Ω, ℝ)` extends to all compactly supported `C^1` functions `ψ` with `tsupport ψ ⊆ Ω`,
provided `F` and `f` are locally integrable on `Ω`. -/
theorem integral_inner_eq_of_testFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {Ω : Opens E} {F : E → E} {f : E → ℝ}
    (hF : LocallyIntegrableOn F Ω μ) (hf : LocallyIntegrableOn f Ω μ)
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = ∫ x in (Ω : Set E), f x * φ x ∂μ)
    {ψ : E → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ (Ω : Set E)) :
    ∫ x in (Ω : Set E), ⟪F x, ∇ ψ x⟫_ℝ ∂μ = ∫ x in (Ω : Set E), f x * ψ x ∂μ := by
  let K : Set E := tsupport ψ; have hK : IsCompact K := hψ_supp
  obtain ⟨δ, hδ, hKΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hψ_sub
  let K' : Set E := cthickening δ K; have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := self_subset_cthickening K
  choose φ hφ_supp hφ_dist using fun k : ℕ ↦ hψ_c1.exists_testFunction_dist_le_and_dist_fderiv_le
    hK Subset.rfl hδ hKΩ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  have hF_int : IntegrableOn F K' μ := hF.integrableOn_compact_subset hKΩ hK'
  have hf_int : IntegrableOn f K' μ := hf.integrableOn_compact_subset hKΩ hK'
  obtain ⟨M_ψ0, hMψ0⟩ := hK'.exists_bound_of_continuousOn hψ_c1.continuous.continuousOn
  obtain ⟨M_g0, hMg0⟩ := hK'.exists_bound_of_continuousOn
    (hψ_c1.continuous_gradient one_ne_zero).continuousOn
  have hinv : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hLHS_tend : Tendsto (fun k ↦ ∫ x in K', ⟪F x, ∇ (φ k : E → ℝ) x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x in K', ⟪F x, ∇ ψ x⟫_ℝ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (max M_g0 0 + 1) * ‖F x‖)
      (fun k ↦ hF_int.aestronglyMeasurable.inner (((φ k).contDiff.continuous_gradient
        (by simp)).continuousOn.aestronglyMeasurable hK'.measurableSet))
      (hF_int.norm.const_mul (max M_g0 0 + 1)) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem hK'.measurableSet] with x hx
      have h1 : ‖∇ (φ k : E → ℝ) x - ∇ ψ x‖ ≤ 1 / ((k : ℝ) + 1) := by
        rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub, ← dist_eq_norm]
        exact (hφ_dist k x).2
      have htri := norm_add_le (∇ ψ x) (∇ (φ k : E → ℝ) x - ∇ ψ x); rw [add_sub_cancel] at htri
      have h2 : ‖∇ (φ k : E → ℝ) x‖ ≤ max M_g0 0 + 1 := by
        linarith [(hMg0 x hx).trans (le_max_left M_g0 0), hinv k]
      rw [Real.norm_eq_abs, mul_comm (max M_g0 0 + 1)]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.inner ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub, ← dist_eq_norm]
      exact (hφ_dist k x).2
  have hRHS_tend : Tendsto (fun k ↦ ∫ x in K', f x * φ k x ∂μ) atTop
      (𝓝 (∫ x in K', f x * ψ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (max M_ψ0 0 + 1) * ‖f x‖)
      (fun k ↦ hf_int.aestronglyMeasurable.mul
        ((φ k).continuous.continuousOn.aestronglyMeasurable hK'.measurableSet))
      (hf_int.norm.const_mul (max M_ψ0 0 + 1)) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem hK'.measurableSet] with x hx
      have h1 : |φ k x - ψ x| ≤ 1 / ((k : ℝ) + 1) := by rw [← Real.dist_eq]; exact (hφ_dist k x).1
      have htri := abs_add_le (ψ x) (φ k x - ψ x); rw [add_sub_cancel] at htri
      have h2 : |φ k x| ≤ max M_ψ0 0 + 1 := by
        linarith [((Real.norm_eq_abs (ψ x)).symm.le.trans (hMψ0 x hx)).trans (le_max_left M_ψ0 0),
          hinv k]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M_ψ0 0 + 1)]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.mul ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← dist_eq_norm]; exact (hφ_dist k x).1
  have hLHS_tend' := hRHS_tend.congr fun k ↦
    (setIntegral_mul_eq_setIntegral (hφ_supp k) ((hφ_supp k).trans hKΩ)).trans
      ((hsol (φ k)).symm.trans
        (setIntegral_inner_grad_eq_setIntegral ((hφ_supp k).trans hKΩ) (hφ_supp k)))
  rw [setIntegral_inner_grad_eq_setIntegral hψ_sub hKK', setIntegral_mul_eq_setIntegral hψ_sub hKK']
  exact tendsto_nhds_unique hLHS_tend hLHS_tend'

/-- Equivalence between weak `p`-Laplace testing against `𝓓(Ω, ℝ)` and against compactly
supported `C^1` functions `ψ` with `tsupport ψ ⊆ Ω`, for any `ContDiffOn ℝ 1` function `u`
(`1 < p`) and locally integrable forcing `f`. -/
theorem weakPLaplace_testFunction_iff_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E} {p : ℝ} (hp : 1 < p)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {f : E → ℝ} (hf : LocallyIntegrableOn f Ω μ) :
    (∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), f x * φ x ∂μ) ↔
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ (Ω : Set E) →
      ∫ x in (Ω : Set E), ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), f x * ψ x ∂μ) := by
  refine ⟨fun hsol ψ hψ_c1 hψ_supp hψ_sub ↦ ?_,
    fun hψ φ ↦ hψ φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset⟩
  exact integral_inner_eq_of_testFunction
    (((continuous_pLaplaceVec hp).comp_continuousOn
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl))).locallyIntegrableOn
      Ω.isOpen.measurableSet) hf hsol hψ_c1 hψ_supp hψ_sub

/-- Restriction of a weak `p`-Laplace equation from an open set `Ω` to any open subset `U ≤ Ω`. -/
theorem weakPLaplace_mono_opens {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {Ω U : Opens E} (hU : U ≤ Ω)
    {p : ℝ} {u f : E → ℝ}
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), f x * φ x ∂μ) :
    ∀ φ : 𝓓(U, ℝ),
      ∫ x in (U : Set E), ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in (U : Set E), f x * φ x ∂μ := fun φ ↦ by
  let ψ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ (Ω₂ := Ω) φ
  have hψ_coe : (ψ : E → ℝ) = (φ : E → ℝ) := by ext x; simp [ψ, TestFunction.monoCLM_apply, hU]
  have hL := setIntegral_inner_grad_eq_setIntegral (μ := μ) (F := fun x ↦ pLaplaceVec p (∇ u x))
    (φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hU)) φ.tsupport_subset
  have hR := setIntegral_mul_eq_setIntegral (μ := μ) (f := f)
    (φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hU)) φ.tsupport_subset
  rw [← hL, ← hR, ← hψ_coe]; exact hsol ψ

private lemma weakMetricPLaplace_of_weakPLaplace_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E} {R : ℝ} {u f : E → ℝ}
    {u_W1p : W1p μ ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_grad : W1p.gradient u_W1p =ᵐ[μ.restrict (ball x₀ R)] ∇ u)
    (hsol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in ball x₀ R, f x * φ x ∂μ) :
    ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪(1 : ℝ) • metricPLaplaceVec p (ContinuousLinearMap.id ℝ E)
          (W1p.gradient u_W1p x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in ball x₀ R, f x * φ x ∂μ := fun φ ↦ by
  rw [← hsol φ]; refine integral_congr_ae (hu_grad.mono fun x hx ↦ ?_)
  dsimp only; rw [one_smul, metricPLaplaceVec_id, hx]

/-- Lifting a `C^1` function on an open neighborhood `U ⊇ closedBall x₀ R` solving `-Δ_p u = f`
weakly on `ball x₀ R` to `W^{1,p}(ball x₀ R)` solving the metric `p`-Laplace equation with
`ρ ≡ 1` and `G ≡ id`. -/
theorem exists_w1p_weakMetricPLaplace_of_contDiffOn_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] {U : Set E} (hU : IsOpen U) {x₀ : E} {R : ℝ}
    (hsub : closedBall x₀ R ⊆ U) {u f : E → ℝ} (hu : ContDiffOn ℝ 1 u U)
    (hsol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in ball x₀ R, f x * φ x ∂μ) :
    ∃ u_W1p : W1p μ ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
      W1p.value u_W1p =ᵐ[μ.restrict (ball x₀ R)] u ∧
      W1p.gradient u_W1p =ᵐ[μ.restrict (ball x₀ R)] ∇ u ∧
      ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
        ∫ x in ball x₀ R,
            ⟪(1 : ℝ) • metricPLaplaceVec p (ContinuousLinearMap.id ℝ E) (W1p.gradient u_W1p x),
              ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
          ∫ x in ball x₀ R, f x * φ x ∂μ := by
  obtain ⟨u_W1p, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := μ) (Omega := ⟨ball x₀ R, isOpen_ball⟩) (p := ENNReal.ofReal p)
    hU hu (isCompact_closedBall x₀ R) ball_subset_closedBall hsub
  exact ⟨u_W1p, hu_val, hu_grad, weakMetricPLaplace_of_weakPLaplace_ae hu_grad hsol⟩

/-- Lifting a `C^1` weak solution of `-Δ_p u = f` on `ball x₀ R` with bounded gradient
`‖∇u‖ ≤ M₁` to `W^{1,p}(ball x₀ R)` solving the metric `p`-Laplace equation with
`ρ ≡ 1` and `G ≡ id`. -/
theorem exists_w1p_weakMetricPLaplace_of_contDiffOn_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {x₀ : E} {R M₁ : ℝ} (hR : 0 < R) (hM₁ : 0 ≤ M₁) {u f : E → ℝ}
    (hu : ContDiffOn ℝ 1 u (ball x₀ R)) (hgrad_bd : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ M₁)
    (hsol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
        ∫ x in ball x₀ R, f x * φ x ∂μ) :
    ∃ u_W1p : W1p μ ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
      W1p.value u_W1p =ᵐ[μ.restrict (ball x₀ R)] u ∧
      W1p.gradient u_W1p =ᵐ[μ.restrict (ball x₀ R)] ∇ u ∧
      ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
        ∫ x in ball x₀ R,
            ⟪(1 : ℝ) • metricPLaplaceVec p (ContinuousLinearMap.id ℝ E) (W1p.gradient u_W1p x),
              ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
          ∫ x in ball x₀ R, f x * φ x ∂μ := by
  let B : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  have : IsFiniteMeasure (μ.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hu_lip : ∀ x ∈ (B : Set E), |u x| ≤ |u x₀| + M₁ * R := fun x hx ↦ by
    have hmv := (convex_ball x₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hu.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ (TauCeti.norm_gradient_eq_norm_fderiv u z).symm.trans_le (hgrad_bd z hz))
      (mem_ball_self hR) hx
    have h1 : |u x - u x₀| ≤ M₁ * R := (Real.norm_eq_abs _ ▸ hmv).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le) hM₁)
    linarith [(abs_sub_abs_le_abs_sub (u x) (u x₀)).trans h1]
  have hu_lp : MemLp u (ENNReal.ofReal p) (μ.restrict (B : Set E)) :=
    MemLp.of_bound (hu.continuousOn.aestronglyMeasurable measurableSet_ball) (|u x₀| + M₁ * R)
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [Real.norm_eq_abs]; exact hu_lip x hx)
  have hgu_lp : MemLp (∇ u) (ENNReal.ofReal p) (μ.restrict (B : Set E)) :=
    MemLp.of_bound (((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).aestronglyMeasurable
      measurableSet_ball)
      M₁ (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hgrad_bd x hx)
  obtain ⟨u_W1p, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := μ) (Omega := B) (p := ENNReal.ofReal p) hu hu_lp hgu_lp
  exact ⟨u_W1p, hu_val, hu_grad, weakMetricPLaplace_of_weakPLaplace_ae hu_grad hsol⟩

end TestDensity

/-! ### 2. Quantitative Uniform `C^{1,α}` Hölder Gradient Estimate -/

section UniformHolderEstimate

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma ball_subset_ball_of_half {x₀ z : E} {R t : ℝ}
    (hz : z ∈ ball x₀ (R / 2)) (ht : t ≤ R / 2) : ball z t ⊆ ball x₀ R := fun y hy ↦ by
  rw [mem_ball] at hz hy ⊢; linarith [dist_triangle y z x₀]

private lemma restrict_closedBall_eq_restrict_ball (z : E) (r : ℝ) :
    (volume : Measure E).restrict (closedBall z r) = (volume : Measure E).restrict (ball z r) :=
  Measure.restrict_congr_set <| ae_eq_set.mpr
    ⟨by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume z r,
      by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]⟩

private lemma measureReal_ball_pos' (z : E) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure E).real (ball z r) :=
  ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne

private lemma volume_real_ball_eq (z : E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).real (ball z r) =
      r ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1) := by
  have hdim : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
  rw [measureReal_def, volume.addHaar_ball_of_pos z hr, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le (n + 1)), ← measureReal_def,
    ← Real.rpow_natCast r (n + 1)]
  norm_cast

private lemma setAverage_norm_le_rpow_setAverage_rpow {F : Type*} [NormedAddCommGroup F]
    {p : ℝ} (hp : 1 < p) {s : Set E}
    (hs_pos : 0 < (volume : Measure E).real s) (hs_fin : (volume : Measure E) s ≠ ⊤)
    {g : E → F} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict s)) :
    ⨍ x in s, ‖g x‖ ≤ (⨍ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate q p := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [q]; rw [one_lt_div hp1]; linarith,
      by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have : IsFiniteMeasure ((volume : Measure E).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun (_ : E) ↦ zero_le_one)
    (Eventually.of_forall fun x ↦ norm_nonneg (g x)) (memLp_const (1 : ℝ)) hg.norm
  simp only [one_mul, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one] at hhold
  have havg_eq : (volume : Measure E).real s ^ (1 / q) / (volume : Measure E).real s =
      ((volume : Measure E).real s)⁻¹ ^ (1 / p) := by
    rw [show 1 / q = 1 - 1 / p by dsimp only [q]; field_simp [hp0.ne', hp1.ne'],
      Real.rpow_sub hs_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
      div_self hs_pos.ne', Real.inv_rpow hs_pos.le, one_div]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc ((volume : Measure E).real s)⁻¹ * ∫ x in s, ‖g x‖
      ≤ ((volume : Measure E).real s)⁻¹ *
          ((volume : Measure E).real s ^ (1 / q) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hs_pos.le)
    _ = ((volume : Measure E).real s ^ (1 / q) / (volume : Measure E).real s) *
          (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by ring
    _ = (((volume : Measure E).real s)⁻¹ * ∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
        rw [havg_eq, Real.mul_rpow (inv_nonneg.mpr hs_pos.le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

private lemma uniform_morrey_step {p η δ A_G B_G R ε₀ C_it r₀ U_bound : ℝ}
    (hp0 : 0 < p) (hη0 : 0 < η) (hδ0 : 0 < δ) (hAG : 0 < A_G) (hBG : 0 < B_G)
    (hCit : 0 < C_it) (hr₀_pos : 0 < r₀) (hr₀_le_R2 : r₀ ≤ R / 2) (hr₀_le1 : r₀ ≤ 1)
    (hr₀_η : r₀ ^ η ≤ ε₀)
    (hiter : ∀ {φ : ℝ → ℝ} {R' B ε : ℝ}, 0 ≤ B → ε ≤ ε₀ →
      MonotoneOn φ (Ioc 0 R') → (∀ r ∈ Ioc 0 R', 0 ≤ φ r) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R' →
        φ ρ ≤ A_G * ((ρ / r) ^ ((n : ℝ) + 1) + ε) * φ r + B * r ^ ((n : ℝ) + 1 - δ)) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R' →
        φ ρ ≤ C_it * ((ρ / r) ^ ((n : ℝ) + 1 - δ) * φ r + B * ρ ^ ((n : ℝ) + 1 - δ)))
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_tot : ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ p ≤ U_bound)
    (hdecay_G : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ min (R / 2) 1 →
      ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) :
    ∀ z ∈ ball x₀ (R / 2), ∀ r, 0 < r → r ≤ r₀ →
      ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ≤
        (C_it * (r₀ ^ (-((n : ℝ) + 1 - δ)) * U_bound + B_G)) * r ^ ((n : ℝ) + 1 - δ) := by
  have hu_int_R : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball x₀ R) volume := by
    change Integrable _ (volume.restrict
      (({ carrier := ball x₀ R, is_open' := isOpen_ball } : Opens E) : Set E))
    simpa only [ENNReal.toReal_ofReal hp0.le] using (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  intro z hz r hr0 hrr₀; let φ : ℝ → ℝ := fun t ↦ ∫ x in ball z t, ‖W1p.gradient u x‖ ^ p
  have hφ_nn : ∀ t ∈ Ioc 0 r₀, 0 ≤ φ t := fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hφ_mono : MonotoneOn φ (Ioc 0 r₀) := fun _ _ _ hb hab ↦
    setIntegral_mono_set (hu_int_R.mono_set (ball_subset_ball_of_half hz (hb.2.trans hr₀_le_R2)))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall (ball_subset_ball hab))
  have hφ_step : ∀ s t, 0 < s → s ≤ t → t ≤ r₀ →
      φ s ≤ A_G * ((s / t) ^ ((n : ℝ) + 1) + r₀ ^ η) * φ t +
        B_G * t ^ ((n : ℝ) + 1 - δ) := fun s t hs hst htr₀ ↦ by
    have ht0 : 0 < t := hs.trans_le hst
    exact (hdecay_G hz hs hst (htr₀.trans (le_min hr₀_le_R2 hr₀_le1))).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow ht0.le htr₀ hη0.le)) hAG.le) (hφ_nn t ⟨ht0, htr₀⟩))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht0 (htr₀.trans hr₀_le1) (by linarith)) hBG.le))
  have hbound := hiter hBG.le hr₀_η hφ_mono hφ_nn hφ_step r r₀ hr0 hrr₀ le_rfl
  have hφr₀_le : φ r₀ ≤ U_bound := (setIntegral_mono_set hu_int_R
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Eventually.of_forall (ball_subset_ball_of_half hz hr₀_le_R2))).trans hu_tot
  refine (hbound.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hφr₀_le
    (Real.rpow_nonneg (div_nonneg hr0.le hr₀_pos.le) _)) le_rfl) hCit.le)).trans_eq ?_
  rw [Real.div_rpow hr0.le hr₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr₀_pos.le]; ring

private lemma uniform_osc_step {p α₀ η β δ σ A_E B_E R r₀ K_M : ℝ}
    (hp : 1 < p) (hη1 : η ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hδ_le_η2 : δ ≤ η / 2) (hδ_le_α : δ ≤ (1 - β) * α₀ / 2)
    (hσ_le_η : σ ≤ η / 4) (hσ_le_α : σ ≤ (1 - β) * α₀ / 2)
    (hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4)
    (hAE : 0 < A_E) (hBE : 0 < B_E) (hKM : 0 < K_M)
    (hr₀_pos : 0 < r₀) (hr₀_le_R2 : r₀ ≤ R / 2) (hr₀_le1 : r₀ ≤ 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : E}
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hdecay_E : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ r₀ →
      ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2))
    (hMorrey : ∀ z ∈ ball x₀ (R / 2), ∀ r, 0 < r → r ≤ r₀ →
      ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ≤ K_M * r ^ ((n : ℝ) + 1 - δ)) :
    let r₁ := min r₀ (r₀ ^ (1 / β))
    let M_osc := ((2 * A_E * K_M + B_E) / (volume : Measure E).real (ball (0 : E) 1)) ^ (1 / p)
    ∀ z ∈ ball x₀ (R / 2), ∀ t, 0 < t → t ≤ r₁ →
      ⨍ y in closedBall z t,
          ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
        M_osc * t ^ (σ / p) := by
  intro r₁ M_osc z hz t ht0 htr₁
  have hv₀_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) := measureReal_ball_pos' 0 one_pos
  have htr₀ : t ≤ r₀ := htr₁.trans (min_le_left _ _); have ht1 : t ≤ 1 := htr₀.trans hr₀_le1
  have hr_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
  have htr : t ≤ t ^ β := by
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1.le
  have hrr₀ : t ^ β ≤ r₀ := by
    have h2 := Real.rpow_le_rpow ht0.le (htr₁.trans (min_le_right _ _)) hβ0.le
    rwa [← Real.rpow_mul hr₀_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2
  have hexp1 : (t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ) ≤
      t ^ ((n : ℝ) + 1 + σ) := by
    rw [Real.div_rpow ht0.le hr_pos.le, div_eq_mul_inv, ← Real.rpow_mul ht0.le,
      ← Real.rpow_neg ht0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    have hβδ : β * δ ≤ δ := mul_le_of_le_one_left hδ0.le hβ1.le
    linarith [show ((n : ℝ) + 1 + α₀) + -(β * ((n : ℝ) + 1 + α₀)) + β * ((n : ℝ) + 1 - δ) =
      ((n : ℝ) + 1) + (1 - β) * α₀ - β * δ by ring]
  have hexp2 : (t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ) ≤ t ^ ((n : ℝ) + 1 + σ) := by
    rw [← Real.rpow_add hr_pos, ← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    linarith [mul_le_mul_of_nonneg_left
      (show (n : ℝ) + 1 + η / 2 ≤ η + ((n : ℝ) + 1 - δ) by linarith) hβ0.le]
  have hexp3 : (t ^ β) ^ ((n : ℝ) + 2) ≤ t ^ ((n : ℝ) + 1 + σ) := by
    rw [← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    linarith [mul_le_mul_of_nonneg_left
      (show (n : ℝ) + 1 + η / 2 ≤ (n : ℝ) + 2 by linarith) hβ0.le]
  have hLp_int : ∫ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
      (2 * A_E * K_M + B_E) * t ^ ((n : ℝ) + 1 + σ) := by
    have h1 := (hdecay_E hz ht0 htr hrr₀).trans (add_le_add (mul_le_mul_of_nonneg_left
      (hMorrey z hz (t ^ β) hr_pos hrr₀) (mul_nonneg hAE.le (by positivity))) le_rfl)
    have hAK : 0 ≤ A_E * K_M := mul_nonneg hAE.le hKM.le
    calc ∫ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p
        ≤ A_E * K_M * ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
            A_E * K_M * ((t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
            B_E * (t ^ β) ^ ((n : ℝ) + 2) := by linarith
      _ ≤ A_E * K_M * t ^ ((n : ℝ) + 1 + σ) + A_E * K_M * t ^ ((n : ℝ) + 1 + σ) +
            B_E * t ^ ((n : ℝ) + 1 + σ) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hexp1 hAK)
            (mul_le_mul_of_nonneg_left hexp2 hAK)) (mul_le_mul_of_nonneg_left hexp3 hBE.le)
      _ = (2 * A_E * K_M + B_E) * t ^ ((n : ℝ) + 1 + σ) := by ring
  have hLp_avg : ⨍ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
      ((2 * A_E * K_M + B_E) / (volume : Measure E).real (ball (0 : E) 1)) * t ^ σ := by
    rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq (n := n) z ht0]
    refine (mul_le_mul_of_nonneg_left hLp_int (by positivity :
      (0 : ℝ) ≤ (t ^ ((n : ℝ) + 1) * (volume : Measure E).real (ball (0 : E) 1))⁻¹)).trans_eq ?_
    rw [Real.rpow_add ht0 ((n : ℝ) + 1) σ]
    field_simp [(Real.rpow_pos_of_pos ht0 _).ne', hv₀_pos.ne']
  have : IsFiniteMeasure ((volume : Measure E).restrict (ball z t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 := setAverage_norm_le_rpow_setAverage_rpow hp (measureReal_ball_pos' z ht0)
    measure_ball_lt_top.ne (((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono_set volume (ball_subset_ball_of_half hz
        (htr₀.trans hr₀_le_R2)))).sub (memLp_const (⨍ w in ball z t, W1p.gradient u w)))
  have h2 := Real.rpow_le_rpow (average_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    hLp_avg (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le σ),
    ← Real.rpow_mul ht0.le, mul_one_div] at h2
  simpa only [Pi.sub_apply, restrict_closedBall_eq_restrict_ball] using h1.trans h2

private lemma ball_average_norm_le_of_gradient_bound {p M₁ R r₁ : ℝ} (hp : 1 < p) (hr₁_pos : 0 < r₁)
    (hr₁_le : r₁ ≤ R / 2) [Fact (1 ≤ ENNReal.ofReal p)] {x₀ z : E} (hz : z ∈ ball x₀ (R / 2))
    {u : E → ℝ} {uW : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (huW_grad : W1p.gradient uW =ᵐ[volume.restrict (ball x₀ R)] ∇ u)
    (hgrad_bd : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ M₁) :
    IntegrableOn (W1p.gradient uW : E → E) (closedBall z r₁) volume ∧
      ‖⨍ y in closedBall z r₁, W1p.gradient uW y‖ ≤ M₁ := by
  have hsub : ball z r₁ ⊆ ball x₀ R := ball_subset_ball_of_half hz hr₁_le
  have hinc : IntegrableOn (W1p.gradient uW : E → E) (closedBall z r₁) volume := by
    change Integrable _ ((volume : Measure E).restrict (closedBall z r₁))
    rw [restrict_closedBall_eq_restrict_ball]
    have : IsFiniteMeasure ((volume : Measure E).restrict (ball z r₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ((Lp.memLp (W1p.gradient uW)).mono_measure
      (Measure.restrict_mono_set volume hsub)).integrable
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  refine ⟨hinc, ?_⟩
  rw [restrict_closedBall_eq_restrict_ball]; have hvol_pos := measureReal_ball_pos' z hr₁_pos
  have h1 : ‖⨍ y in ball z r₁, W1p.gradient uW y‖ ≤ ⨍ y in ball z r₁, ‖W1p.gradient uW y‖ := by
    rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hvol_pos.le)
  have hnorm_int : IntegrableOn (fun y ↦ ‖W1p.gradient uW y‖) (ball z r₁) volume := by
    rw [IntegrableOn, restrict_closedBall_eq_restrict_ball] at hinc; exact hinc.norm
  have hm := integral_mono_ae hnorm_int (integrableOn_const (C := M₁) measure_ball_lt_top.ne) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huW_grad,
      ae_restrict_mem measurableSet_ball] with y hy hyb; rw [hy]; exact hgrad_bd y (hsub hyb))
  rw [setIntegral_const, smul_eq_mul] at hm; refine h1.trans ?_; rw [setAverage_eq, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hvol_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul])

/-- **Quantitative uniform `C^{1,α}` Hölder gradient estimate** for `C^1` weak solutions of
`-Δ_p u = f` (`1 < p < ∞`) on `ball x₀ R`. The exponent `α(n, p) ∈ (0, 1)` depends only on `(n, p)`,
and the Hölder constant `K` depends only on `(n, p, R, M₁, M_f)` — independent of `x₀`, `u`, and
`f`. -/
theorem exists_holderOnWith_gradient_of_weakPLaplace {p : ℝ} (hp : 1 < p) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ {R M₁ M_f : ℝ}, 0 < R → 0 ≤ M₁ → 0 ≤ M_f →
        ∃ K : ℝ≥0,
          ∀ {x₀ : E} {u f : E → ℝ},
            ContDiffOn ℝ 1 u (ball x₀ R) →
            AEStronglyMeasurable f (volume.restrict (ball x₀ R)) →
            (∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ M₁) →
            (∀ x ∈ ball x₀ R, |f x| ≤ M_f) →
            (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
              ∫ x in ball x₀ R, ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ =
                ∫ x in ball x₀ R, f x * φ x) →
            HolderOnWith K α (∇ u) (ball x₀ (R / 2)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨α₀, hα₀0, _, hGE⟩ := exists_metricPLaplace_growth_and_excess (n := n) hp
  let η : ℝ := min (p / 2) 1; have hη0 : 0 < η := lt_min (half_pos hp0) one_pos
  let β : ℝ := ((n : ℝ) + 1 + η / 4) / ((n : ℝ) + 1 + η / 2)
  have hden_pos : 0 < (n : ℝ) + 1 + η / 2 := by positivity
  have hβ0 : 0 < β := div_pos (by positivity) hden_pos
  have hβ1 : β < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4 := by
    dsimp only [β]; field_simp [hden_pos.ne']
  let δ : ℝ := min (η / 2) ((1 - β) * α₀ / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hη0) (by linarith [mul_pos (sub_pos.mpr hβ1) hα₀0])
  let σ : ℝ := min (η / 4) ((1 - β) * α₀ / 2)
  have hσ0 : 0 < σ := lt_min (by positivity) (by linarith [mul_pos (sub_pos.mpr hβ1) hα₀0])
  have hα0 : 0 < σ / p := div_pos hσ0 hp0
  let α : ℝ≥0 := Real.toNNReal (σ / p)
  have hα_coe : (α : ℝ) = σ / p := Real.coe_toNNReal (σ / p) hα0.le
  refine ⟨α, Real.toNNReal_pos.mpr hα0, by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hα_coe, div_lt_one hp0]
    linarith [min_le_left (η / 4) ((1 - β) * α₀ / 2), min_le_right (p / 2) 1],
    fun {R M₁ M_f} hR hM₁ hMf ↦ ?_⟩
  obtain ⟨A_G, B_G, A_E, B_E, hAG, hBG, hAE, hBE, hdecay⟩ :=
    hGE zero_lt_one le_rfl le_rfl zero_lt_one le_rfl le_rfl hMf
  obtain ⟨ε₀, C_it, hε₀, hCit, hiter⟩ :=
    TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add
      (A := A_G) (α := (n : ℝ) + 1) (β := (n : ℝ) + 1 - δ) (γ := (n : ℝ) + 1 - δ)
      hAG.le (by linarith) (by linarith)
  let r₀ : ℝ := min (min (R / 2) 1) (min ε₀ 1 ^ (1 / η))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (half_pos hR) one_pos) (Real.rpow_pos_of_pos (lt_min hε₀ one_pos) _)
  have hr₀_le_R2 : r₀ ≤ R / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le1 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_η : r₀ ^ η ≤ ε₀ := by
    have h2 := Real.rpow_le_rpow hr₀_pos.le (min_le_right (min (R / 2) 1) _) hη0.le
    rw [← Real.rpow_mul (lt_min hε₀ one_pos).le, one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
    exact h2.trans (min_le_left _ _)
  let v₀ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hv₀_pos : 0 < v₀ := measureReal_ball_pos' 0 one_pos
  let U_bound : ℝ := R ^ ((n : ℝ) + 1) * v₀ * M₁ ^ p
  let K_M : ℝ := C_it * (r₀ ^ (-((n : ℝ) + 1 - δ)) * U_bound + B_G)
  have hKM_pos : 0 < K_M := by positivity
  let r₁ : ℝ := min r₀ (r₀ ^ (1 / β))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (Real.rpow_pos_of_pos hr₀_pos _)
  let M_osc : ℝ := ((2 * A_E * K_M + B_E) / v₀) ^ (1 / p)
  let K : ℝ≥0 := Real.toNNReal (2 * 2 ^ (α : ℝ) *
    (2 ^ Module.finrank ℝ E / (1 - 2 ^ (-(α : ℝ))) * M_osc + M₁ * r₁ ^ (-(α : ℝ))))
  refine ⟨K, fun {x₀ u f} hu_c1 hf_meas hgrad_bd hf_bd hsol ↦ ?_⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨uW, _, huW_grad, huW_sol⟩ :=
    exists_w1p_weakMetricPLaplace_of_contDiffOn_ball p hR hM₁ hu_c1 hgrad_bd hsol
  have hu_int_R : IntegrableOn (fun x ↦ ‖W1p.gradient uW x‖ ^ p) (ball x₀ R) volume := by
    change Integrable _ (volume.restrict
      (({ carrier := ball x₀ R, is_open' := isOpen_ball } : Opens E) : Set E))
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp (W1p.gradient uW)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hu_tot : ∫ x in ball x₀ R, ‖W1p.gradient uW x‖ ^ p ≤ U_bound := by
    have hpt : (fun x ↦ ‖W1p.gradient uW x‖ ^ p) ≤ᵐ[volume.restrict (ball x₀ R)]
        fun _ ↦ M₁ ^ p := by
      filter_upwards [huW_grad, ae_restrict_mem measurableSet_ball] with x hx hxB
      rw [hx]; exact Real.rpow_le_rpow (norm_nonneg _) (hgrad_bd x hxB) hp0.le
    have hmono := integral_mono_ae hu_int_R (integrableOn_const measure_ball_lt_top.ne) hpt
    rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq (n := n) x₀ hR] at hmono
    exact hmono.trans_eq rfl
  have hball_decay : ∀ {z : E}, z ∈ ball x₀ (R / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ min (R / 2) 1 →
      (∫ x in ball z s, ‖W1p.gradient uW x‖ ^ p ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient uW x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) ∧
      (∫ x in ball z s, ‖W1p.gradient uW x - ⨍ y in ball z s, W1p.gradient uW y‖ ^ p ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient uW x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2)) := by
    intro z hz s r hs hsr hrm
    have hsub : ball z r ⊆ ball x₀ R := ball_subset_ball_of_half hz (hrm.trans (min_le_left _ _))
    exact hdecay (hs.trans_le hsr) (hrm.trans (min_le_right _ _)) hsub
      aestronglyMeasurable_const aestronglyMeasurable_const
      (hf_meas.mono_measure (Measure.restrict_mono_set volume hsub))
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ by rw [sub_self, abs_zero, zero_mul])
      (fun _ _ _ _ ↦ rfl)
      (fun _ _ ξ ↦ by
        rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
        exact ⟨le_rfl, le_rfl⟩)
      (fun _ _ ↦ by rw [sub_self, norm_zero, zero_mul])
      (ae_restrict_of_ae_restrict_of_subset hsub (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hf_bd x hx))
      huW_sol hs hsr
  have hMorrey := uniform_morrey_step (n := n) hp0 hη0 hδ0 hAG hBG hCit hr₀_pos hr₀_le_R2
    hr₀_le1 hr₀_η hiter hu_tot (fun {_} hz {_ _} hs hsr hrm ↦ (hball_decay hz hs hsr hrm).1)
  have hosc := uniform_osc_step (n := n) hp (min_le_right _ _) hβ0 hβ1 hδ0
    (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) hβ_eq
    hAE hBE hKM_pos hr₀_pos hr₀_le_R2 hr₀_le1 (u := uW) (fun {_} hz {_ _} hs hsr hrr₀ ↦
      (hball_decay hz hs hsr (le_min (hrr₀.trans hr₀_le_R2) (hrr₀.trans hr₀_le1))).2) hMorrey
  have havg_closed : ∀ z ∈ ball x₀ (R / 2),
      IntegrableOn (W1p.gradient uW : E → E) (closedBall z r₁) volume ∧
        ‖⨍ y in closedBall z r₁, W1p.gradient uW y‖ ≤ M₁ := fun z hz ↦
    ball_average_norm_le_of_gradient_bound hp hr₁_pos ((min_le_left _ _).trans hr₀_le_R2) hz
      huW_grad hgrad_bd
  have hhold_rep := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    (μ := (volume : Measure E)) (f := (W1p.gradient uW : E → E)) (α := α)
    (S := ball x₀ (R / 2)) (ρ := r₁) (M := M_osc) (B := M₁) (Real.toNNReal_pos.mpr hα0)
    hr₁_pos (fun z hz ↦ (havg_closed z hz).1)
    (fun z hz t ht0 htr₁ ↦ by rw [hα_coe]; exact hosc z hz t ht0 htr₁)
    (fun z hz ↦ (havg_closed z hz).2)
  have heq_rep : EqOn (preciseRepresentative volume (W1p.gradient uW : E → E)) (∇ u) (ball x₀ R) :=
    eqOn_preciseRepresentative_of_continuousOn isOpen_ball (W1p.locallyIntegrableOn_gradient uW)
      huW_grad ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (hu_c1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl))
  intro x hx y hy
  rw [← heq_rep (ball_subset_ball (half_le_self hR.le) hx),
    ← heq_rep (ball_subset_ball (half_le_self hR.le) hy)]
  exact hhold_rep x hx y hy

end UniformHolderEstimate

/-! ### 3. `C^1_{loc}(E)` Compactness via Arzelà–Ascoli and Diagonal Extraction -/

section C1LocCompactness

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma exists_diag_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ → ∃ η : ℕ → ℕ, StrictMono η ∧ P m (ψ ∘ η))
    (hsub : ∀ m {ψ η : ℕ → ℕ}, StrictMono ψ → StrictMono η → P m ψ → P m (ψ ∘ η))
    (hshift : ∀ m {ψ : ℕ → ℕ}, StrictMono ψ → P m (fun k ↦ ψ (k + m)) → P m ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  let next : ∀ m (p : { ψ : ℕ → ℕ // StrictMono ψ }),
      { η : ℕ → ℕ // StrictMono η ∧ P m (p.1 ∘ η) } :=
    fun m p ↦ let h := hstep m p.1 p.2; ⟨h.choose, h.choose_spec⟩
  let seq : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } := Nat.rec
    (let r := next 0 ⟨id, strictMono_id⟩; ⟨id ∘ r.1, strictMono_id.comp r.2.1⟩)
    (fun m prev ↦ let r := next (m + 1) prev; ⟨prev.1 ∘ r.1, prev.2.comp r.2.1⟩)
  have hP_seq : ∀ m, P m (seq m).1 := fun m ↦ by
    cases m with
    | zero => exact (next 0 ⟨id, strictMono_id⟩).2.2
    | succ k => exact (next (k + 1) (seq k)).2.2
  have hfactor : ∀ m d, ∃ β : ℕ → ℕ, StrictMono β ∧ (seq (m + d)).1 = (seq m).1 ∘ β := by
    intro m d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨β, hβ, hEq⟩ := ih; let r := next (m + d + 1) (seq (m + d))
      exact ⟨β ∘ r.1, hβ.comp r.2.1, congrArg (· ∘ r.1) hEq⟩
  let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((next (n + 1) (seq n)).2.1.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun m ↦ hshift m hφ_mono ?_⟩
  choose β hβ_mono hβ_eq using hfactor m
  let γ : ℕ → ℕ := fun k ↦ β k (m + k)
  have hγ_eq : (fun k ↦ φ (k + m)) = (seq m).1 ∘ γ := funext fun k ↦ by
    change (seq (k + m)).1 (k + m) = (seq m).1 (β k (m + k)); rw [Nat.add_comm k m, hβ_eq k]; rfl
  have hγ_mono : StrictMono γ := strictMono_nat_of_lt_succ fun k ↦ (seq m).2.lt_iff_lt.mp <| by
    have hlt := hφ_mono (show k + m < k + 1 + m by omega)
    simpa only [congrFun hγ_eq k, congrFun hγ_eq (k + 1), Function.comp_apply] using hlt
  rw [hγ_eq]; exact hsub m (seq m).2 hγ_mono (hP_seq m)

private lemma tendstoUniformlyOn_comp_mono {α β : Type*} [PseudoMetricSpace β]
    {f : ℕ → α → β} {v : α → β} {s : Set α} (hf : TendstoUniformlyOn f v atTop s)
    {η : ℕ → ℕ} (hη : StrictMono η) : TendstoUniformlyOn (fun k ↦ f (η k)) v atTop s :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    hη.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hf ε hε)

private lemma tendstoUniformlyOn_of_add_nat {α β : Type*} [PseudoMetricSpace β]
    {f : ℕ → α → β} {v : α → β} {s : Set α} (m : ℕ)
    (hf : TendstoUniformlyOn (fun k ↦ f (k + m)) v atTop s) :
    TendstoUniformlyOn f v atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢; intro ε hε
  obtain ⟨M, hM⟩ := (hf ε hε).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨M + m, fun k hk x hx ↦ ?_⟩
  have h1 := hM (k - m) (by omega) x hx; rwa [Nat.sub_add_cancel (by omega)] at h1

private lemma equicontinuousOn_of_holderOnWith {ι X F : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace F] {S : Set X} {K α : ℝ≥0} (hα : 0 < α) {f : ι → X → F}
    (hf : ∀ i, HolderOnWith K α (f i) S) : EquicontinuousOn f S := by
  have hc : Continuous (fun d : ℝ ↦ (K : ℝ) * d ^ (α : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (NNReal.coe_nonneg α))
  refine (equicontinuous_restrict_iff f).mp <| Metric.equicontinuous_of_continuity_modulus
    (fun d ↦ (K : ℝ) * d ^ (α : ℝ))
    (by simpa [Real.zero_rpow (NNReal.coe_pos.mpr hα).ne'] using hc.tendsto 0)
    (fun i (x : S) ↦ f i x) fun x y i ↦ by simpa only [Subtype.dist_eq] using (hf i).dist_le x.2 y.2

private lemma equicontinuousOn_of_contDiffOn_norm_gradient_le {R₀ R M₁ : ℝ}
    (hRR₀ : R < R₀) {u : ℕ → E → ℝ} (hu_c1 : ∀ k, ContDiffOn ℝ 1 (u k) (ball (0 : E) R₀))
    (hu_grad : ∀ k, ∀ x ∈ ball (0 : E) R₀, ‖∇ (u k) x‖ ≤ M₁) :
    EquicontinuousOn u (closedBall (0 : E) R) := by
  have hc : Continuous (fun d : ℝ ↦ M₁ * d) := continuous_const.mul continuous_id
  have hb_lim : Tendsto (fun d : ℝ ↦ M₁ * d) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hc.tendsto 0
  refine (equicontinuous_restrict_iff u).mp <|
    Metric.equicontinuous_of_continuity_modulus (fun d ↦ M₁ * d) hb_lim
      (fun k (x : closedBall (0 : E) R) ↦ u k x) fun x y k ↦ ?_
  have hmv := (convex_ball (0 : E) R₀).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((hu_c1 k).differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hu_grad k z hz)
    (closedBall_subset_ball hRR₀ y.2) (closedBall_subset_ball hRR₀ x.2)
  simpa only [Subtype.dist_eq, dist_eq_norm] using hmv

private lemma exists_subseq_tendstoUniformlyOn_pair_closedBall {R M₀ M₁ : ℝ} {u : ℕ → E → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closedBall (0 : E) R))
    (hg_cont : ∀ k, ContinuousOn (∇ (u k)) (closedBall (0 : E) R))
    (hu_bd : ∀ k, ∀ x ∈ closedBall (0 : E) R, |u k x| ≤ M₀ ∧ ‖∇ (u k) x‖ ≤ M₁)
    (hu_eq : EquicontinuousOn u (closedBall (0 : E) R))
    (hg_eq : EquicontinuousOn (fun k ↦ ∇ (u k)) (closedBall (0 : E) R)) :
    ∃ (η : ℕ → ℕ) (v : E → ℝ) (g : E → E), StrictMono η ∧
      TendstoUniformlyOn (fun m ↦ u (η m)) v atTop (closedBall (0 : E) R) ∧
      TendstoUniformlyOn (fun m ↦ ∇ (u (η m))) g atTop (closedBall (0 : E) R) := by
  classical
  let K : Set E := closedBall (0 : E) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  let F : ℕ → C(K, ℝ × E) := fun k ↦ ⟨fun x ↦ (u k x, ∇ (u k) x),
    (continuousOn_iff_continuous_domRestrict.mp (hu_cont k)).prodMk
      (continuousOn_iff_continuous_domRestrict.mp (hg_cont k))⟩
  have hF_eq : Equicontinuous fun k ↦ ⇑(F k) := fun x₀ ↦ by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.equicontinuousAt_iff.mp
      (((equicontinuous_restrict_iff u).mpr hu_eq) x₀) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.equicontinuousAt_iff.mp
      (((equicontinuous_restrict_iff (fun k ↦ ∇ (u k))).mpr hg_eq) x₀) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx k ↦ ?_⟩; rw [Prod.dist_eq, max_lt_iff]
    exact ⟨h₁ x (hx.trans_le (min_le_left _ _)) k, h₂ x (hx.trans_le (min_le_right _ _)) k⟩
  have hQ : IsCompact (closedBall (0 : ℝ) M₀ ×ˢ closedBall (0 : E) M₁) :=
    (isCompact_closedBall 0 M₀).prod (isCompact_closedBall 0 M₁)
  obtain ⟨F_lim, -, η, hη, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_eq fun x ↦
      ⟨closedBall (0 : ℝ) M₀ ×ˢ closedBall (0 : E) M₁, hQ, fun k ↦
        ⟨by change u k x ∈ closedBall 0 M₀
            simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using (hu_bd k x x.2).1,
         by change ∇ (u k) x ∈ closedBall 0 M₁
            simpa only [mem_closedBall, dist_zero_right] using (hu_bd k x x.2).2⟩⟩).tendsto_subseq
      (fun k ↦ subset_closure (mem_range_self k))
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  let v : E → ℝ := fun x ↦ if hx : x ∈ K then (F_lim ⟨x, hx⟩).1 else 0
  let g : E → E := fun x ↦ if hx : x ∈ K then (F_lim ⟨x, hx⟩).2 else 0
  refine ⟨η, v, g, hη, ?_, ?_⟩ <;>
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨M, hM⟩ := (Metric.tendstoUniformly_iff.mp hunif ε hε).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨M, fun m hm x hx ↦ ?_⟩
    have hp := hM m hm ⟨x, hx⟩; rw [Prod.dist_eq] at hp
    first
    | exact (show v x = (F_lim ⟨x, hx⟩).1 from dite_eq_left hx) ▸ (le_max_left _ _).trans_lt hp
    | exact (show g x = (F_lim ⟨x, hx⟩).2 from dite_eq_left hx) ▸ (le_max_right _ _).trans_lt hp

/-- If `u_m` are `C^1` on expanding balls `ball 0 (r_m)` (`r_m → ∞`) and `(u_m, ∇u_m)` converge
uniformly to `(v, g)` on every compact ball `closedBall 0 R`, then `v` is globally `C^1` on `E` and
`∇v = g`. -/
theorem contDiff_one_of_tendstoUniformlyOn_ball {u : ℕ → E → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hu : ∀ m, ContDiffOn ℝ 1 (u m) (ball 0 (r m)))
    {v : E → ℝ} {g : E → E}
    (huv : ∀ R > 0, TendstoUniformlyOn u v atTop (closedBall (0 : E) R))
    (hug : ∀ R > 0, TendstoUniformlyOn (fun m ↦ ∇ (u m)) g atTop (closedBall (0 : E) R)) :
    ContDiff ℝ 1 v ∧ ∇ v = g := by
  have hfderiv : ∀ x : E, HasFDerivAt v (innerSL ℝ (g x)) x := fun x ↦ by
    let R : ℝ := ‖x‖ + 1; have hR : 0 < R := by positivity
    obtain ⟨N, hN⟩ := (hr.eventually_ge_atTop R).exists_forall_of_atTop
    have hug_shift := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).uniformContinuous.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_comp_mono ((hug R hR).mono ball_subset_closedBall)
        (fun a b hab ↦ Nat.add_lt_add_right hab N))
    refine hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hug_shift (fun m y hy ↦ ?_)
      (fun y hy ↦ ((huv R hR).tendsto_at (ball_subset_closedBall hy)).comp
        (tendsto_add_atTop_nat N)) (by simp [R, mem_ball, dist_zero_right])
    have hy_r : y ∈ ball (0 : E) (r (m + N)) := ball_subset_ball (hN (m + N) (by omega)) hy
    have hd := (((hu (m + N)).differentiableOn one_ne_zero y hy_r).differentiableAt
      (isOpen_ball.mem_nhds hy_r)).hasFDerivAt
    refine hd.congr_fderiv ?_; rw [← toDual_gradient]; ext w; rfl
  have hgrad_eq : ∇ v = g := funext fun x ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hfderiv x)).gradient
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ by
    let R : ℝ := ‖x‖ + 1; have hR : 0 < R := by positivity
    obtain ⟨N, hN⟩ := (hr.eventually_ge_atTop R).exists_forall_of_atTop
    have hcont_m : ∀ m ≥ N, ContinuousOn (∇ (u m)) (ball (0 : E) R) := fun m hm ↦
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((hu m).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono (ball_subset_ball (hN m hm))
    exact (((hug R hR).mono ball_subset_closedBall).continuousOn
      (eventually_atTop.mpr ⟨N, hcont_m⟩).frequently).continuousAt
      (isOpen_ball.mem_nhds (by simp [R, mem_ball, dist_zero_right]))
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfderiv x).differentiableAt, ?_⟩, hgrad_eq⟩
  rw [show fderiv ℝ v = fun x ↦ innerSL ℝ (g x) from funext fun x ↦ (hfderiv x).fderiv]
  exact (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp hg_cont

/-- General `C^1_{loc}(E)` compactness theorem via Arzelà–Ascoli and Cantor diagonalization:
a sequence `u_k` of `C^1` functions on expanding balls `ball 0 (r_k)` (`r_k → ∞`) with uniform
`C^1` bounds and eventual gradient equicontinuity on every compact ball admits a subsequence
converging in `C^1_{loc}(E)` to a global `C^1` function `v`. -/
theorem exists_subseq_tendstoUniformlyOn_c1_of_equicontinuous
    {r_k : ℕ → ℝ} (hr_lim : Tendsto r_k atTop atTop)
    {u_k : ℕ → E → ℝ} (hu_c1 : ∀ k, ContDiffOn ℝ 1 (u_k k) (ball 0 (r_k k)))
    (hu_bd : ∀ R > 0, ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∀ᶠ k in atTop,
      ∀ x ∈ closedBall (0 : E) R, |u_k k x| ≤ M₀ ∧ ‖∇ (u_k k) x‖ ≤ M₁)
    (hgrad_eq : ∀ R > 0, ∃ N : ℕ,
      EquicontinuousOn (fun m ↦ ∇ (u_k (m + N))) (closedBall (0 : E) R)) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ ContDiff ℝ 1 v ∧
      ∀ R > 0,
        TendstoUniformlyOn (fun m ↦ u_k (φ m)) v atTop (closedBall (0 : E) R) ∧
        TendstoUniformlyOn (fun m ↦ ∇ (u_k (φ m))) (∇ v) atTop (closedBall (0 : E) R) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦ ∃ (v_m : E → ℝ) (g_m : E → E),
    TendstoUniformlyOn (fun j ↦ u_k (ψ j)) v_m atTop (closedBall (0 : E) ((m : ℝ) + 1)) ∧
    TendstoUniformlyOn (fun j ↦ ∇ (u_k (ψ j))) g_m atTop (closedBall (0 : E) ((m : ℝ) + 1))
  have hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ → ∃ η : ℕ → ℕ, StrictMono η ∧ P m (ψ ∘ η) := by
    intro m ψ hψ; let R : ℝ := (m : ℝ) + 1
    obtain ⟨M₀, _, M₁, _, hbd⟩ := hu_bd (R + 1) (by positivity)
    obtain ⟨N_eq, heq_base⟩ := hgrad_eq R (by positivity)
    obtain ⟨N_bd, hN_bd⟩ := eventually_atTop.mp hbd
    obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp (hr_lim.eventually_ge_atTop (R + 1))
    let N : ℕ := max (max N_eq N_bd) N_r
    have hN_ge : ∀ j, N ≤ ψ (j + N) := fun j ↦ le_trans (Nat.le_add_left N j) (hψ.id_le (j + N))
    have hu_sub_c1 : ∀ j, ContDiffOn ℝ 1 (u_k (ψ (j + N))) (ball (0 : E) (R + 1)) := fun j ↦
      (hu_c1 (ψ (j + N))).mono (ball_subset_ball
        (hN_r (ψ (j + N)) (le_trans (le_max_right _ _) (hN_ge j))))
    have hg_equi : EquicontinuousOn (fun j ↦ ∇ (u_k (ψ (j + N)))) (closedBall (0 : E) R) := by
      intro x₀ hx₀ U hU; filter_upwards [heq_base x₀ hx₀ U hU] with x hx j
      simpa only [Nat.sub_add_cancel
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hN_ge j))] using
        hx (ψ (j + N) - N_eq)
    obtain ⟨η₀, v_m, g_m, hη₀, hv_unif, hg_unif⟩ := exists_subseq_tendstoUniformlyOn_pair_closedBall
      (fun j ↦ (hu_sub_c1 j).continuousOn.mono (closedBall_subset_ball (by linarith)))
      (fun j ↦ ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((hu_sub_c1 j).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono
        (closedBall_subset_ball (by linarith)))
      (fun j x hx ↦ hN_bd (ψ (j + N))
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hN_ge j)) x
        (closedBall_subset_closedBall (by linarith) hx))
      (equicontinuousOn_of_contDiffOn_norm_gradient_le (by linarith : R < R + 1) hu_sub_c1
        fun j x hx ↦ (hN_bd (ψ (j + N)) (le_trans (le_trans (le_max_right _ _)
          (le_max_left _ _)) (hN_ge j)) x (ball_subset_closedBall hx)).2) hg_equi
    exact ⟨fun j ↦ η₀ j + N, fun _ _ hab ↦ Nat.add_lt_add_right (hη₀ hab) N, v_m, g_m,
      hv_unif, hg_unif⟩
  obtain ⟨φ, hφ_mono, hPφ⟩ := exists_diag_subseq hstep
    (fun m _ _ _ hη ⟨v_m, g_m, hv, hg⟩ ↦
      ⟨v_m, g_m, tendstoUniformlyOn_comp_mono hv hη, tendstoUniformlyOn_comp_mono hg hη⟩)
    (fun m _ _ ⟨v_m, g_m, hv, hg⟩ ↦
      ⟨v_m, g_m, tendstoUniformlyOn_of_add_nat m hv, tendstoUniformlyOn_of_add_nat m hg⟩)
  let v : E → ℝ := fun x ↦ limUnder atTop (fun m ↦ u_k (φ m) x)
  let g : E → E := fun x ↦ limUnder atTop (fun m ↦ ∇ (u_k (φ m)) x)
  have huv_ball : ∀ R > 0, TendstoUniformlyOn (fun m ↦ u_k (φ m)) v atTop (closedBall (0 : E) R) :=
    fun R _ ↦ by
      obtain ⟨m, _⟩ := exists_nat_ge R; obtain ⟨v_m, _, hv_m, _⟩ := hPφ m
      have hsub : closedBall (0 : E) R ⊆ closedBall (0 : E) ((m : ℝ) + 1) :=
        closedBall_subset_closedBall (by linarith)
      exact (hv_m.mono hsub).congr_right fun x hx ↦ (hv_m.tendsto_at (hsub hx)).limUnder_eq.symm
  have hug_ball : ∀ R > 0,
      TendstoUniformlyOn (fun m ↦ ∇ (u_k (φ m))) g atTop (closedBall (0 : E) R) := fun R _ ↦ by
    obtain ⟨m, _⟩ := exists_nat_ge R; obtain ⟨_, g_m, _, hg_m⟩ := hPφ m
    have hsub : closedBall (0 : E) R ⊆ closedBall (0 : E) ((m : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith)
    exact (hg_m.mono hsub).congr_right fun x hx ↦ (hg_m.tendsto_at (hsub hx)).limUnder_eq.symm
  obtain ⟨hv_c1, hgrad_eq_v⟩ := contDiff_one_of_tendstoUniformlyOn_ball
    (hr_lim.comp hφ_mono.tendsto_atTop) (fun m ↦ hu_c1 (φ m)) huv_ball hug_ball
  exact ⟨φ, v, hφ_mono, hv_c1, fun R hR ↦ ⟨huv_ball R hR, hgrad_eq_v ▸ hug_ball R hR⟩⟩

/-- **`C^1_{loc}(E)` compactness for weak `p`-Laplace solutions (`1 < p < ∞`)**: if `u_k` are
`C^1` weak solutions of `-Δ_p u_k = f_k` on expanding balls `ball 0 (r_k)` (`r_k → ∞`) with
uniform local `C^1` bounds and uniform local `L^∞` forcing bounds on compact balls, then a
subsequence converges in `C^1_{loc}(E)` to a global `C^1` function `v`. -/
theorem exists_subseq_tendstoUniformlyOn_c1_of_weakPLaplace {p : ℝ} (hp : 1 < p)
    {r_k : ℕ → ℝ} (hr_lim : Tendsto r_k atTop atTop)
    {u_k : ℕ → E → ℝ} (hu_c1 : ∀ k, ContDiffOn ℝ 1 (u_k k) (ball 0 (r_k k)))
    (hu_bd : ∀ R > 0, ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∀ᶠ k in atTop,
      ∀ x ∈ closedBall (0 : E) R, |u_k k x| ≤ M₀ ∧ ‖∇ (u_k k) x‖ ≤ M₁)
    {f_k : ℕ → E → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f_k k) (volume.restrict (ball 0 (r_k k))))
    (hf_bd : ∀ R > 0, ∃ M_f ≥ 0, ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) R, |f_k k x| ≤ M_f)
    (hsol : ∀ k, ∀ φ : 𝓓(⟨ball (0 : E) (r_k k), isOpen_ball⟩, ℝ),
      ∫ x in ball 0 (r_k k), ⟪pLaplaceVec p (∇ (u_k k) x), ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x in ball 0 (r_k k), f_k k x * φ x) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ ContDiff ℝ 1 v ∧
      ∀ R > 0, TendstoUniformlyOn (fun m ↦ u_k (φ m)) v atTop (closedBall (0 : E) R) ∧
        TendstoUniformlyOn (fun m ↦ ∇ (u_k (φ m))) (∇ v) atTop (closedBall (0 : E) R) := by
  obtain ⟨α, hα0, _, hreg⟩ := exists_holderOnWith_gradient_of_weakPLaplace (n := n) hp
  refine exists_subseq_tendstoUniformlyOn_c1_of_equicontinuous hr_lim hu_c1 hu_bd fun R _ ↦ ?_
  let R' : ℝ := 2 * (R + 1); obtain ⟨_, _, M₁, hM₁, hu_ev⟩ := hu_bd R' (by positivity)
  obtain ⟨M_f, hMf, hf_ev⟩ := hf_bd R' (by positivity)
  obtain ⟨K, hK⟩ := hreg (by positivity : 0 < R') hM₁ hMf
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hr_lim.eventually_ge_atTop R').and (hu_ev.and hf_ev))
  refine ⟨N, equicontinuousOn_of_holderOnWith (K := K) hα0 fun m ↦ ?_⟩
  obtain ⟨hr_m, hu_m, hf_m⟩ := hN (m + N) (by omega)
  have hsub : ball (0 : E) R' ⊆ ball (0 : E) (r_k (m + N)) := ball_subset_ball hr_m
  have hhold := hK ((hu_c1 (m + N)).mono hsub)
    ((hf_meas (m + N)).mono_measure (Measure.restrict_mono_set volume hsub))
    (fun x hx ↦ (hu_m x (ball_subset_closedBall hx)).2)
    (fun x hx ↦ hf_m x (ball_subset_closedBall hx))
    (weakPLaplace_mono_opens (SetLike.coe_subset_coe.mp hsub) (hsol (m + N)))
  rw [show R' / 2 = R + 1 by dsimp only [R']; ring] at hhold
  exact hhold.mono (closedBall_subset_ball (by linarith))

end C1LocCompactness

/-! ### 4. Weak-Limit Stability for `-Δ_p u = g` -/

section WeakLimitStability

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Weak-limit stability under `C^1_{loc}(E)` convergence and locally `L^1`-dominated forcing**:
if `u_m` are `C^1` weak solutions of `-Δ_p u_m = g_m` on expanding balls `ball 0 (r_m)`
(`r_m → ∞`), `(u_m, ∇u_m) → (v, ∇v)` uniformly on compact balls, and `g_m → g` a.e. with
uniform local `L^1` domination on compact balls, then `v` is a global `C^1` weak solution of
`-Δ_p v = g` on `E`, tested against both `𝓓(E, ℝ)` and all compactly supported `C^1` functions. -/
theorem weakPLaplace_limit_of_tendstoUniformlyOn_dominated {p : ℝ} (hp : 1 < p)
    {r_m : ℕ → ℝ} (hr_lim : Tendsto r_m atTop atTop)
    {u_m : ℕ → E → ℝ} (hu_c1 : ∀ m, ContDiffOn ℝ 1 (u_m m) (ball 0 (r_m m)))
    {v : E → ℝ}
    (huv : ∀ R > 0, TendstoUniformlyOn u_m v atTop (closedBall (0 : E) R))
    (hug : ∀ R > 0, TendstoUniformlyOn (fun m ↦ ∇ (u_m m)) (∇ v) atTop (closedBall (0 : E) R))
    {g_m : ℕ → E → ℝ} {g : E → ℝ}
    (hg_meas : ∀ m, AEStronglyMeasurable (g_m m) (volume.restrict (ball 0 (r_m m))))
    (hg_ae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ g_m m x) atTop (𝓝 (g x)))
    (hg_dom : ∀ R > 0, ∃ B : E → ℝ, IntegrableOn B (closedBall (0 : E) R) volume ∧
      ∀ᶠ m in atTop, ∀ᵐ x ∂volume.restrict (closedBall (0 : E) R), |g_m m x| ≤ B x)
    (hsol : ∀ m, ∀ φ : 𝓓(⟨ball (0 : E) (r_m m), isOpen_ball⟩, ℝ),
      ∫ x in ball 0 (r_m m), ⟪pLaplaceVec p (∇ (u_m m) x), ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x in ball 0 (r_m m), g_m m x * φ x) :
    ContDiff ℝ 1 v ∧
    LocallyIntegrable g volume ∧
    (∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪pLaplaceVec p (∇ v x), ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x, g x * φ x) ∧
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ⟪pLaplaceVec p (∇ v x), ∇ ψ x⟫_ℝ = ∫ x, g x * ψ x) := by
  obtain ⟨hv_c1, -⟩ := contDiff_one_of_tendstoUniformlyOn_ball hr_lim hu_c1 huv hug
  have hg_loc : LocallyIntegrable g volume := locallyIntegrable_iff.mpr fun K hK ↦ by
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : E); let R : ℝ := max R₀ 1
    obtain ⟨B, hB_int, hB_dom⟩ := hg_dom R (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hr_lim.eventually_ge_atTop (R + 1)).and hB_dom)
    have hg_meas_R := aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hg_meas (k + N)).mono_measure (Measure.restrict_mono_set volume
        (closedBall_subset_ball (by linarith [(hN (k + N) (Nat.le_add_left N k)).1] :
          R < r_m (k + N)))))
      ((ae_restrict_of_ae hg_ae).mono fun x hx ↦ hx.comp (tendsto_add_atTop_nat N))
    have hbd_g : ∀ᵐ x ∂volume.restrict (closedBall (0 : E) R), ‖g x‖ ≤ B x := by
      filter_upwards [ae_restrict_of_ae hg_ae,
        ae_all_iff.mpr fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2] with x hx_lim hx_bd
      rw [Real.norm_eq_abs]
      exact le_of_tendsto (hx_lim.comp (tendsto_add_atTop_nat N)).abs (Eventually.of_forall hx_bd)
    exact IntegrableOn.mono_set (hB_int.mono' hg_meas_R hbd_g)
      (hKR₀.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _))))
  have htest_top : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪pLaplaceVec p (∇ v x), ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x, g x * φ x := fun φ ↦ by
    obtain ⟨R₀, hKR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
    let R : ℝ := max R₀ 1 + 1; have hR : 0 < R := by positivity
    have hK_ball : tsupport (φ : E → ℝ) ⊆ ball (0 : E) R :=
      hKR₀.trans (ball_subset_ball (by linarith [le_max_left R₀ 1]))
    let K' : Set E := closedBall (0 : E) R; have hK' : IsCompact K' := isCompact_closedBall 0 R
    have hK_cb : tsupport (φ : E → ℝ) ⊆ K' := hK_ball.trans ball_subset_closedBall
    obtain ⟨B, hB_int, hB_dom⟩ := hg_dom R hR
    obtain ⟨M_φ0, hMφ0⟩ := hK'.exists_bound_of_continuousOn φ.continuous.continuousOn
    obtain ⟨M_gφ0, hMgφ0⟩ := hK'.exists_bound_of_continuousOn
      (φ.contDiff.continuous_gradient (by simp)).continuousOn
    obtain ⟨M_v0, hMv0⟩ := hK'.exists_bound_of_continuousOn
      (hv_c1.continuous_gradient one_ne_zero).continuousOn
    let M_φ : ℝ := max M_φ0 0; let M_v : ℝ := max M_v0 0 + 1
    have hunif_1 : ∀ᶠ m in atTop, ∀ x ∈ K', dist (∇ (u_m m) x) (∇ v x) < 1 :=
      ((Metric.tendstoUniformlyOn_iff.mp (hug R hR)) 1 one_pos).mono fun _ hm x hx ↦
        (dist_comm _ _).trans_lt (hm x hx)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hr_lim.eventually_ge_atTop (R + 1)).and (hB_dom.and hunif_1))
    have hLHS_tend : Tendsto (fun k ↦ ∫ x in K',
          ⟪pLaplaceVec p (∇ (u_m (k + N)) x), ∇ (φ : E → ℝ) x⟫_ℝ) atTop
        (𝓝 (∫ x in K', ⟪pLaplaceVec p (∇ v x), ∇ (φ : E → ℝ) x⟫_ℝ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_v ^ (p - 1) * max M_gφ0 0)
        (fun k ↦ (((continuous_pLaplaceVec hp).comp_continuousOn
          (((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
            ((hu_c1 (k + N)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono
            (closedBall_subset_ball (by linarith [(hN (k + N) (Nat.le_add_left N k)).1] :
              R < r_m (k + N))))).inner
          (φ.contDiff.continuous_gradient (by simp)).continuousOn).aestronglyMeasurable
          hK'.measurableSet)
        (integrableOn_const hK'.measure_lt_top.ne) (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem hK'.measurableSet] with x hx
        have htri := norm_add_le (∇ v x) (∇ (u_m (k + N)) x - ∇ v x)
        rw [add_sub_cancel, ← dist_eq_norm] at htri
        have hbd_grad : ‖∇ (u_m (k + N)) x‖ ≤ M_v := by
          linarith [(hMv0 x hx).trans (le_max_left M_v0 0),
            (hN (k + N) (Nat.le_add_left N k)).2.2 x hx]
        rw [Real.norm_eq_abs]
        exact (abs_inner_pLaplaceVec_le hp _ _).trans (mul_le_mul
          (Real.rpow_le_rpow (norm_nonneg _) hbd_grad (sub_pos.mpr hp).le)
          ((hMgφ0 x hx).trans (le_max_left M_gφ0 0)) (norm_nonneg _)
          (Real.rpow_nonneg (by positivity) _))
      · refine Eventually.of_forall fun x ↦ ?_
        by_cases hx : x ∈ K'
        · exact (((continuous_pLaplaceVec hp).tendsto _).comp
            (((hug R hR).tendsto_at hx).comp (tendsto_add_atTop_nat N))).inner tendsto_const_nhds
        · simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hK_cb h)]
    have hRHS_tend : Tendsto (fun k ↦ ∫ x in K', g_m (k + N) x * φ x) atTop
        (𝓝 (∫ x in K', g x * φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ M_φ * B x)
        (fun k ↦ ((hg_meas (k + N)).mono_measure (Measure.restrict_mono_set volume
          (closedBall_subset_ball (by linarith [(hN (k + N) (Nat.le_add_left N k)).1] :
            R < r_m (k + N))))).mul
          (φ.continuous.continuousOn.aestronglyMeasurable hK'.measurableSet))
        (hB_int.const_mul M_φ) (fun k ↦ ?_) ?_
      · filter_upwards [(hN (k + N) (Nat.le_add_left N k)).2.1,
            ae_restrict_mem hK'.measurableSet] with x hbx hx
        have hφx : |φ x| ≤ M_φ :=
          ((Real.norm_eq_abs (φ x)).symm.le.trans (hMφ0 x hx)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul, mul_comm M_φ]
        exact mul_le_mul hbx hφx (abs_nonneg _) ((abs_nonneg _).trans hbx)
      · filter_upwards [ae_restrict_of_ae hg_ae] with x hx
        exact (hx.comp (tendsto_add_atTop_nat N)).mul tendsto_const_nhds
    have hLHS_tend' : Tendsto (fun k ↦ ∫ x in K',
          ⟪pLaplaceVec p (∇ (u_m (k + N)) x), ∇ (φ : E → ℝ) x⟫_ℝ) atTop
        (𝓝 (∫ x in K', g x * φ x)) := hRHS_tend.congr fun k ↦ by
      have hsub_r : tsupport (φ : E → ℝ) ⊆ ball (0 : E) (r_m (k + N)) :=
        hK_ball.trans (ball_subset_ball (by linarith [(hN (k + N) (Nat.le_add_left N k)).1]))
      rw [setIntegral_inner_grad_eq_setIntegral hK_cb hsub_r,
        setIntegral_mul_eq_setIntegral hK_cb hsub_r]
      exact (hsol (k + N) ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub_r⟩).symm
    rw [← Measure.restrict_univ (μ := volume),
      setIntegral_inner_grad_eq_setIntegral (subset_univ _) hK_cb,
      setIntegral_mul_eq_setIntegral (subset_univ _) hK_cb]
    exact tendsto_nhds_unique hLHS_tend hLHS_tend'
  refine ⟨hv_c1, hg_loc, htest_top, fun ψ hψ_c1 hψ_supp ↦ ?_⟩
  simpa using (weakPLaplace_testFunction_iff_contDiff_one (Ω := (⊤ : Opens E)) hp
    hv_c1.contDiffOn (by simpa using hg_loc.locallyIntegrableOn univ)).mp
    (by simpa using htest_top) ψ hψ_c1 hψ_supp (subset_univ _)

/-- **Weak-limit stability under `C^1_{loc}(E)` convergence and locally bounded forcing**:
specialization of `weakPLaplace_limit_of_tendstoUniformlyOn_dominated` when `g_m` satisfies uniform
`L^∞` bounds on every compact ball `closedBall 0 R`. -/
theorem weakPLaplace_limit_of_tendstoUniformlyOn_bounded {p : ℝ} (hp : 1 < p)
    {r_m : ℕ → ℝ} (hr_lim : Tendsto r_m atTop atTop)
    {u_m : ℕ → E → ℝ} (hu_c1 : ∀ m, ContDiffOn ℝ 1 (u_m m) (ball 0 (r_m m)))
    {v : E → ℝ} (huv : ∀ R > 0, TendstoUniformlyOn u_m v atTop (closedBall (0 : E) R))
    (hug : ∀ R > 0, TendstoUniformlyOn (fun m ↦ ∇ (u_m m)) (∇ v) atTop (closedBall (0 : E) R))
    {g_m : ℕ → E → ℝ} {g : E → ℝ}
    (hg_meas : ∀ m, AEStronglyMeasurable (g_m m) (volume.restrict (ball 0 (r_m m))))
    (hg_ae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ g_m m x) atTop (𝓝 (g x)))
    (hg_bd : ∀ R > 0, ∃ M_g ≥ 0, ∀ᶠ m in atTop, ∀ x ∈ closedBall (0 : E) R, |g_m m x| ≤ M_g)
    (hsol : ∀ m, ∀ φ : 𝓓(⟨ball (0 : E) (r_m m), isOpen_ball⟩, ℝ),
      ∫ x in ball 0 (r_m m), ⟪pLaplaceVec p (∇ (u_m m) x), ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x in ball 0 (r_m m), g_m m x * φ x) :
    ContDiff ℝ 1 v ∧ LocallyIntegrable g volume ∧
    (∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, ⟪pLaplaceVec p (∇ v x), ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x, g x * φ x) ∧
    (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ⟪pLaplaceVec p (∇ v x), ∇ ψ x⟫_ℝ = ∫ x, g x * ψ x) :=
  weakPLaplace_limit_of_tendstoUniformlyOn_dominated hp hr_lim hu_c1 huv hug hg_meas hg_ae
    (fun R hR ↦ by
      obtain ⟨M_g, _, hM_g⟩ := hg_bd R hR
      refine ⟨fun _ ↦ M_g, integrableOn_const (isCompact_closedBall 0 R).measure_lt_top.ne, ?_⟩
      filter_upwards [hM_g] with m hm
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx using hm x hx) hsol

private lemma continuous_reaction_local_bound {F : E → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) {u_k : ℕ → E → ℝ}
    (hu_bd : ∀ R > 0, ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∀ᶠ k in atTop,
      ∀ x ∈ closedBall (0 : E) R, |u_k k x| ≤ M₀ ∧ ‖∇ (u_k k) x‖ ≤ M₁) :
    ∀ R > 0, ∃ M_f ≥ 0, ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) R, |F x (u_k k x)| ≤ M_f :=
  fun R hR ↦ by
  obtain ⟨M₀, _, _, _, hu_ev⟩ := hu_bd R hR
  obtain ⟨M_f0, hMf0⟩ :=
    ((isCompact_closedBall (0 : E) R).prod isCompact_Icc).exists_bound_of_continuousOn
      hF.continuousOn
  refine ⟨max M_f0 0, le_max_right _ _, hu_ev.mono fun k hk x hx ↦ ?_⟩
  exact ((Real.norm_eq_abs _).symm.le.trans (hMf0 (x, u_k k x)
    ⟨hx, abs_le.mp (hk x hx).1⟩)).trans (le_max_left _ _)

/-- **Combined `C^1_{loc}(E)` compactness and weak-limit stability for `-Δ_p u_k = F(x, u_k)`**:
given continuous reaction `F : E × ℝ → ℝ` and `C^1` weak solutions `u_k` on expanding balls
with uniform local `C^1` bounds on compact balls, extracts a subsequence converging in `C^1_{loc}`
to a global `C^1` weak solution `v` of `-Δ_p v = F(x, v)` on `E`. -/
theorem exists_subseq_global_weakPLaplace_of_continuous_reaction {p : ℝ} (hp : 1 < p)
    {r_k : ℕ → ℝ} (hr_lim : Tendsto r_k atTop atTop)
    {u_k : ℕ → E → ℝ} (hu_c1 : ∀ k, ContDiffOn ℝ 1 (u_k k) (ball 0 (r_k k)))
    (hu_bd : ∀ R > 0, ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∀ᶠ k in atTop,
      ∀ x ∈ closedBall (0 : E) R, |u_k k x| ≤ M₀ ∧ ‖∇ (u_k k) x‖ ≤ M₁)
    {F : E → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hsol : ∀ k, ∀ φ : 𝓓(⟨ball (0 : E) (r_k k), isOpen_ball⟩, ℝ),
      ∫ x in ball 0 (r_k k), ⟪pLaplaceVec p (∇ (u_k k) x), ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x in ball 0 (r_k k), F x (u_k k x) * φ x) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ ContDiff ℝ 1 v ∧
      (∀ R > 0,
        TendstoUniformlyOn (fun m ↦ u_k (φ m)) v atTop (closedBall (0 : E) R) ∧
        TendstoUniformlyOn (fun m ↦ ∇ (u_k (φ m))) (∇ v) atTop (closedBall (0 : E) R)) ∧
      (∀ ψ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, ⟪pLaplaceVec p (∇ v x), ∇ (ψ : E → ℝ) x⟫_ℝ = ∫ x, F x (v x) * ψ x) := by
  have hf_meas : ∀ k, AEStronglyMeasurable (fun x ↦ F x (u_k k x))
      (volume.restrict (ball 0 (r_k k))) := fun k ↦
    (hF.comp_continuousOn (continuousOn_id.prodMk (hu_c1 k).continuousOn)).aestronglyMeasurable
      measurableSet_ball
  have hf_bd := continuous_reaction_local_bound hF hu_bd
  obtain ⟨φ, v, hφ, hv_c1, hunif⟩ := exists_subseq_tendstoUniformlyOn_c1_of_weakPLaplace
    hp hr_lim hu_c1 hu_bd hf_meas hf_bd hsol
  have hg_ae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ F x (u_k (φ m) x)) atTop (𝓝 (F x (v x))) :=
    Eventually.of_forall fun x ↦ (hF.tendsto (x, v x)).comp (tendsto_const_nhds.prodMk_nhds
      ((hunif (‖x‖ + 1) (by positivity)).1.tendsto_at (by simp [mem_closedBall, dist_zero_right])))
  obtain ⟨_, _, hweak, _⟩ := weakPLaplace_limit_of_tendstoUniformlyOn_bounded hp
    (hr_lim.comp hφ.tendsto_atTop) (fun m ↦ hu_c1 (φ m)) (fun R hR ↦ (hunif R hR).1)
    (fun R hR ↦ (hunif R hR).2) (fun m ↦ hf_meas (φ m)) hg_ae (fun R hR ↦ by
      obtain ⟨M_f, hMf, hfev⟩ := hf_bd R hR
      exact ⟨M_f, hMf, hφ.tendsto_atTop.eventually hfev⟩) (fun m ↦ hsol (φ m))
  exact ⟨φ, v, hφ, hv_c1, hunif, hweak⟩

end WeakLimitStability

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev e₀FinOne : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private def finOneCoord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀FinOne

private lemma finOneCoord_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneCoord x = x 0 := by
  simp [finOneCoord, e₀FinOne, EuclideanSpace.inner_single_left]

private lemma norm_e₀FinOne : ‖e₀FinOne‖ = 1 := by simp [e₀FinOne]

private lemma gradient_finOne_affine (c b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * y 0 + b) x = c • e₀FinOne := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * y 0 + b) = fun y ↦ ⟪c • e₀FinOne, y⟫_ℝ + b :=
    funext fun y ↦ by
      rw [real_inner_smul_left]; exact congrArg (· + b) (by rw [← finOneCoord_apply]; rfl)
  rw [hfun]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (((innerSL ℝ (c • e₀FinOne)).hasFDerivAt.add_const
    b).congr_fderiv (by ext z; simp [e₀FinOne, EuclideanSpace.inner_single_left]))).gradient

private lemma gradient_finOne_sin_div (c : ℝ) (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / c) * Real.sin (c * y 0)) x =
      Real.cos (c * x 0) • e₀FinOne := by
  have hsin := ((Real.hasDerivAt_sin (c * finOneCoord x)).comp_hasFDerivAt x
    (finOneCoord.hasFDerivAt.const_mul c)).const_mul (1 / c)
  have hfun : (fun y ↦ (1 / c) * (Real.sin ∘ fun y ↦ c * finOneCoord y) y) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / c) * Real.sin (c * y 0) :=
    funext fun y ↦ by simp only [Function.comp_apply, finOneCoord_apply]
  rw [hfun] at hsin
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hsin.congr_fderiv ?_)).gradient
  ext z; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left]
  rw [show ⟪e₀FinOne, z⟫_ℝ = finOneCoord z from rfl, finOneCoord_apply]; field_simp [hc]

private lemma abs_coord_le_norm_finOne (x : EuclideanSpace ℝ (Fin 1)) {R : ℝ}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) : |x 0| ≤ R :=
  (show |x 0| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0).trans
    (by simpa [mem_closedBall, dist_zero_right] using hx)

/-- Every affine function `x ↦ ⟪a, x⟫ + b` on a finite-dimensional real inner product space `E` is
a smooth weak solution of `-Δ_p u = 0` on every open set `Ω : Opens E`. -/
theorem isWeakPHarmonic_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (p : ℝ) (a : E) (b : ℝ) :
    ContDiff ℝ 1 (fun x : E ↦ ⟪a, x⟫_ℝ + b) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set E), ⟪pLaplaceVec p (∇ (fun y : E ↦ ⟪a, y⟫_ℝ + b) x),
        ∇ (φ : E → ℝ) x⟫_ℝ = 0 := by
  have hgrad : ∀ x : E, ∇ (fun y : E ↦ ⟪a, y⟫_ℝ + b) x = a := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      (((innerSL ℝ a).hasFDerivAt.add_const b).congr_fderiv (by ext v; simp))).gradient
  refine ⟨((innerSL ℝ a).contDiff.add contDiff_const).of_le le_top, fun φ ↦ ?_⟩
  simp_rw [hgrad]
  set ξ : E := pLaplaceVec p a
  have h1 : ∀ x : E, ⟪ξ, ∇ (φ : E → ℝ) x⟫_ℝ = lineDeriv ℝ (φ : E → ℝ) x ξ := fun x ↦ by
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
  simp_rw [h1]; exact TestFunction.integral_lineDeriv_eq_zero φ ξ

private lemma finOne_affine_isWeakPHarmonic (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (p c b : ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0 + b) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪pLaplaceVec p (∇ (fun y ↦ c * y 0 + b) x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0 + b) =
      fun x ↦ ⟪c • e₀FinOne, x⟫_ℝ + b := funext fun x ↦ by
    rw [real_inner_smul_left]; exact congrArg (· + b) (by rw [← finOneCoord_apply]; rfl)
  rw [heq]; exact isWeakPHarmonic_affine Ω p (c • e₀FinOne) b

/-- **Non-vacuity witness**: on `EuclideanSpace ℝ (Fin 1)`, the non-constant affine `p`-harmonic
sequence `u_k(x) = (1 + 1/(k + 1)) x₀ + 1/(k + 1)` on `ball 0 (k + 1)` satisfies every hypothesis
of `exists_subseq_tendstoUniformlyOn_c1_of_weakPLaplace` and converges in `C^1_{loc}` to the
nontrivial global `p`-harmonic affine function `v(x) = x₀`. -/
theorem exists_affine_pHarmonic_compactness_witness (p : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop ∧
    (∀ k : ℕ, ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 + 1 / ((k : ℝ) + 1)) * x 0 + 1 / ((k : ℝ) + 1))
      (ball 0 ((k : ℝ) + 1))) ∧
    (∀ R > 0, ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∀ᶠ (k : ℕ) in atTop,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        |(1 + 1 / ((k : ℝ) + 1)) * x 0 + 1 / ((k : ℝ) + 1)| ≤ M₀ ∧
        ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (1 + 1 / ((k : ℝ) + 1)) * y 0 + 1 / ((k : ℝ) + 1)) x‖ ≤ M₁) ∧
    (∀ k : ℕ, ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) ((k : ℝ) + 1), isOpen_ball⟩, ℝ),
      ∫ x in ball 0 ((k : ℝ) + 1), ⟪pLaplaceVec p (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 + 1 / ((k : ℝ) + 1)) * y 0 + 1 / ((k : ℝ) + 1)) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = 0) ∧
    (∀ R > 0, TendstoUniformlyOn (fun (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) ↦
        (1 + 1 / ((k : ℝ) + 1)) * x 0 + 1 / ((k : ℝ) + 1))
      (fun x ↦ x 0) atTop (closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) ∧
      TendstoUniformlyOn (fun (k : ℕ) ↦ ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 + 1 / ((k : ℝ) + 1)) * y 0 + 1 / ((k : ℝ) + 1)))
        (∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)) ∧
    ((EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 : ℝ) ≠
      (0 : EuclideanSpace ℝ (Fin 1)) 0 ∧
    (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ),
      ∫ x, ⟪pLaplaceVec p (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = 0) := by
  have hv_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = fun x ↦ 1 * x 0 + 0 := by ext; ring
  have hv_harm := finOne_affine_isWeakPHarmonic (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) p 1 0
  rw [← hv_eq, Opens.coe_top, Measure.restrict_univ] at hv_harm
  have hgrad_v : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x =
      e₀FinOne := fun x ↦ by rw [hv_eq, gradient_finOne_affine, one_smul]
  refine ⟨tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, fun k ↦
    (finOne_affine_isWeakPHarmonic ⟨ball 0 ((k : ℝ) + 1), isOpen_ball⟩ p _ _).1.contDiffOn,
    ?_, fun k ↦ (finOne_affine_isWeakPHarmonic ⟨ball 0 ((k : ℝ) + 1), isOpen_ball⟩ p _ _).2,
    ?_, by simp, hv_harm.2⟩
  · intro R _
    refine ⟨2 * R + 1, by positivity, 2, by positivity, Eventually.of_forall fun k x hx ↦ ?_⟩
    have hx_le := abs_coord_le_norm_finOne x hx
    have hinv_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    refine ⟨(abs_add_le _ _).trans ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + 1 / ((k : ℝ) + 1)),
        abs_of_nonneg (by positivity : 0 ≤ 1 / ((k : ℝ) + 1))]
      calc (1 + 1 / ((k : ℝ) + 1)) * |x 0| + 1 / ((k : ℝ) + 1)
          ≤ (1 + 1) * R + 1 := add_le_add
            (mul_le_mul (add_le_add le_rfl hinv_le) hx_le (abs_nonneg _) (by positivity)) hinv_le
        _ = 2 * R + 1 := by ring
    · rw [gradient_finOne_affine, norm_smul, norm_e₀FinOne, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]; linarith
  · intro R _; refine ⟨?_, ?_⟩ <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro ε hε
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / (R + 1) by positivity)
      refine eventually_atTop.mpr ⟨N, fun k hk x hx ↦ ?_⟩
      have hx_le := abs_coord_le_norm_finOne x hx
      have hkn : (1 : ℝ) / ((k : ℝ) + 1) < ε / (R + 1) := lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)) hN
      rw [dist_comm, Real.dist_eq, show (1 + 1 / ((k : ℝ) + 1)) * x 0 + 1 / ((k : ℝ) + 1) - x 0 =
        (1 / ((k : ℝ) + 1)) * (x 0 + 1) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / ((k : ℝ) + 1))]
      calc (1 / ((k : ℝ) + 1)) * |x 0 + 1|
          ≤ (1 / ((k : ℝ) + 1)) * (R + 1) := mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) (by positivity)
        _ < (ε / (R + 1)) * (R + 1) := mul_lt_mul_of_pos_right hkn (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine eventually_atTop.mpr ⟨N, fun k hk x _ ↦ ?_⟩
      rw [dist_comm, dist_eq_norm, gradient_finOne_affine, hgrad_v, add_smul, one_smul,
        add_sub_cancel_left, norm_smul, norm_e₀FinOne, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hk)) hN

private lemma sin_osc_weak2Laplace (k : ℕ) (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
    isOpen_ball⟩, ℝ)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ⟪pLaplaceVec 2 (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 / ((k : ℝ) + 2)) * Real.sin (((k : ℝ) + 2) * y 0)) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (((k : ℝ) + 2) * Real.sin (((k : ℝ) + 2) * x 0)) * φ x := by
  let c : ℝ := (k : ℝ) + 2
  let cosF : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (c * finOneCoord x)
  let cosF' : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -c * Real.sin (c * finOneCoord x)
  have hcos_c : Continuous cosF :=
    Real.continuous_cos.comp (continuous_const.mul finOneCoord.continuous)
  have hcos'_c : Continuous cosF' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul finOneCoord.continuous))
  have hgf_supp : HasCompactSupport (fun x ↦ fderiv ℝ (φ : _ → ℝ) x e₀FinOne) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L e₀FinOne) (zero_apply e₀FinOne)
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := cosF) (f' := cosF') (g := (φ : _ → ℝ))
    (g' := fun x ↦ fderiv ℝ (φ : _ → ℝ) x e₀FinOne) (v := e₀FinOne)
    (B := ContinuousLinearMap.mul ℝ ℝ)
    ((hcos'_c.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    ((hcos_c.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgf_supp.mul_left)
    ((hcos_c.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    (fun x _ ↦ by
      have hd := ((Real.hasDerivAt_cos (c * finOneCoord x)).comp_hasFDerivAt x
        (finOneCoord.hasFDerivAt.const_mul c)).hasLineDerivAt e₀FinOne
      dsimp only [Function.comp_def] at hd
      simpa [cosF, cosF', finOneCoord_apply, e₀FinOne, mul_comm] using hd)
    (fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e₀FinOne)
  have hL : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ⟪pLaplaceVec 2 (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (1 / ((k : ℝ) + 2)) * Real.sin (((k : ℝ) + 2) * y 0)) x),
          ∇ (φ : _ → ℝ) x⟫_ℝ = ∫ x, cosF x * fderiv ℝ (φ : _ → ℝ) x e₀FinOne := by
    change ∫ x in ((⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 1))) :
      Set (EuclideanSpace ℝ (Fin 1))), _ = _
    rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [pLaplaceVec_two, show ((k : ℝ) + 2) = c from rfl, gradient_finOne_sin_div c (by positivity),
      real_inner_smul_left, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      real_inner_comm e₀FinOne (∇ (φ : _ → ℝ) x)]
    simp only [cosF, finOneCoord_apply]
  have hR : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (((k : ℝ) + 2) * Real.sin (((k : ℝ) + 2) * x 0)) * φ x = -∫ x, cosF' x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero],
      ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [cosF', finOneCoord_apply, c]; ring)
  rw [hL, hR]; simpa only [ContinuousLinearMap.mul_apply'] using hibp

/-- **Sharpness counterexample (unbounded `f_k` breaks gradient equicontinuity)**: on
`EuclideanSpace ℝ (Fin 1)`, `v_k(x) = sin((k + 2) x₀) / (k + 2)` satisfies `|v_k| ≤ 1`,
`‖∇v_k‖ ≤ 1`, and `-Δ_2 v_k = (k + 2) sin((k + 2) x₀)` weakly on `ball 0 1`, yet `∇v_k` fails
equicontinuity on `ball 0 (1 / 2)`, admits no uniform `C^{1,α}` bound, and has no uniformly
convergent subsequence on `closedBall 0 (1 / 2)`. -/
theorem exists_unbounded_forcing_not_equicontinuous_grad :
    let v_k : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k x ↦ (1 / ((k : ℝ) + 2)) * Real.sin (((k : ℝ) + 2) * x 0)
    let f_k : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k x ↦ ((k : ℝ) + 2) * Real.sin (((k : ℝ) + 2) * x 0)
    (∀ k, ContDiff ℝ 1 (v_k k)) ∧ (∀ k x, |v_k k x| ≤ 1 ∧ ‖∇ (v_k k) x‖ ≤ 1) ∧
    (∀ k, ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩, ℝ),
      ∫ x in ball 0 1, ⟪pLaplaceVec 2 (∇ (v_k k) x), ∇ (φ : _ → ℝ) x⟫_ℝ =
        ∫ x in ball 0 1, f_k k x * φ x) ∧
    (¬ EquicontinuousOn (fun k ↦ ∇ (v_k k)) (ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) ∧
    (¬ ∃ (K : ℝ≥0) (α : ℝ≥0), 0 < α ∧
      ∀ k, HolderOnWith K α (∇ (v_k k)) (ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) ∧
    (¬ ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)), StrictMono φ ∧
      TendstoUniformlyOn (fun m ↦ ∇ (v_k (φ m))) g atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) := by
  let v_k : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun k x ↦ (1 / ((k : ℝ) + 2)) * Real.sin (((k : ℝ) + 2) * x 0)
  have hvk_cd : ∀ k, ContDiff ℝ 1 (v_k k) := fun k ↦ by
    rw [show v_k k = fun x ↦ (1 / ((k : ℝ) + 2)) * Real.sin (((k : ℝ) + 2) * finOneCoord x) from
      funext fun x ↦ by simp only [v_k, finOneCoord_apply]]
    exact contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (finOneCoord.contDiff.of_le le_top)))
  have hgrad_vk : ∀ k x, ∇ (v_k k) x = Real.cos (((k : ℝ) + 2) * x 0) • e₀FinOne := fun k x ↦
    gradient_finOne_sin_div ((k : ℝ) + 2) (by positivity) x
  have hbd : ∀ k x, |v_k k x| ≤ 1 ∧ ‖∇ (v_k k) x‖ ≤ 1 := fun k x ↦ by
    refine ⟨?_, by rw [hgrad_vk, norm_smul, norm_e₀FinOne, mul_one, Real.norm_eq_abs]
                   exact Real.abs_cos_le_one _⟩
    dsimp only [v_k]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * Real.pi)
  have hjump : ∀ k : ℕ, K₀ ≤ k → let y := (Real.pi / ((k : ℝ) + 2)) • e₀FinOne
      y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ∧ dist y 0 = Real.pi / ((k : ℝ) + 2) ∧
      dist (∇ (v_k k) y) (∇ (v_k k) 0) = 2 := fun k hk ↦ by
    let y := (Real.pi / ((k : ℝ) + 2)) • e₀FinOne; have hk_pos : 0 < (k : ℝ) + 2 := by positivity
    have hy_norm : ‖y‖ = Real.pi / ((k : ℝ) + 2) := by
      dsimp only [y]; rw [norm_smul, norm_e₀FinOne, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg Real.pi_pos.le hk_pos.le)]
    refine ⟨?_, by simpa only [dist_zero_right] using hy_norm, ?_⟩
    · rw [mem_ball, dist_zero_right, hy_norm, div_lt_iff₀ hk_pos]
      linarith [show (K₀ : ℝ) ≤ k by exact_mod_cast hk]
    · rw [dist_eq_norm, hgrad_vk, hgrad_vk,
        show y 0 = Real.pi / ((k : ℝ) + 2) by simp [y, e₀FinOne],
        PiLp.zero_apply, mul_zero, Real.cos_zero, mul_div_cancel₀ _ hk_pos.ne', Real.cos_pi,
        one_smul, neg_one_smul, ← neg_add', norm_neg, ← two_smul ℝ e₀FinOne, norm_smul,
        norm_e₀FinOne, mul_one, Real.norm_eq_abs]; norm_num
  have hnot_eq : ¬ EquicontinuousOn (fun k ↦ ∇ (v_k k))
      (ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) := by
    intro heq
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp (heq 0 (mem_ball_self (by norm_num))
      {p | dist p.1 p.2 < 1} (Metric.dist_mem_uniformity one_pos))
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / δ); let m : ℕ := max k K₀
    have hm_ge : (k : ℝ) ≤ m := by exact_mod_cast le_max_left k K₀
    have hpi_lt : Real.pi / ((m : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hδ).mp hk]
    obtain ⟨hy_mem, hy_dist, hdist_g⟩ := hjump m (le_max_right k K₀)
    have hlt := hδ_spec ⟨show (Real.pi / ((m : ℝ) + 2)) • e₀FinOne ∈ ball 0 δ by
      rw [mem_ball, hy_dist]; exact hpi_lt, hy_mem⟩ m
    change dist (∇ (v_k m) 0) (∇ (v_k m) ((Real.pi / ((m : ℝ) + 2)) • e₀FinOne)) < 1 at hlt
    rw [dist_comm, hdist_g] at hlt; linarith
  have hnot_hold : ¬ ∃ (K : ℝ≥0) (α : ℝ≥0), 0 < α ∧
      ∀ k, HolderOnWith K α (∇ (v_k k)) (ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) := by
    rintro ⟨K, α, hα, hhold⟩; exact hnot_eq (equicontinuousOn_of_holderOnWith hα hhold)
  have hnot_subseq : ¬ ∃ (φ : ℕ → ℕ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)), StrictMono φ ∧
      TendstoUniformlyOn (fun m ↦ ∇ (v_k (φ m))) g atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) := by
    rintro ⟨φ, g, hφ, hunif⟩
    have hg_cont : ContinuousOn g (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) :=
      hunif.continuousOn (Eventually.of_forall fun m ↦
        ((hvk_cd (φ m)).continuous_gradient one_ne_zero).continuousOn).frequently
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.mp
      (hg_cont 0 (mem_closedBall_self (by norm_num))) (1 / 2) (by norm_num)
    obtain ⟨M₁, hM₁⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2)
      (by norm_num)).exists_forall_of_atTop
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.pi / δ)
    let m : ℕ := max (max M₁ k₀) K₀; have hφm_ge : m ≤ φ m := hφ.id_le m
    have hm_ge_k₀ : (k₀ : ℝ) ≤ φ m := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hφm_ge
    have hpi_lt : Real.pi / ((φ m : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hδ).mp hk₀]
    obtain ⟨hy_mem, hy_dist, hdist_g⟩ := hjump (φ m) (le_trans (le_max_right _ _) hφm_ge)
    let y := (Real.pi / ((φ m : ℝ) + 2)) • e₀FinOne
    have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
      ball_subset_closedBall hy_mem
    have h1 := hM₁ m (le_trans (le_max_left _ _) (le_max_left _ _)) y hy_cb
    have h2 := hM₁ m (le_trans (le_max_left _ _) (le_max_left _ _)) 0
      (mem_closedBall_self (by norm_num))
    have h3 := hδ_sub hy_cb (by simpa only [y, hy_dist] using hpi_lt)
    rw [dist_comm] at h1
    linarith [dist_triangle4 (∇ (v_k (φ m)) y) (g y) (g 0) (∇ (v_k (φ m)) 0), hdist_g]
  exact ⟨hvk_cd, hbd, sin_osc_weak2Laplace, hnot_eq, hnot_hold, hnot_subseq⟩

/-- **Sharpness counterexample (unbounded `‖∇w_k‖` breaks `C^1_{loc}` compactness)**: on
`EuclideanSpace ℝ (Fin 1)`, `w_k(x) = k * x₀` satisfies `w_k(0) = 0` and `-Δ_p w_k = 0`
globally on `E₁` for every `p : ℝ`, yet neither `w_k` nor `∇w_k` admits a subsequence converging
uniformly on `closedBall 0 1`. -/
theorem exists_unbounded_grad_pHarmonic_not_tendsto_c1 (p : ℝ) :
    (∀ k : ℕ, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (k : ℝ) * x 0)) ∧
    (∀ k : ℕ, (k : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0) ∧
    (∀ k : ℕ, ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ),
      ∫ x, ⟪pLaplaceVec p (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (k : ℝ) * y 0) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = 0) ∧
    (¬ ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 1) → ℝ), StrictMono φ ∧
      TendstoUniformlyOn (fun m (x : EuclideanSpace ℝ (Fin 1)) ↦ ((φ m : ℝ) * x 0)) v atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
    (¬ ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)), StrictMono φ ∧
      TendstoUniformlyOn (fun m ↦ ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (φ m : ℝ) * y 0)) g atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  have hw_harm : ∀ k : ℕ, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (k : ℝ) * x 0) ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ),
        ∫ x, ⟪pLaplaceVec p (∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (k : ℝ) * y 0) x),
          ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = 0 := fun k ↦ by
    simpa only [add_zero, Opens.coe_top, Measure.restrict_univ] using
      finOne_affine_isWeakPHarmonic (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) p (k : ℝ) 0
  have hnot_u : ¬ ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 1) → ℝ), StrictMono φ ∧
      TendstoUniformlyOn (fun m (x : EuclideanSpace ℝ (Fin 1)) ↦ ((φ m : ℝ) * x 0)) v atTop
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rintro ⟨φ, v, hφ, hunif⟩
    have ht := hunif.tendsto_at (show e₀FinOne ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 by
      simp [mem_closedBall, dist_zero_right])
    simp_rw [show ∀ m, (φ m : ℝ) * e₀FinOne 0 = (φ m : ℝ) from fun m ↦ by simp [e₀FinOne]] at ht
    obtain ⟨m, _⟩ := exists_nat_gt (v e₀FinOne + 1)
    obtain ⟨j, hj⟩ := (((Metric.tendsto_nhds.mp ht) 1 one_pos).and (eventually_ge_atTop m)).exists
    have hphi_ge : (m : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast le_trans hj.2 (hφ.id_le j)
    linarith [(abs_lt.mp hj.1).2]
  have hnot_g : ¬ ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      StrictMono φ ∧ TendstoUniformlyOn (fun m ↦ ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (φ m : ℝ) * y 0)) g atTop (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rintro ⟨φ, g, hφ, hunif⟩
    have ht := (hunif.tendsto_at (mem_closedBall_self zero_le_one)).norm
    have hnorm_w : ∀ m, ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (φ m : ℝ) * y 0) 0‖ =
        (φ m : ℝ) := fun m ↦ by
      have hg := gradient_finOne_affine (φ m : ℝ) 0 0; simp only [add_zero] at hg
      rw [hg, norm_smul, norm_e₀FinOne, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg _)]
    simp_rw [hnorm_w] at ht
    obtain ⟨m, _⟩ := exists_nat_gt (‖g 0‖ + 1)
    obtain ⟨j, hj⟩ := (((Metric.tendsto_nhds.mp ht) 1 one_pos).and (eventually_ge_atTop m)).exists
    have hphi_ge : (m : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast le_trans hj.2 (hφ.id_le j)
    linarith [(abs_lt.mp hj.1).2]
  exact ⟨fun k ↦ (hw_harm k).1, fun k ↦ by simp, fun k ↦ (hw_harm k).2, hnot_u, hnot_g⟩

end Witnesses

end TauCeti.PDE
end
