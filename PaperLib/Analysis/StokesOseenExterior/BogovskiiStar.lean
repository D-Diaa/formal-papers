/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.StokesOseenExterior.HeywoodBogovskiiKernel

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Star-Shaped Bogovskii Right Inverse in $H^1_0(U; \mathbb{R}^3)$

This module proves the boundedness of the Archimedes hat-box Bogovskii operator in $H^1_0$ and
extends it to a bounded linear right inverse of the weak divergence on every star-shaped domain:

1. **Zero-mean divergence operator**: `sobolevDivH10ZeroMeanL` maps `SobolevH10Vec Ω` into
   `l2ZeroMeanSubmodule Ω` on any bounded open set `Ω ⊆ ℝ³`.
2. **Fourier–Plancherel $L^2$ and $H^1$ estimates**: `eLpNorm_bogovskiiOp_two_le` and
   `eLpNorm_bogovskiiOp_fderiv_two_le`, proved by Fourier inversion on the weight,
   `Real.fourier_mul_convolution_eq`, `TauCeti.fourier_fderiv_apply`, Plancherel
   (`Integrable.eLpNorm_fourier_two_eq`), `norm_fourier_bogovskiiKernel_le`,
   `mul_norm_fourier_bogovskiiKernel_le`, and `eLpNorm_integral_two_le`.
3. **Star-shaped Bogovskii right inverse**: density of zero-mean test functions in `L²₀(U)` and
   Cauchy-sequence extension yield `exists_bogovskii_starShaped`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace FourierTransform Topology
open scoped Convolution

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace


/-! ### Part 1: Zero-Mean Divergence Operator on Bounded Domains -/

section ZeroMeanDiv

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι) {μ : Measure Euclid3}
    (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : Euclid3 → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : Euclid3 → ℝ) x := by
  classical
  induction s using Finset.induction with
  | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma sobolevDivH10L_coeFn_ae {Ω : Opens Euclid3} (u : SobolevH10Vec Ω) :
    (sobolevDivH10L u : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω : Set Euclid3)]
      fun x ↦ ∑ i : Fin 3, (w1pPartialDerivL i (u i : W1p volume Ω 2) : Euclid3 → ℝ) x := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  filter_upwards [lp_coeFn_finset_sum Finset.univ
      (fun i : Fin 3 ↦ w1pPartialDerivL i (sobolevH10VecInclL u i))] with x hx
  rw [hx]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sobolevH10VecInclL_apply]

/-- The weak divergence of every `u ∈ H¹₀(Ω; ℝ³)` on a bounded open set `Ω ⊆ ℝ³` has integral
zero over `Ω`. -/
theorem integral_sobolevDivH10L_eq_zero {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set Euclid3), (sobolevDivH10L u : Euclid3 → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Euclid3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hint : ∀ i : Fin 3,
      Integrable (w1pPartialDerivL i (u i : W1p volume Ω 2) : Euclid3 → ℝ)
        (volume.restrict (Ω : Set Euclid3)) := fun i ↦ (Lp.memLp _).integrable one_le_two
  rw [integral_congr_ae (sobolevDivH10L_coeFn_ae u),
    integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_congr_ae (w1pPartialDerivL_apply_ae i (u i : W1p volume Ω 2))]
  exact W1p0.setIntegral_inner_gradient_eq_zero hΩ (u i) (EuclideanSpace.single i (1 : ℝ))

/-- On a bounded open set `Ω ⊆ ℝ³`, `sobolevDivH10L u` belongs to `l2ZeroMeanSubmodule Ω`. -/
theorem sobolevDivH10L_mem_l2ZeroMeanSubmodule {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (u : SobolevH10Vec Ω) :
    sobolevDivH10L u ∈ l2ZeroMeanSubmodule Ω := by
  rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hΩ.measure_lt_top]
  exact integral_sobolevDivH10L_eq_zero hΩ u

/-- The weak divergence operator on a bounded open set `Ω ⊆ ℝ³` valued in the zero-mean
Hilbert subspace `L²₀(Ω)`. -/
def sobolevDivH10ZeroMeanL {Ω : Opens Euclid3} (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    SobolevH10Vec Ω →L[ℝ] l2ZeroMeanSubmodule Ω :=
  sobolevDivH10L.codRestrict (l2ZeroMeanSubmodule Ω) (sobolevDivH10L_mem_l2ZeroMeanSubmodule hΩ)

@[simp]
theorem coe_sobolevDivH10ZeroMeanL_apply {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (u : SobolevH10Vec Ω) :
    (sobolevDivH10ZeroMeanL hΩ u : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3))) =
      sobolevDivH10L u := by
  rfl

end ZeroMeanDiv

/-! ### Part 2: Fourier–Plancherel $L^2$ and Gradient Estimates -/

section FourierBounds

private lemma hasCompactSupport_fderiv_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euclid3 → F} (hf : HasCompactSupport f) (v : Euclid3) :
    HasCompactSupport (fun y ↦ fderiv ℝ f y v) := by
  refine HasCompactSupport.of_support_subset_isCompact hf fun y hy ↦ ?_
  by_contra hnot; apply hy
  have h0 : f =ᶠ[nhds y] fun _ ↦ (0 : F) :=
    Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  simp [h0.fderiv_eq]

private lemma integrable_fourier_smooth_compact {ψ : Euclid3 → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ) (D : ℝ) :
    Integrable (fun ξ : Euclid3 ↦ ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖) volume ∧
    Integrable (fun ξ : Euclid3 ↦ ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖ * (1 + 2 * π * D * ‖ξ‖)) volume := by
  let ψC : Euclid3 → ℂ := fun y ↦ (ψ y : ℂ)
  have hψC_smooth : ContDiff ℝ (⊤ : ℕ∞) ψC := Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
  let Sψ : SchwartzMap Euclid3 ℂ := hψC_supp.toSchwartzMap hψC_smooth
  let Fψ : SchwartzMap Euclid3 ℂ := 𝓕 Sψ
  have hFψ_coe : ∀ ξ : Euclid3, Fψ ξ = 𝓕 ψC ξ := fun ξ ↦ by
    have hcoe : (Sψ : Euclid3 → ℂ) = ψC := funext (hψC_supp.toSchwartzMap_toFun hψC_smooth)
    have hfc : (Fψ : Euclid3 → ℂ) = 𝓕 (Sψ : Euclid3 → ℂ) := SchwartzMap.fourier_coe Sψ
    simpa [hcoe] using congrFun hfc ξ
  have h0 : Integrable (fun ξ : Euclid3 ↦ ‖𝓕 ψC ξ‖) volume := by
    have h := Fψ.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 0 0
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    simp [norm_iteratedFDeriv_zero, hFψ_coe ξ]
  have h1 : Integrable (fun ξ : Euclid3 ↦ ‖ξ‖ * ‖𝓕 ψC ξ‖) volume := by
    have h := Fψ.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 1 0
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    simp [norm_iteratedFDeriv_zero, hFψ_coe ξ]
  refine ⟨h0, ?_⟩
  have hcomb : (fun ξ : Euclid3 ↦ ‖𝓕 ψC ξ‖ * (1 + 2 * π * D * ‖ξ‖)) =
      fun ξ ↦ ‖𝓕 ψC ξ‖ + (2 * π * D) * (‖ξ‖ * ‖𝓕 ψC ξ‖) := funext fun ξ ↦ by ring
  rw [hcomb]
  exact h0.add (h1.const_mul (2 * π * D))

private lemma convolution_bogovskiiKernel_eq_hatBox {D : ℝ} (hD : 0 < D) (ξ : Euclid3) (j : Fin 3)
    {g : Euclid3 → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (x : Euclid3) :
    (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (g y : ℂ))) x =
      ∫ p in hatBoxDomain D, ∫ r in Ioo (0 : ℝ) D,
        ((g (x - hatBoxMap p) : ℂ) * ((hatBoxUnit (p 1) (p 2) j : ℝ) : ℂ) *
          Complex.exp ((2 * π * r * ⟪hatBoxUnit (p 1) (p 2), ξ⟫ : ℝ) * Complex.I) *
          (((r + p 0) ^ 2 : ℝ) : ℂ)) := by
  have hball : (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (g y : ℂ))) x =
      ∫ h in ball (0 : Euclid3) D, bogovskiiKernel D ξ j h * (g (x - h) : ℂ) := by
    rw [convolution_def, ← integral_indicator measurableSet_ball]
    congr 1; ext h
    simp only [ContinuousLinearMap.mul_apply']
    by_cases hh : h ∈ ball (0 : Euclid3) D
    · rw [Set.indicator_of_mem hh]
    · rw [Set.indicator_of_notMem hh, bogovskiiKernel_of_notMem_ball hh, zero_mul]
  rw [hball]
  have hint_prod : IntegrableOn (fun h : Euclid3 ↦ bogovskiiKernel D ξ j h * (g (x - h) : ℂ))
      (ball (0 : Euclid3) D) volume := by
    obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn
    have hg_bd : ∀ y : Euclid3, ‖(g y : ℂ)‖ ≤ max M 0 := fun y ↦ by
      rw [Complex.norm_real]
      by_cases hy : y ∈ tsupport g
      · exact (hM y hy).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
    refine ((integrable_bogovskiiKernel hD ξ j).norm.mul_const (max M 0)).integrableOn.mono'
      ((integrable_bogovskiiKernel hD ξ j).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).restrict
      (Eventually.of_forall fun h ↦ by
        rw [Complex.norm_mul]
        exact mul_le_mul_of_nonneg_left (hg_bd (x - h)) (norm_nonneg _))
  rw [integral_ball_eq_hatBox hint_prod]
  refine setIntegral_congr_fun (isOpen_hatBoxDomain D).measurableSet fun p hp ↦ ?_
  have hker := bogovskiiKernel_on_hatBox hD ξ j (LinearIsometryEquiv.refl ℝ Euclid3) hp
  change (p 0 ^ 2 : ℝ) • bogovskiiKernel D ξ j (hatBoxMap p) = _ at hker
  rw [intervalIntegral.integral_of_le hD.le, integral_Ioc_eq_integral_Ioo] at hker
  have h1 : (p 0 ^ 2 : ℝ) • (bogovskiiKernel D ξ j (hatBoxMap p) * (g (x - hatBoxMap p) : ℂ)) =
      ((p 0 ^ 2 : ℝ) • bogovskiiKernel D ξ j (hatBoxMap p)) * (g (x - hatBoxMap p) : ℂ) :=
    (smul_mul_assoc _ _ _).symm
  rw [h1, hker, ← integral_const_mul, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
    have hrefl : ∀ v : Euclid3, (LinearIsometryEquiv.refl ℝ Euclid3) v = v := fun _ ↦ rfl
    simp only [hrefl]
    rw [mul_comm _ Complex.I]
    ring

private lemma integrable_hatBox_conv_integrand {D : ℝ} (hD : 0 < D) (ξ x : Euclid3) (j : Fin 3)
    {g : Euclid3 → ℝ} (hg_cont : Continuous g) :
    IntegrableOn (fun q : Euclid3 × ℝ ↦
      (g (x - hatBoxMap q.1) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ) *
        Complex.exp ((2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), ξ⟫ : ℝ) * Complex.I) *
        (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ))
      (hatBoxDomain D ×ˢ Ioo (0 : ℝ) D) volume := by
  have hθ : Continuous (fun q : Euclid3 × ℝ ↦ hatBoxUnit (q.1 1) (q.1 2)) :=
    continuous_hatBoxUnit.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_fst))
  have hc : Continuous (fun q : Euclid3 × ℝ ↦
      (g (x - hatBoxMap q.1) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ) *
        Complex.exp ((2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), ξ⟫ : ℝ) * Complex.I) *
        (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ)) :=
    (((Complex.continuous_ofReal.comp
        (hg_cont.comp (continuous_const.sub (continuous_hatBoxMap.comp continuous_fst)))).mul
      (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp hθ))).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_snd).mul (hθ.inner continuous_const))).mul
            continuous_const))).mul
      (Complex.continuous_ofReal.comp
        ((continuous_snd.add
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst)).pow 2))
  exact (hc.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0 : Euclid3) (D + 2 + π)).prod isCompact_Icc)).mono_set
    (Set.prod_mono (hatBoxDomain_subset_closedBall hD) Ioo_subset_Icc_self)

private lemma bogovskiiOp_eq_fourier_integral {ψ g : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (x : Euclid3) (j : Fin 3) :
    ((bogovskiiOp ψ D g x j : ℝ) : ℂ) =
      ∫ ξ : Euclid3,
        𝓕 (fun y ↦ (ψ y : ℂ)) ξ * Complex.exp ((2 * π * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (g y : ℂ))) x := by
  let ψC : Euclid3 → ℂ := fun y ↦ (ψ y : ℂ)
  have hψC_cont : Continuous ψC := Complex.continuous_ofReal.comp hψ_smooth.continuous
  have hψC_int : Integrable ψC volume :=
    hψC_cont.integrable_of_hasCompactSupport (hψ_supp.comp_left Complex.ofReal_zero)
  have hFψ_norm_int : Integrable (fun ξ : Euclid3 ↦ ‖𝓕 ψC ξ‖) volume :=
    (integrable_fourier_smooth_compact hψ_smooth hψ_supp D).1
  have hFψ_int : Integrable (𝓕 ψC) volume :=
    hFψ_norm_int.mono' hψC_int.continuous_fourier.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hinv : ∀ y : Euclid3, ψC y =
      ∫ ξ : Euclid3, Complex.exp ((2 * π * ⟪y, ξ⟫ : ℝ) * Complex.I) * 𝓕 ψC ξ := fun y ↦ by
    have h1 := congrFun (hψC_cont.fourierInv_fourier_eq hψC_int hFψ_int) y
    rw [← h1, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm]
  set S : Set (Euclid3 × ℝ) := hatBoxDomain D ×ˢ Ioo (0 : ℝ) D
  have hS_meas : MeasurableSet S := (isOpen_hatBoxDomain D).measurableSet.prod measurableSet_Ioo
  have hS_fin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_hatBoxDomain_lt_top D) (measure_Ioo_lt_top (μ := volume))
  have hprodS : (volume : Measure (Euclid3 × ℝ)).restrict S =
      (volume.restrict (hatBoxDomain D)).prod (volume.restrict (Ioo (0 : ℝ) D)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hB_coord : ((bogovskiiOp ψ D g x j : ℝ) : ℂ) =
      ∫ q in S, ((g (x - hatBoxMap q.1) : ℂ) * ψC (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) *
        (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ)) := by
    have hint_S : IntegrableOn (fun q : Euclid3 × ℝ ↦
        (g (x - hatBoxMap q.1) * ψ (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) * (q.2 + q.1 0) ^ 2) •
          hatBoxUnit (q.1 1) (q.1 2)) S volume := by
      have hθ : Continuous (fun q : Euclid3 × ℝ ↦ hatBoxUnit (q.1 1) (q.1 2)) :=
        continuous_hatBoxUnit.comp
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_fst).prodMk
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_fst))
      have hc : Continuous (fun q : Euclid3 × ℝ ↦
          (g (x - hatBoxMap q.1) * ψ (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) *
            (q.2 + q.1 0) ^ 2) • hatBoxUnit (q.1 1) (q.1 2)) :=
        (((hg_cont.comp (continuous_const.sub (continuous_hatBoxMap.comp continuous_fst))).mul
          (hψ_smooth.continuous.comp (continuous_const.add (continuous_snd.smul hθ)))).mul
          ((continuous_snd.add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst)).pow 2)).smul hθ
      exact (hc.continuousOn.integrableOn_compact
        ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
        (Set.prod_mono (hatBoxDomain_subset_closedBall hD) Ioo_subset_Icc_self)
    have hB_S : bogovskiiOp ψ D g x = ∫ q in S,
        (g (x - hatBoxMap q.1) * ψ (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) * (q.2 + q.1 0) ^ 2) •
          hatBoxUnit (q.1 1) (q.1 2) := by
      rw [hprodS, integral_prod _ (by rwa [← hprodS]), bogovskiiOp_def]
    rw [hB_S]
    let L : Euclid3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j)
    rw [show ((∫ q in S, (g (x - hatBoxMap q.1) * ψ (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) *
        (q.2 + q.1 0) ^ 2) • hatBoxUnit (q.1 1) (q.1 2)) j : ℂ) = L _ from rfl,
      ← L.integral_comp_comm hint_S]
    refine setIntegral_congr_fun hS_meas fun q _ ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, ψC]
    push_cast; ring
  rw [hB_coord]
  let H : Euclid3 × ℝ → Euclid3 → ℂ := fun q ξ ↦
    𝓕 ψC ξ * Complex.exp ((2 * π * ⟪x, ξ⟫ : ℝ) * Complex.I) *
      ((g (x - hatBoxMap q.1) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ) *
        Complex.exp ((2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), ξ⟫ : ℝ) * Complex.I) *
        (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ))
  have hH_cont : Continuous (Function.uncurry H) := by
    have hθ : Continuous (fun z : (Euclid3 × ℝ) × Euclid3 ↦ hatBoxUnit (z.1.1 1) (z.1.1 2)) :=
      continuous_hatBoxUnit.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
          (continuous_fst.comp continuous_fst)).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
            (continuous_fst.comp continuous_fst)))
    have h12 : Continuous (fun z : (Euclid3 × ℝ) × Euclid3 ↦
        𝓕 ψC z.2 * Complex.exp ((2 * π * ⟪x, z.2⟫ : ℝ) * Complex.I)) :=
      (hψC_int.continuous_fourier.comp continuous_snd).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.inner continuous_snd))).mul continuous_const))
    have h345 : Continuous (fun z : (Euclid3 × ℝ) × Euclid3 ↦
        (g (x - hatBoxMap z.1.1) : ℂ) * ((hatBoxUnit (z.1.1 1) (z.1.1 2) j : ℝ) : ℂ) *
          Complex.exp ((2 * π * z.1.2 * ⟪hatBoxUnit (z.1.1 1) (z.1.1 2), z.2⟫ : ℝ) * Complex.I) *
          (((z.1.2 + z.1.1 0) ^ 2 : ℝ) : ℂ)) :=
      (((Complex.continuous_ofReal.comp
          (hg_cont.comp (continuous_const.sub
            (continuous_hatBoxMap.comp (continuous_fst.comp continuous_fst))))).mul
        (Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp hθ))).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_snd.comp continuous_fst)).mul
              (hθ.inner continuous_snd))).mul continuous_const))).mul
        (Complex.continuous_ofReal.comp
          (((continuous_snd.comp continuous_fst).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
              (continuous_fst.comp continuous_fst))).pow 2))
    exact h12.mul h345
  have hH_int : Integrable (Function.uncurry H)
      (((volume : Measure (Euclid3 × ℝ)).restrict S).prod (volume : Measure Euclid3)) := by
    obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn
    have hg_bd : ∀ y : Euclid3, ‖(g y : ℂ)‖ ≤ max M 0 := fun y ↦ by
      rw [Complex.norm_real]
      by_cases hy : y ∈ tsupport g
      · exact (hM y hy).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
    have hdom_q : Integrable (fun _ : Euclid3 × ℝ ↦ max M 0 * (2 * D) ^ 2)
        ((volume : Measure (Euclid3 × ℝ)).restrict S) := integrableOn_const hS_fin.ne
    refine (hdom_q.mul_prod hFψ_norm_int).mono' hH_cont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS_meas)] with ⟨q, ξ⟩ hqS
    rw [Function.uncurry_apply_pair]
    have hp := mem_hatBoxDomain.mp hqS.1
    have hθ_bd : ‖((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |hatBoxUnit (q.1 1) (q.1 2) j| = ‖hatBoxUnit (q.1 1) (q.1 2) j‖ := rfl
        _ ≤ ‖hatBoxUnit (q.1 1) (q.1 2)‖ := PiLp.norm_apply_le _ j
        _ = 1 := norm_hatBoxUnit ⟨hp.2.1.1.le, hp.2.1.2.le⟩ (q.1 2)
    have hrp_bd : ‖(((q.2 + q.1 0) ^ 2 : ℝ) : ℂ)‖ ≤ (2 * D) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hqS.2.1, hqS.2.2, hp.1.1, hp.1.2]
    simp only [H, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : ‖(g (x - hatBoxMap q.1) : ℂ)‖ * ‖((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ)‖ ≤
        max M 0 := by
      nlinarith [hg_bd (x - hatBoxMap q.1), norm_nonneg (g (x - hatBoxMap q.1) : ℂ)]
    have h2 : ‖(g (x - hatBoxMap q.1) : ℂ)‖ * ‖((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ)‖ *
        ‖(((q.2 + q.1 0) ^ 2 : ℝ) : ℂ)‖ ≤ max M 0 * (2 * D) ^ 2 :=
      mul_le_mul h1 hrp_bd (norm_nonneg _) (le_max_right _ _)
    nlinarith [norm_nonneg (𝓕 ψC ξ)]
  have hsubst : (∫ q in S, ((g (x - hatBoxMap q.1) : ℂ) *
        ψC (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) *
        (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ))) =
      ∫ q in S, ∫ ξ : Euclid3, H q ξ := by
    refine setIntegral_congr_fun hS_meas fun q _ ↦ ?_
    rw [hinv (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)),
      ← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hexp : Complex.exp ((2 * π * ⟪x + q.2 • hatBoxUnit (q.1 1) (q.1 2), ξ⟫ : ℝ) * Complex.I) =
        Complex.exp ((2 * π * ⟪x, ξ⟫ : ℝ) * Complex.I) *
          Complex.exp ((2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), ξ⟫ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      rw [inner_add_left, real_inner_smul_left]; push_cast; ring
    simp only [H, hexp]; ring
  rw [hsubst, integral_integral_swap hH_int]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [convolution_bogovskiiKernel_eq_hatBox hD ξ j hg_cont hg_supp x]
  have hint_q : Integrable (fun q : Euclid3 × ℝ ↦
      (g (x - hatBoxMap q.1) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ) *
        Complex.exp ((2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), ξ⟫ : ℝ) * Complex.I) *
        (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ))
      ((volume.restrict (hatBoxDomain D)).prod (volume.restrict (Ioo (0 : ℝ) D))) := by
    rw [← hprodS]; exact integrable_hatBox_conv_integrand hD ξ x j hg_cont
  rw [← integral_prod _ hint_q, ← hprodS, ← integral_const_mul]

private lemma continuous_convolution_bogovskiiKernel {D : ℝ} (hD : 0 < D) (j : Fin 3)
    {g : Euclid3 → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Continuous (fun z : Euclid3 × Euclid3 ↦
      (bogovskiiKernel D z.1 j ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (g y : ℂ))) z.2) := by
  set S : Set (Euclid3 × ℝ) := hatBoxDomain D ×ˢ Ioo (0 : ℝ) D
  have hS_meas : MeasurableSet S := (isOpen_hatBoxDomain D).measurableSet.prod measurableSet_Ioo
  have hS_fin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_hatBoxDomain_lt_top D) (measure_Ioo_lt_top (μ := volume))
  have heq : (fun z : Euclid3 × Euclid3 ↦
      (bogovskiiKernel D z.1 j ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (g y : ℂ))) z.2) =
      fun z : Euclid3 × Euclid3 ↦
        ∫ q in S, ((g (z.2 - hatBoxMap q.1) : ℂ) * ((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ) *
          Complex.exp ((2 * π * q.2 * ⟪hatBoxUnit (q.1 1) (q.1 2), z.1⟫ : ℝ) * Complex.I) *
          (((q.2 + q.1 0) ^ 2 : ℝ) : ℂ)) := by
    ext ⟨ξ, x⟩
    rw [convolution_bogovskiiKernel_eq_hatBox hD ξ j hg_cont hg_supp x]
    have hprodS : (volume : Measure (Euclid3 × ℝ)).restrict S =
        (volume.restrict (hatBoxDomain D)).prod (volume.restrict (Ioo (0 : ℝ) D)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprodS, integral_prod _
      (by rw [← hprodS]; exact integrable_hatBox_conv_integrand hD ξ x j hg_cont)]
  rw [heq]
  obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_bd : ∀ y : Euclid3, ‖(g y : ℂ)‖ ≤ max M 0 := fun y ↦ by
    rw [Complex.norm_real]
    by_cases hy : y ∈ tsupport g
    · exact (hM y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : Euclid3 × ℝ ↦ max M 0 * (2 * D) ^ 2) ?_ ?_ (integrableOn_const hS_fin.ne) ?_
  · intro z
    exact (integrable_hatBox_conv_integrand hD z.1 z.2 j hg_cont).aestronglyMeasurable
  · intro z
    filter_upwards [ae_restrict_mem hS_meas] with q hqS
    have hp := mem_hatBoxDomain.mp hqS.1
    have hθ_bd : ‖((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |hatBoxUnit (q.1 1) (q.1 2) j| = ‖hatBoxUnit (q.1 1) (q.1 2) j‖ := rfl
        _ ≤ ‖hatBoxUnit (q.1 1) (q.1 2)‖ := PiLp.norm_apply_le _ j
        _ = 1 := norm_hatBoxUnit ⟨hp.2.1.1.le, hp.2.1.2.le⟩ (q.1 2)
    have hrp_bd : ‖(((q.2 + q.1 0) ^ 2 : ℝ) : ℂ)‖ ≤ (2 * D) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hqS.2.1, hqS.2.2, hp.1.1, hp.1.2]
    simp only [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : ‖(g (z.2 - hatBoxMap q.1) : ℂ)‖ * ‖((hatBoxUnit (q.1 1) (q.1 2) j : ℝ) : ℂ)‖ ≤
        max M 0 := by
      nlinarith [hg_bd (z.2 - hatBoxMap q.1), norm_nonneg (g (z.2 - hatBoxMap q.1) : ℂ)]
    exact mul_le_mul h1 hrp_bd (norm_nonneg _) (le_max_right _ _)
  · refine Eventually.of_forall fun q ↦ ?_
    exact (((Complex.continuous_ofReal.comp
        (hg_cont.comp (continuous_snd.sub continuous_const))).mul continuous_const).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_fst))).mul
            continuous_const))).mul continuous_const

private lemma memLp_two_convolution_of_integrable_compact {K : Euclid3 → ℂ} {g : Euclid3 → ℂ}
    (hK : Integrable K volume) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (K ⋆[ContinuousLinearMap.mul ℂ ℂ] g) volume ∧
    MemLp (K ⋆[ContinuousLinearMap.mul ℂ ℂ] g) 2 volume := by
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hconv_int : Integrable (K ⋆[ContinuousLinearMap.mul ℂ ℂ] g) volume :=
    hK.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg_int
  refine ⟨hconv_int, ?_⟩
  obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_bd : ∀ y : Euclid3, ‖g y‖ ≤ max M 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport g
    · exact (hM y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
  have hconv_bd : ∀ x : Euclid3,
      ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ≤ (∫ h, ‖K h‖) * max M 0 := fun x ↦ by
    rw [convolution_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono ((hK.norm.mul_const (max M 0)).mono'
      (hK.aestronglyMeasurable.mul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm
      (Eventually.of_forall fun h ↦ by
        simp only [ContinuousLinearMap.mul_apply', Complex.norm_mul, Real.norm_of_nonneg
          (mul_nonneg (norm_nonneg (K h)) (norm_nonneg (g (x - h))))]
        exact mul_le_mul_of_nonneg_left (hg_bd (x - h)) (norm_nonneg (K h))))
      (hK.norm.mul_const (max M 0)) (fun h ↦ by
        simp only [ContinuousLinearMap.mul_apply', Complex.norm_mul]
        exact mul_le_mul_of_nonneg_left (hg_bd (x - h)) (norm_nonneg (K h)))
  have hsq_int : Integrable (fun x ↦ ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ^ 2) volume := by
    refine (hconv_int.norm.mul_const ((∫ h, ‖K h‖) * max M 0)).mono'
      (hconv_int.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_left (hconv_bd x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm hconv_int.aestronglyMeasurable).mpr hsq_int

/-- $L^2$ value bound for `bogovskiiOp ψ D g`:
$$\|(B_{\psi, D} g)_j\|_{L^2(\mathbb{R}^3)} \le
  16\pi D^4 \left(\int_{\mathbb{R}^3} \|\widehat{\psi}(\xi)\|\, d\xi\right)
  \|g\|_{L^2(\mathbb{R}^3)}.$$ -/
theorem eLpNorm_bogovskiiOp_two_le {ψ g : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (j : Fin 3) :
    eLpNorm (fun x : Euclid3 ↦ bogovskiiOp ψ D g x j) 2 volume ≤
      ENNReal.ofReal (16 * π * D ^ 4 * ∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖) *
        eLpNorm g 2 volume := by
  let ψC : Euclid3 → ℂ := fun y ↦ (ψ y : ℂ)
  let gC : Euclid3 → ℂ := fun y ↦ (g y : ℂ)
  have hgC_cont : Continuous gC := Complex.continuous_ofReal.comp hg_cont
  have hgC_supp : HasCompactSupport gC := hg_supp.comp_left Complex.ofReal_zero
  have hgC_int : Integrable gC volume := hgC_cont.integrable_of_hasCompactSupport hgC_supp
  have hgC_L2 : MemLp gC 2 volume := hgC_cont.memLp_of_hasCompactSupport hgC_supp
  have heLp_g : eLpNorm gC 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae hgC_cont.aestronglyMeasurable hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [gC])
  let F : Euclid3 → Euclid3 → ℂ := fun ξ x ↦
    𝓕 ψC ξ * Complex.exp ((2 * π * ⟪x, ξ⟫ : ℝ) * Complex.I) *
      (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] gC) x
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun z : Euclid3 × Euclid3 ↦ 𝓕 ψC z.1) :=
      ((Complex.continuous_ofReal.comp hψ_smooth.continuous).integrable_of_hasCompactSupport
        (hψ_supp.comp_left Complex.ofReal_zero)).continuous_fourier.comp continuous_fst
    have h2 : Continuous (fun z : Euclid3 × Euclid3 ↦
        Complex.exp ((2 * π * ⟪z.2, z.1⟫ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
    exact (h1.mul h2).mul (continuous_convolution_bogovskiiKernel hD j hg_cont hg_supp)
  have hrew : (fun x : Euclid3 ↦ ((bogovskiiOp ψ D g x j : ℝ) : ℂ)) = fun x ↦ ∫ ξ, F ξ x :=
    funext fun x ↦ bogovskiiOp_eq_fourier_integral hD hψ_smooth hψ_supp hg_cont hg_supp x j
  have hB_meas_C : AEStronglyMeasurable (fun x : Euclid3 ↦ ((bogovskiiOp ψ D g x j : ℝ) : ℂ))
      volume := by
    rw [hrew]; exact hF_cont.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hB_meas_R : AEStronglyMeasurable (fun x : Euclid3 ↦ bogovskiiOp ψ D g x j) volume := by
    have hre : (fun x : Euclid3 ↦ bogovskiiOp ψ D g x j) =
        fun x ↦ Complex.reCLM ((bogovskiiOp ψ D g x j : ℝ) : ℂ) := by ext x; simp
    rw [hre]; exact Complex.reCLM.continuous.comp_aestronglyMeasurable hB_meas_C
  have heLp_B : eLpNorm (fun x : Euclid3 ↦ bogovskiiOp ψ D g x j) 2 volume =
      eLpNorm (fun x : Euclid3 ↦ ((bogovskiiOp ψ D g x j : ℝ) : ℂ)) 2 volume :=
    eLpNorm_congr_norm_ae hB_meas_R hB_meas_C (Eventually.of_forall fun x ↦ by simp)
  rw [heLp_B, hrew]
  let w : Euclid3 → ℝ := fun ξ ↦ ‖𝓕 ψC ξ‖
  have hw_int : Integrable w volume := (integrable_fourier_smooth_compact hψ_smooth hψ_supp D).1
  set C0 : ℝ := 16 * π * D ^ 4 * (eLpNorm g 2 volume).toReal
  have hC0 : 0 ≤ C0 := by positivity
  have hslice : ∀ ξ : Euclid3, eLpNorm (F ξ) 2 volume ≤ ENNReal.ofReal (C0 * w ξ) := fun ξ ↦ by
    have hK_int := integrable_bogovskiiKernel hD ξ j
    obtain ⟨hconv_int, hconv_L2⟩ := memLp_two_convolution_of_integrable_compact hK_int hgC_cont
      hgC_supp
    have hnorm_F : eLpNorm (F ξ) 2 volume =
        ENNReal.ofReal (w ξ) * eLpNorm (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] gC)
          2 volume := by
      have h1 : eLpNorm (F ξ) 2 volume =
          eLpNorm (‖𝓕 ψC ξ‖ • (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] gC))
            2 volume :=
        eLpNorm_congr_norm_ae
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (hconv_int.aestronglyMeasurable.const_smul ‖𝓕 ψC ξ‖)
          (Eventually.of_forall fun x ↦ by
            simp only [F, Pi.smul_apply, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              norm_smul, Real.norm_of_nonneg (norm_nonneg _)])
      rw [h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [hnorm_F, ← hconv_int.eLpNorm_fourier_two_eq hconv_L2]
    have hF_le : eLpNorm (𝓕 (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] gC)) 2 volume ≤
        ENNReal.ofReal (16 * π * D ^ 4) * eLpNorm (𝓕 gC) 2 volume := by
      have h1 : eLpNorm (𝓕 (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] gC)) 2 volume ≤
          eLpNorm ((16 * π * D ^ 4) • 𝓕 gC) 2 volume :=
        eLpNorm_mono_ae hconv_int.continuous_fourier.aestronglyMeasurable
          (Eventually.of_forall fun η ↦ by
            rw [Real.fourier_mul_convolution_eq hK_int hgC_int η, Pi.smul_apply, Complex.norm_mul,
              norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (norm_fourier_bogovskiiKernel_le hD ξ η j)
              (norm_nonneg _))
      rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)] at h1
    rw [hgC_int.eLpNorm_fourier_two_eq hgC_L2, heLp_g] at hF_le
    calc ENNReal.ofReal (w ξ) *
            eLpNorm (𝓕 (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] gC)) 2 volume
        ≤ ENNReal.ofReal (w ξ) * (ENNReal.ofReal (16 * π * D ^ 4) * eLpNorm g 2 volume) :=
          mul_le_mul_of_nonneg_left hF_le bot_le
      _ = ENNReal.ofReal (C0 * w ξ) := by
          have hg_fin : eLpNorm g 2 volume ≠ ⊤ := by rw [← heLp_g]; exact hgC_L2.eLpNorm_ne_top
          rw [← ENNReal.ofReal_toReal hg_fin, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1; simp only [C0]; ring
  have hbm := eLpNorm_integral_two_le hF_cont.aestronglyMeasurable
    (fun _ ↦ norm_nonneg _) hw_int hC0
    (fun ξ x h0 ↦ by have : 𝓕 ψC ξ = 0 := norm_eq_zero.mp h0; simp [F, this]) hslice
  refine hbm.trans_eq ?_
  have hg_fin : eLpNorm g 2 volume ≠ ⊤ := by rw [← heLp_g]; exact hgC_L2.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hg_fin,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))]
  congr 1; simp only [C0]; ring

/-- $L^2$ gradient-input bound for `bogovskiiOp w D (∂_v f)`:
$$\|(B_{w, D}(D_v f))_j\|_{L^2(\mathbb{R}^3)} \le
  (28\pi + 36\pi\sqrt{2})\, D^3 \|v\|
    \left(\int_{\mathbb{R}^3} \|\widehat{w}(\xi)\|(1 + 2\pi D \|\xi\|)\, d\xi\right)
    \|f\|_{L^2(\mathbb{R}^3)}.$$ -/
theorem eLpNorm_bogovskiiOp_fderiv_two_le {w f : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_supp : HasCompactSupport w)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) (v : Euclid3) (j : Fin 3) :
    eLpNorm (fun x : Euclid3 ↦ bogovskiiOp w D (fun y ↦ fderiv ℝ f y v) x j) 2 volume ≤
      ENNReal.ofReal ((28 * π + 36 * π * Real.sqrt 2) * D ^ 3 * ‖v‖ *
        ∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (w y : ℂ)) ξ‖ * (1 + 2 * π * D * ‖ξ‖)) *
        eLpNorm f 2 volume := by
  let wC : Euclid3 → ℂ := fun y ↦ (w y : ℂ)
  let fC : Euclid3 → ℂ := fun y ↦ (f y : ℂ)
  let df : Euclid3 → ℝ := fun y ↦ fderiv ℝ f y v
  let dfC : Euclid3 → ℂ := fun y ↦ (df y : ℂ)
  have hdf_cont : Continuous df :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf_smooth.continuous_fderiv (by simp))
  have hdf_supp : HasCompactSupport df := hasCompactSupport_fderiv_apply hf_supp v
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf_smooth.continuous
  have hfC_supp : HasCompactSupport fC := hf_supp.comp_left Complex.ofReal_zero
  have hfC_int : Integrable fC volume := hfC_cont.integrable_of_hasCompactSupport hfC_supp
  have hfC_L2 : MemLp fC 2 volume := hfC_cont.memLp_of_hasCompactSupport hfC_supp
  have hfC_diff : Differentiable ℝ fC :=
    (Complex.ofRealCLM.contDiff.comp hf_smooth).differentiable (by simp)
  have hfC_fderiv_int : Integrable (fderiv ℝ fC) volume := by
    have hfc : Continuous (fderiv ℝ fC) :=
      (Complex.ofRealCLM.contDiff.comp hf_smooth).continuous_fderiv (by simp)
    have hfs : HasCompactSupport (fderiv ℝ fC) := by
      refine HasCompactSupport.of_support_subset_isCompact hfC_supp fun y hy ↦ ?_
      by_contra hnot; apply hy
      have h0 : fC =ᶠ[nhds y] fun _ ↦ (0 : ℂ) :=
        Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      simp [h0.fderiv_eq]
    exact hfc.integrable_of_hasCompactSupport hfs
  have hdfC_eq : dfC = fun y ↦ fderiv ℝ fC y v := by
    ext y
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hf_smooth.differentiable (by simp) y).hasFDerivAt).fderiv
    have heval := congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L v) hcomp
    simpa [dfC, df, fC, Function.comp_def] using heval.symm
  have hdfC_cont : Continuous dfC := Complex.continuous_ofReal.comp hdf_cont
  have hdfC_supp : HasCompactSupport dfC := hdf_supp.comp_left Complex.ofReal_zero
  have hdfC_int : Integrable dfC volume := hdfC_cont.integrable_of_hasCompactSupport hdfC_supp
  have heLp_f : eLpNorm fC 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hfC_cont.aestronglyMeasurable hf_smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [fC])
  let F : Euclid3 → Euclid3 → ℂ := fun ξ x ↦
    𝓕 wC ξ * Complex.exp ((2 * π * ⟪x, ξ⟫ : ℝ) * Complex.I) *
      (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] dfC) x
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun z : Euclid3 × Euclid3 ↦ 𝓕 wC z.1) :=
      ((Complex.continuous_ofReal.comp hw_smooth.continuous).integrable_of_hasCompactSupport
        (hw_supp.comp_left Complex.ofReal_zero)).continuous_fourier.comp continuous_fst
    have h2 : Continuous (fun z : Euclid3 × Euclid3 ↦
        Complex.exp ((2 * π * ⟪z.2, z.1⟫ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
    exact (h1.mul h2).mul (continuous_convolution_bogovskiiKernel hD j hdf_cont hdf_supp)
  have hrew : (fun x : Euclid3 ↦ ((bogovskiiOp w D df x j : ℝ) : ℂ)) = fun x ↦ ∫ ξ, F ξ x :=
    funext fun x ↦ bogovskiiOp_eq_fourier_integral hD hw_smooth hw_supp hdf_cont hdf_supp x j
  have hB_meas_C : AEStronglyMeasurable (fun x : Euclid3 ↦ ((bogovskiiOp w D df x j : ℝ) : ℂ))
      volume := by
    rw [hrew]; exact hF_cont.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hB_meas_R : AEStronglyMeasurable (fun x : Euclid3 ↦ bogovskiiOp w D df x j) volume := by
    have hre : (fun x : Euclid3 ↦ bogovskiiOp w D df x j) =
        fun x ↦ Complex.reCLM ((bogovskiiOp w D df x j : ℝ) : ℂ) := by ext x; simp
    rw [hre]; exact Complex.reCLM.continuous.comp_aestronglyMeasurable hB_meas_C
  have heLp_B : eLpNorm (fun x : Euclid3 ↦ bogovskiiOp w D df x j) 2 volume =
      eLpNorm (fun x : Euclid3 ↦ ((bogovskiiOp w D df x j : ℝ) : ℂ)) 2 volume :=
    eLpNorm_congr_norm_ae hB_meas_R hB_meas_C (Eventually.of_forall fun x ↦ by simp)
  rw [heLp_B, hrew]
  let wt : Euclid3 → ℝ := fun ξ ↦ ‖𝓕 wC ξ‖ * (1 + 2 * π * D * ‖ξ‖)
  have hwt_nonneg : ∀ ξ : Euclid3, 0 ≤ wt ξ := fun ξ ↦ by positivity
  have hwt_int : Integrable wt volume := (integrable_fourier_smooth_compact hw_smooth hw_supp D).2
  set C1 : ℝ := (28 * π + 36 * π * Real.sqrt 2) * D ^ 3 * ‖v‖ * (eLpNorm f 2 volume).toReal
  have hC1 : 0 ≤ C1 := by positivity
  have hslice : ∀ ξ : Euclid3, eLpNorm (F ξ) 2 volume ≤ ENNReal.ofReal (C1 * wt ξ) := fun ξ ↦ by
    have hK_int := integrable_bogovskiiKernel hD ξ j
    obtain ⟨hconv_int, hconv_L2⟩ := memLp_two_convolution_of_integrable_compact hK_int hdfC_cont
      hdfC_supp
    have hnorm_F : eLpNorm (F ξ) 2 volume =
        ENNReal.ofReal ‖𝓕 wC ξ‖ *
          eLpNorm (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] dfC) 2 volume := by
      have h1 : eLpNorm (F ξ) 2 volume =
          eLpNorm (‖𝓕 wC ξ‖ • (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] dfC))
            2 volume :=
        eLpNorm_congr_norm_ae
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (hconv_int.aestronglyMeasurable.const_smul ‖𝓕 wC ξ‖)
          (Eventually.of_forall fun x ↦ by
            simp only [F, Pi.smul_apply, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              norm_smul, Real.norm_of_nonneg (norm_nonneg _)])
      rw [h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [hnorm_F, ← hconv_int.eLpNorm_fourier_two_eq hconv_L2]
    set Mξ : ℝ := (28 * π + 36 * π * Real.sqrt 2) * D ^ 3 * (1 + 2 * π * D * ‖ξ‖) * ‖v‖
    have hF_le : eLpNorm (𝓕 (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] dfC)) 2 volume ≤
        ENNReal.ofReal Mξ * eLpNorm (𝓕 fC) 2 volume := by
      have h1 : eLpNorm (𝓕 (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] dfC)) 2 volume ≤
          eLpNorm (Mξ • 𝓕 fC) 2 volume :=
        eLpNorm_mono_ae hconv_int.continuous_fourier.aestronglyMeasurable
          (Eventually.of_forall fun η ↦ by
            rw [Real.fourier_mul_convolution_eq hK_int hdfC_int η, hdfC_eq,
              TauCeti.fourier_fderiv_apply hfC_int hfC_diff hfC_fderiv_int v η, smul_eq_mul,
              Pi.smul_apply, Complex.norm_mul, Complex.norm_mul, norm_smul,
              Real.norm_of_nonneg (by positivity)]
            have h2pi_norm : ‖(2 * π * Complex.I * (⟪η, v⟫ : ℂ))‖ = 2 * π * |⟪η, v⟫| := by
              simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
                Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
            rw [h2pi_norm]
            have hcs : |⟪η, v⟫| ≤ ‖η‖ * ‖v‖ := abs_real_inner_le_norm η v
            have hmul := mul_norm_fourier_bogovskiiKernel_le hD ξ η j
            calc ‖𝓕 (bogovskiiKernel D ξ j) η‖ * (2 * π * |⟪η, v⟫| * ‖𝓕 fC η‖)
                ≤ ‖𝓕 (bogovskiiKernel D ξ j) η‖ * (2 * π * (‖η‖ * ‖v‖) * ‖𝓕 fC η‖) := by gcongr
              _ = (2 * π * ‖η‖ * ‖𝓕 (bogovskiiKernel D ξ j) η‖) * (‖v‖ * ‖𝓕 fC η‖) := by ring
              _ ≤ ((28 * π + 36 * π * Real.sqrt 2) * D ^ 3 * (1 + 2 * π * D * ‖ξ‖)) *
                    (‖v‖ * ‖𝓕 fC η‖) :=
                  mul_le_mul_of_nonneg_right hmul (by positivity)
              _ = Mξ * ‖𝓕 fC η‖ := by simp only [Mξ]; ring)
      rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)] at h1
    rw [hfC_int.eLpNorm_fourier_two_eq hfC_L2, heLp_f] at hF_le
    calc ENNReal.ofReal ‖𝓕 wC ξ‖ *
            eLpNorm (𝓕 (bogovskiiKernel D ξ j ⋆[ContinuousLinearMap.mul ℂ ℂ] dfC)) 2 volume
        ≤ ENNReal.ofReal ‖𝓕 wC ξ‖ * (ENNReal.ofReal Mξ * eLpNorm f 2 volume) :=
          mul_le_mul_of_nonneg_left hF_le bot_le
      _ = ENNReal.ofReal (C1 * wt ξ) := by
          have hf_fin : eLpNorm f 2 volume ≠ ⊤ := by rw [← heLp_f]; exact hfC_L2.eLpNorm_ne_top
          rw [← ENNReal.ofReal_toReal hf_fin, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1; simp only [C1, Mξ, wt]; ring
  have hbm := eLpNorm_integral_two_le hF_cont.aestronglyMeasurable
    hwt_nonneg hwt_int hC1
    (fun ξ x h0 ↦ by
      have hpos : 0 < 1 + 2 * π * D * ‖ξ‖ := by positivity
      have : 𝓕 wC ξ = 0 := norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos.ne')
      simp [F, this]) hslice
  refine hbm.trans_eq ?_
  have hf_fin : eLpNorm f 2 volume ≠ ⊤ := by rw [← heLp_f]; exact hfC_L2.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hf_fin,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (integral_nonneg hwt_nonneg))]
  congr 1; simp only [C1, wt]; ring

end FourierBounds

/-! ### Part 3: Bounded Star-Shaped Bogovskii Right Inverse on `L²₀(U)` -/

section StarShapedRightInverse

private lemma eLpNorm_restrict_eq_eLpNorm_of_tsupport_subset {U : Set Euclid3} (hU : IsOpen U)
    {g : Euclid3 → ℝ} (hg : tsupport g ⊆ U) :
    eLpNorm g 2 (volume.restrict U) = eLpNorm g 2 volume := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet,
    Set.indicator_eq_self.mpr ((subset_tsupport g).trans hg)]

private lemma norm_testFunctionLp_eq_eLpNorm {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (φ : 𝓓(Ω, ℝ)) :
    ‖testFunctionLp (mu := volume) (Omega := Ω) 2 φ‖ =
      (eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume).toReal := by
  rw [Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ)]
  exact eLpNorm_restrict_eq_eLpNorm_of_tsupport_subset Ω.isOpen φ.tsupport_subset

private lemma exists_normed_weight_in_innerBall {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ closedBall x₀ (r₀ / 2) ∧ ∫ x, w x = 1 := by
  let b : ContDiffBump x₀ := ⟨r₀ / 4, r₀ / 2, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]

private def testFunctionIntL (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := ∫ x : EuclideanSpace ℝ (Fin 3), (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x
  map_add' φ ψ := integral_add
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
  map_smul' c φ := by simpa using integral_smul c (φ : EuclideanSpace ℝ (Fin 3) → ℝ)

private def zeroMeanTestInclL {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    LinearMap.ker (testFunctionIntL Ω) →ₗ[ℝ] l2ZeroMeanSubmodule Ω :=
  ((testFunctionLpₗ (mu := volume) (Omega := Ω) 2).comp
      (LinearMap.ker (testFunctionIntL Ω)).subtype).codRestrict
    (l2ZeroMeanSubmodule Ω) fun φ ↦ by
      rw [LinearMap.comp_apply, Submodule.coe_subtype, testFunctionLpₗ_apply,
        mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hΩ_bdd.measure_lt_top,
        integral_congr_ae (testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ.1)]
      have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
            (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          ∫ x : EuclideanSpace ℝ (Fin 3), (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        rw [← integral_indicator Ω.isOpen.measurableSet,
          Set.indicator_eq_self.mpr ((subset_tsupport _).trans φ.1.tsupport_subset)]
      rw [h1]; exact φ.2

private lemma coe_zeroMeanTestInclL {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (φ : LinearMap.ker (testFunctionIntL Ω)) :
    (zeroMeanTestInclL hΩ_bdd φ :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
      testFunctionLp (mu := volume) (Omega := Ω) 2 φ.1 := by
  simp only [zeroMeanTestInclL, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, testFunctionLpₗ_apply]

private lemma denseRange_zeroMean_testFunctions {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (w_test : 𝓓(Ω, ℝ)) (hw_int : ∫ x : EuclideanSpace ℝ (Fin 3), (w_test : _ → ℝ) x = 1) :
    DenseRange (zeroMeanTestInclL hΩ_bdd) := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by simpa using hfin⟩
  have : CompleteSpace (l2ZeroMeanSubmodule Ω) :=
    (isClosed_l2ZeroMeanSubmodule hfin).completeSpace_coe
  have hcoe : (LinearMap.range (zeroMeanTestInclL hΩ_bdd) : Set (l2ZeroMeanSubmodule Ω)) =
      Set.range (zeroMeanTestInclL hΩ_bdd) := LinearMap.coe_range _
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply Subtype.ext
  apply Lp.ext
  let c : ℝ := ∫ x : Euclid3, (w_test : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x
  have hint_test : ∀ η : 𝓓(Ω, ℝ),
      Integrable (fun x : Euclid3 ↦ (η : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x) volume ∧
      ∫ x in (Ω : Set Euclid3), (η : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x =
        ∫ x : Euclid3, (η : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x := by
    intro η
    have hloc : LocallyIntegrableOn (f.1 : Euclid3 → ℝ) (Ω : Set Euclid3) volume :=
      Lp.locallyIntegrableOn f.1 (by simp)
    have hint : Integrable (fun x : Euclid3 ↦ (η : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x)
        volume := by
      simpa [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport
        η.contDiff.continuous η.hasCompactSupport η.tsupport_subset
    refine ⟨hint, ?_⟩
    rw [← integral_indicator Ω.isOpen.measurableSet]
    congr 1
    exact Set.indicator_eq_self.mpr ((Function.support_mul_subset_left _ _).trans
      ((subset_tsupport _).trans η.tsupport_subset))
  have hzero_sub : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), (f.1 : Euclid3 → ℝ) x - c = 0 := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.locallyIntegrableOn f.1 (by simp)).sub (locallyIntegrableOn_const c))
      fun g hg hgc hgs ↦ ?_
    let ψ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    let a : ℝ := ∫ x : Euclid3, g x
    let φ : 𝓓(Ω, ℝ) := ψ - a • w_test
    have hφ_mem : φ ∈ LinearMap.ker (testFunctionIntL Ω) := by
      rw [LinearMap.mem_ker]
      change testFunctionIntL Ω (ψ - a • w_test) = 0
      rw [map_sub, map_smul, smul_eq_mul, show testFunctionIntL Ω w_test = 1 from hw_int, mul_one]
      exact sub_self a
    have hinner : ⟪zeroMeanTestInclL hΩ_bdd ⟨φ, hφ_mem⟩, f⟫ = 0 := hf _ ⟨⟨φ, hφ_mem⟩, rfl⟩
    change ⟪(zeroMeanTestInclL hΩ_bdd ⟨φ, hφ_mem⟩ : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3))),
      f.1⟫ = 0 at hinner
    rw [coe_zeroMeanTestInclL, L2.inner_def] at hinner
    have hφ_int : ∫ x in (Ω : Set Euclid3),
        (φ : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x = 0 := by
      rw [← hinner]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
      rw [hx]; simp [RCLike.inner_apply, mul_comm]
    rw [(hint_test φ).2] at hφ_int
    have hsplit : (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x) =
        fun x ↦ g x * (f.1 : Euclid3 → ℝ) x -
          a * ((w_test : Euclid3 → ℝ) x * (f.1 : Euclid3 → ℝ) x) := by
      ext x
      simp only [φ, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change (g x - a * (w_test : Euclid3 → ℝ) x) * (f.1 : Euclid3 → ℝ) x = _
      ring
    have hg_int : Integrable (fun x : Euclid3 ↦ g x * (f.1 : Euclid3 → ℝ) x) volume :=
      (hint_test ψ).1
    rw [hsplit, integral_sub hg_int ((hint_test w_test).1.const_mul a),
      integral_const_mul] at hφ_int
    have hgc_int : Integrable (fun x : Euclid3 ↦ g x * c) volume :=
      (hg.continuous.integrable_of_hasCompactSupport hgc).mul_const c
    calc ∫ x : Euclid3, g x • ((f.1 : Euclid3 → ℝ) x - c)
        = ∫ x : Euclid3, (g x * (f.1 : Euclid3 → ℝ) x - g x * c) := by
          congr 1; ext x; simp [smul_eq_mul, mul_sub]
      _ = (∫ x : Euclid3, g x * (f.1 : Euclid3 → ℝ) x) - (∫ x : Euclid3, g x * c) :=
          integral_sub hg_int hgc_int
      _ = (∫ x : Euclid3, g x * (f.1 : Euclid3 → ℝ) x) - a * c := by
          rw [integral_mul_const]
      _ = 0 := hφ_int
  have hf_eq_c : (f.1 : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω : Set Euclid3)] fun _ ↦ c :=
    hzero_sub.mono fun _ hx ↦ sub_eq_zero.mp hx
  have hΩ_ne : (Ω : Set Euclid3).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hw0 : (w_test : Euclid3 → ℝ) = 0 := by
      ext x
      have hnot : x ∉ tsupport (w_test : Euclid3 → ℝ) := fun h ↦ by
        have hx := w_test.tsupport_subset h
        rw [hemp] at hx
        exact hx
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hw0] at hw_int
  have hvol_pos : 0 < volume.real (Ω : Set Euclid3) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Ω.isOpen.measure_pos volume hΩ_ne, hfin⟩
  have hf0 : ∫ x in (Ω : Set Euclid3), (f.1 : Euclid3 → ℝ) x = 0 :=
    (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin f.1).mp f.2
  rw [integral_congr_ae hf_eq_c, setIntegral_const, smul_eq_mul] at hf0
  have hc0 : c = 0 := (mul_eq_zero.mp hf0).resolve_left hvol_pos.ne'
  have hf_zero : (f.1 : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω : Set Euclid3)] fun _ ↦ (0 : ℝ) :=
    hf_eq_c.mono fun _ hx ↦ hx.trans hc0
  exact hf_zero.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Euclid3))).symm

private def bogovskiiCompTest {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (j : Fin 3) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  have hD : 0 < 2 * R₁ := by
    have hr₀ := (isStarShapedBall_iff.mp hU).2.1
    have hlt := (isStarShapedBall_iff.mp hU).2.2.1
    linarith
  have h0j : (0 : EuclideanSpace ℝ (Fin 3)) j = 0 := by simp
  have hcs := hasCompactSupport_and_tsupport_subset_bogovskiiOp hU hw_closedBall
    φ.hasCompactSupport φ.tsupport_subset
  ⟨fun x ↦ bogovskiiOp w (2 * R₁) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x j,
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_bogovskiiOp hD hw_smooth φ.contDiff),
    hcs.1.comp_left (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) h0j,
    (tsupport_comp_subset (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) h0j
      (bogovskiiOp w (2 * R₁) (φ : EuclideanSpace ℝ (Fin 3) → ℝ))).trans hcs.2⟩

private lemma bogovskiiCompTest_coe {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (j : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    (bogovskiiCompTest hU hw_smooth hw_closedBall j φ : EuclideanSpace ℝ (Fin 3) → ℝ) =
      fun x ↦ bogovskiiOp w (2 * R₁) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x j :=
  rfl

private lemma bogovskiiCompTest_partial_norm_le {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_comp : HasCompactSupport w)
    (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (j k : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    let D : ℝ := 2 * R₁
    let C_grad : ℝ :=
      (28 * π + 36 * π * Real.sqrt 2) * D ^ 3 *
        (∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (w y : ℂ)) ξ‖ * (1 + 2 * π * D * ‖ξ‖)) +
      16 * π * D ^ 4 *
        (∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single k (1 : ℝ)) : ℂ)) ξ‖)
    ‖w1pPartialDerivL k
        (W1p.ofTestFunctionₗ volume Ω 2 (bogovskiiCompTest hU hw_smooth hw_closedBall j φ))‖ ≤
      C_grad * (eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume).toReal := by
  intro D C_grad
  have hD : 0 < D := by
    have hr₀ := (isStarShapedBall_iff.mp hU).2.1
    have hlt := (isStarShapedBall_iff.mp hU).2.2.1
    dsimp [D]; linarith
  have hC_grad_nn : 0 ≤ C_grad :=
    add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hφ_L2_ne_top : eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume ≠ ⊤ :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top
  let ek : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 := by simp [ek]
  let cT := bogovskiiCompTest hU hw_smooth hw_closedBall j φ
  let g_jk : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ fderiv ℝ (cT : _ → ℝ) x ek
  have hae_part :
      (w1pPartialDerivL k (W1p.ofTestFunctionₗ volume Ω 2 cT) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] g_jk := by
    filter_upwards [w1pPartialDerivL_apply_ae k (W1p.ofTestFunctionₗ volume Ω 2 cT),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 cT] with x hx1 hx2
    rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), gradient,
      LinearIsometryEquiv.apply_symm_apply]
  have hnorm_part : ‖w1pPartialDerivL k (W1p.ofTestFunctionₗ volume Ω 2 cT)‖ =
      (eLpNorm g_jk 2 volume).toReal := by
    rw [Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae hae_part]
    have hsupp_g : tsupport g_jk ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
      have hsub : Function.support g_jk ⊆ tsupport (cT : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        intro y hy; by_contra hnot; apply hy
        have h0 : (cT : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[nhds y] fun _ ↦ (0 : ℝ) :=
          Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simp [g_jk, h0.fderiv_eq]
      exact (closure_minimal hsub (isClosed_tsupport _)).trans cT.tsupport_subset
    exact eLpNorm_restrict_eq_eLpNorm_of_tsupport_subset Ω.isOpen hsupp_g
  rw [hnorm_part]
  have hg_split : g_jk =
      (fun x ↦ bogovskiiOp w D (fun y ↦ fderiv ℝ (φ : _ → ℝ) y ek) x j) +
      (fun x ↦ bogovskiiOp (fun y ↦ fderiv ℝ w y ek) D (φ : _ → ℝ) x j) := by
    ext x
    have hB_diff := (contDiff_bogovskiiOp hD hw_smooth φ.contDiff).differentiable (by simp) x
    have hproj :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
        hB_diff.hasFDerivAt).fderiv
    have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L ek) hproj
    have h1 : g_jk x = (fderiv ℝ (bogovskiiOp w D (φ : _ → ℝ)) x ek) j := by
      simpa [g_jk, cT, bogovskiiCompTest_coe, Function.comp_def] using heval
    rw [h1, fderiv_bogovskiiOp_apply hD hw_smooth φ.contDiff x ek]; rfl
  have hterm1 := eLpNorm_bogovskiiOp_fderiv_two_le hD hw_smooth hw_comp φ.contDiff
    φ.hasCompactSupport ek j
  rw [hek_norm, mul_one] at hterm1
  have hdw_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ w y ek) :=
    (ContinuousLinearMap.apply ℝ ℝ ek).contDiff.comp (hw_smooth.fderiv_right (by simp))
  have hdw_supp : HasCompactSupport (fun y ↦ fderiv ℝ w y ek) :=
    hasCompactSupport_fderiv_apply hw_comp ek
  have hterm2 := eLpNorm_bogovskiiOp_two_le hD hdw_smooth hdw_supp φ.contDiff.continuous
    φ.hasCompactSupport j
  have htri : eLpNorm g_jk 2 volume ≤
      ENNReal.ofReal C_grad * eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume := by
    rw [hg_split]
    calc eLpNorm _ 2 volume
        ≤ eLpNorm (fun x ↦ bogovskiiOp w D (fun y ↦ fderiv ℝ (φ : _ → ℝ) y ek) x j)
            2 volume +
          eLpNorm (fun x ↦ bogovskiiOp (fun y ↦ fderiv ℝ w y ek) D (φ : _ → ℝ) x j)
            2 volume := eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal ((28 * π + 36 * π * Real.sqrt 2) * D ^ 3 *
            ∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (w y : ℂ)) ξ‖ * (1 + 2 * π * D * ‖ξ‖)) *
            eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume +
          ENNReal.ofReal (16 * π * D ^ 4 *
            ∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (fderiv ℝ w y ek : ℂ)) ξ‖) *
            eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume :=
        add_le_add hterm1 hterm2
      _ = ENNReal.ofReal C_grad * eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume := by
        rw [← add_mul, ← ENNReal.ofReal_add
          (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
          (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_L2_ne_top) htri
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_grad_nn] at htr

private def mkH10VecFromComp {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (Bcomp : Fin 3 → l2ZeroMeanSubmodule Ω →L[ℝ] W1p volume Ω 2)
    (hBmem : ∀ j (f : l2ZeroMeanSubmodule Ω), Bcomp j f ∈ w1p0Submodule volume Ω 2) :
    l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω where
  toFun f := WithLp.toLp 2 (fun j : Fin 3 ↦ (⟨Bcomp j f, hBmem j f⟩ : W1p0 volume Ω 2))
  map_add' f g := PiLp.ext fun j ↦ Subtype.ext ((Bcomp j).map_add f g)
  map_smul' c f := PiLp.ext fun j ↦ Subtype.ext ((Bcomp j).map_smul c f)
  cont := by
    have hcont : Continuous (fun f : l2ZeroMeanSubmodule Ω ↦
        WithLp.toLp 2 (fun j : Fin 3 ↦ Bcomp j f)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ W1p volume Ω 2)).comp
        (continuous_pi fun j ↦ (Bcomp j).continuous)
    have hiso : Isometry (sobolevH10VecInclL (Ω := Ω)) := Isometry.of_dist_eq fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_sobolevH10VecInclL]
    have hcomp : (⇑(sobolevH10VecInclL (Ω := Ω)) ∘ fun f : l2ZeroMeanSubmodule Ω ↦
        WithLp.toLp 2 (fun j : Fin 3 ↦ (⟨Bcomp j f, hBmem j f⟩ : W1p0 volume Ω 2))) =
        fun f ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ Bcomp j f) := by
      funext f
      exact PiLp.ext fun j ↦ sobolevH10VecInclL_apply _ j
    exact hiso.comp_continuous_iff.mp (hcomp.symm ▸ hcont)

private lemma mkH10VecFromComp_apply {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (Bcomp : Fin 3 → l2ZeroMeanSubmodule Ω →L[ℝ] W1p volume Ω 2)
    (hBmem : ∀ j (f : l2ZeroMeanSubmodule Ω), Bcomp j f ∈ w1p0Submodule volume Ω 2)
    (f : l2ZeroMeanSubmodule Ω) (j : Fin 3) :
    ((mkH10VecFromComp Bcomp hBmem f j : W1p0 volume Ω 2) : W1p volume Ω 2) = Bcomp j f :=
  rfl

private def bogovskiiTestCompMap {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (j : Fin 3) :
    LinearMap.ker (testFunctionIntL Ω) →ₗ[ℝ] W1p volume Ω 2 :=
  have hD : 0 < 2 * R₁ := by
    have hr₀ := (isStarShapedBall_iff.mp hU).2.1
    have hlt := (isStarShapedBall_iff.mp hU).2.2.1
    linarith
  { toFun := fun φ ↦
      W1p.ofTestFunctionₗ volume Ω 2 (bogovskiiCompTest hU hw_smooth hw_closedBall j φ.1)
    map_add' := fun φ ψ ↦ by
      have hcomp : bogovskiiCompTest hU hw_smooth hw_closedBall j ((φ + ψ).1) =
          bogovskiiCompTest hU hw_smooth hw_closedBall j φ.1 +
            bogovskiiCompTest hU hw_smooth hw_closedBall j ψ.1 := by
        ext x
        have hadd := bogovskiiOp_add hD hw_smooth.continuous φ.1.contDiff.continuous
          ψ.1.contDiff.continuous x
        simpa [Submodule.coe_add, bogovskiiCompTest_coe, FunLike.coe_add] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hadd
      rw [hcomp, map_add]
    map_smul' := fun c φ ↦ by
      have hcomp : bogovskiiCompTest hU hw_smooth hw_closedBall j ((c • φ).1) =
          c • bogovskiiCompTest hU hw_smooth hw_closedBall j φ.1 := by
        ext x
        have hsm := bogovskiiOp_smul w (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) (2 * R₁) c x
        simpa [Submodule.coe_smul, bogovskiiCompTest_coe, FunLike.coe_smul] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hsm
      rw [hcomp, map_smul]; rfl }

private lemma bogovskiiTestCompMap_apply {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (j : Fin 3) (φ : LinearMap.ker (testFunctionIntL Ω)) :
    bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ =
      W1p.ofTestFunctionₗ volume Ω 2 (bogovskiiCompTest hU hw_smooth hw_closedBall j φ.1) :=
  rfl

private lemma bogovskiiTestCompMap_div_eq {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_comp : HasCompactSupport w)
    (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (hw_int : ∫ z : EuclideanSpace ℝ (Fin 3), w z = 1)
    (φ : LinearMap.ker (testFunctionIntL Ω)) :
    ∑ j : Fin 3, w1pPartialDerivL j (bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ) =
      testFunctionLp (mu := volume) (Omega := Ω) 2 φ.1 := by
  have hr₀ : 0 < r₀ := (isStarShapedBall_iff.mp hU).2.1
  have hlt : r₀ < R₁ := (isStarShapedBall_iff.mp hU).2.2.1
  have hin : ball x₀ r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    (isStarShapedBall_iff.mp hU).2.2.2.1
  have hout : (Ω : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball x₀ R₁ :=
    (isStarShapedBall_iff.mp hU).2.2.2.2.1
  have hR₁ : 0 < R₁ := hr₀.trans hlt
  have hw_sub_R₁ : tsupport w ⊆ ball x₀ R₁ :=
    hw_closedBall.trans (((closedBall_subset_ball (by linarith)).trans hin).trans hout)
  apply Lp.ext
  filter_upwards [lp_coeFn_finset_sum Finset.univ (fun j : Fin 3 ↦
      w1pPartialDerivL j (bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ)),
    ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae j
      (W1p.ofTestFunctionₗ volume Ω 2 (bogovskiiCompTest hU hw_smooth hw_closedBall j φ.1)),
    ae_all_iff.mpr fun j : Fin 3 ↦ gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
      (bogovskiiCompTest hU hw_smooth hw_closedBall j φ.1),
    testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ.1] with x hsum hpart hgrad hval
  rw [hsum, hval]
  have hterm : ∀ j : Fin 3,
      (w1pPartialDerivL j (bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x =
        fderiv ℝ (fun y ↦ bogovskiiOp w (2 * R₁) (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) y j) x
          (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    rw [bogovskiiTestCompMap_apply, hpart j, W1p.gradient_ofTestFunctionₗ, hgrad j,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), gradient,
      LinearIsometryEquiv.apply_symm_apply, bogovskiiCompTest_coe]
  simp_rw [hterm]
  have hdiv := div_bogovskiiOp_eq hR₁ hw_smooth hw_comp hw_sub_R₁ hw_int
    φ.1.contDiff φ.1.hasCompactSupport (φ.1.tsupport_subset.trans hout) x
  have hφ_zero : ∫ y : EuclideanSpace ℝ (Fin 3), (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 := φ.2
  rw [hφ_zero, zero_mul, sub_zero] at hdiv
  exact hdiv

private lemma norm_bogovskiiTestCompMap_le {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_comp : HasCompactSupport w)
    (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2)) (j : Fin 3) :
    ∃ C : ℝ, ∀ φ : LinearMap.ker (testFunctionIntL Ω),
      ‖bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ‖ ≤
        C * ‖zeroMeanTestInclL hΩ_bdd φ‖ := by
  have hr₀ : 0 < r₀ := (isStarShapedBall_iff.mp hU).2.1
  have hlt : r₀ < R₁ := (isStarShapedBall_iff.mp hU).2.2.1
  set D : ℝ := 2 * R₁
  have hD : 0 < D := by linarith
  set C_val : ℝ := 16 * π * D ^ 4 * ∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (w y : ℂ)) ξ‖
  set C_grad : Fin 3 → ℝ := fun k ↦
    (28 * π + 36 * π * Real.sqrt 2) * D ^ 3 *
      (∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (w y : ℂ)) ξ‖ * (1 + 2 * π * D * ‖ξ‖)) +
    16 * π * D ^ 4 *
      (∫ ξ : Euclid3, ‖𝓕 (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single k (1 : ℝ)) : ℂ)) ξ‖)
  set C_tot : ℝ := Real.sqrt (C_val ^ 2 + ∑ k : Fin 3, (C_grad k) ^ 2)
  have hC_val_nn : 0 ≤ C_val := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨C_tot, fun φ ↦ ?_⟩
  set uj : W1p volume Ω 2 := bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ
  set nφ : ℝ := (eLpNorm (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume).toReal
  have hnorm_e : ‖zeroMeanTestInclL hΩ_bdd φ‖ = nφ := by
    rw [← Submodule.norm_coe, coe_zeroMeanTestInclL, norm_testFunctionLp_eq_eLpNorm]
  have hφ_L2_ne_top : eLpNorm (φ.1 : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume ≠ ⊤ :=
    (φ.1.contDiff.continuous.memLp_of_hasCompactSupport φ.1.hasCompactSupport).eLpNorm_ne_top
  have hval : ‖W1p.value uj‖ ≤ C_val * nφ := by
    rw [show uj = bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ from rfl,
      bogovskiiTestCompMap_apply, W1p.value_ofTestFunctionₗ, norm_testFunctionLp_eq_eLpNorm]
    have hle := eLpNorm_bogovskiiOp_two_le hD hw_smooth hw_comp φ.1.contDiff.continuous
      φ.1.hasCompactSupport j
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_L2_ne_top) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_val_nn] at htr
  have hgrad : ‖W1p.gradient uj‖ ^ 2 ≤ (∑ k : Fin 3, (C_grad k) ^ 2) * nφ ^ 2 := by
    rw [← sum_norm_sq_w1pPartialDerivL_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := bogovskiiCompTest_partial_norm_le hU hw_smooth hw_comp hw_closedBall j k φ.1
    rw [show uj = bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ from rfl,
      bogovskiiTestCompMap_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (mul_pow _ _ 2)
  rw [hnorm_e]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow,
    Real.sq_sqrt (by positivity), add_mul]
  exact add_le_add
    ((pow_le_pow_left₀ (norm_nonneg _) hval 2).trans_eq (mul_pow _ _ 2)) hgrad

private lemma mem_closure_range_coe_zeroMeanTest {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (hdense : DenseRange (zeroMeanTestInclL hΩ_bdd))
    (u : l2ZeroMeanSubmodule Ω) :
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) ∈
      closure (Set.range fun φ : LinearMap.ker (testFunctionIntL Ω) ↦
        (zeroMeanTestInclL hΩ_bdd φ :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))) := by
  have h1 : (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) ∈
      closure ((Subtype.val : l2ZeroMeanSubmodule Ω →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) ''
        Set.range (zeroMeanTestInclL hΩ_bdd)) :=
    image_closure_subset_closure_image continuous_subtype_val ⟨u, hdense u, rfl⟩
  rwa [← Set.range_comp] at h1

private lemma exists_clm_extend_dense {D E F : Type*}
    [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : D →ₗ[ℝ] E) (f : D →ₗ[ℝ] F) (hdense : DenseRange e)
    (hnorm : ∃ C, ∀ d, ‖f d‖ ≤ C * ‖e d‖)
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) (hmem : ∀ d, f d ∈ S) :
    ∃ B : E →L[ℝ] F, (∀ d, B (e d) = f d) ∧ (∀ u, B u ∈ S) := by
  obtain ⟨C₀, hC₀⟩ := hnorm
  set C : ℝ := max C₀ 0
  have hbound : ∀ d, ‖f d‖ ≤ C * ‖e d‖ := fun d ↦
    (hC₀ d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlip : ∀ d₁ d₂, ‖f d₁ - f d₂‖ ≤ C * ‖e d₁ - e d₂‖ := fun d₁ d₂ ↦ by
    rw [← map_sub, ← map_sub]
    exact hbound (d₁ - d₂)
  have hlim_ex : ∀ u : E, ∃ y : F, ∃ seq : ℕ → D,
      Tendsto (fun n ↦ e (seq n)) atTop (𝓝 u) ∧ Tendsto (fun n ↦ f (seq n)) atTop (𝓝 y) := by
    intro u
    have hu_cl := Metric.mem_closure_range_iff.mp (hdense u)
    choose seq hseq using fun n : ℕ ↦ hu_cl (1 / ((n : ℝ) + 1)) (by positivity)
    have he_tend : Tendsto (fun n ↦ e (seq n)) atTop (𝓝 u) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_comm]
        have hle_N : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hn) le_rfl
        have hpos_N : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        exact lt_trans (hseq n) ((one_div_le_one_div_of_le hpos_N hle_N).trans_lt hN)
    have hf_cauchy : CauchySeq (fun n ↦ f (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hC1_pos : (0 : ℝ) < C + 1 := by
        have : 0 ≤ C := le_max_right _ _
        linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp he_tend.cauchySeq (ε / (C + 1))
        (div_pos hε hC1_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd
      calc ‖f (seq m) - f (seq n)‖ ≤ C * ‖e (seq m) - e (seq n)‖ := hlip _ _
        _ ≤ (C + 1) * ‖e (seq m) - e (seq n)‖ := by gcongr; linarith
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hd hC1_pos
        _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hf_cauchy
    exact ⟨y, seq, he_tend, hy⟩
  choose g seq hseq_e hseq_f using hlim_ex
  have hlim_unique : ∀ (u : E) (s : ℕ → D) (y : F),
      Tendsto (fun n ↦ e (s n)) atTop (𝓝 u) →
      Tendsto (fun n ↦ f (s n)) atTop (𝓝 y) → y = g u := fun u s y hs_e hs_f ↦ by
    have hdiff_e : Tendsto (fun n ↦ ‖e (s n) - e (seq u n)‖) atTop (𝓝 0) := by
      simpa using (hs_e.sub (hseq_e u)).norm
    have hdiff_f : Tendsto (fun n ↦ ‖f (s n) - f (seq u n)‖) atTop (𝓝 ‖y - g u‖) :=
      (hs_f.sub (hseq_f u)).norm
    have hle : ‖y - g u‖ ≤ C * 0 :=
      le_of_tendsto_of_tendsto hdiff_f (hdiff_e.const_mul C)
        (Eventually.of_forall fun n ↦ hlip (s n) (seq u n))
    rw [mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hadd : ∀ u v, g (u + v) = g u + g v := fun u v ↦
    (hlim_unique (u + v) (fun n ↦ seq u n + seq v n) (g u + g v)
      (by simpa only [map_add] using (hseq_e u).add (hseq_e v))
      (by simpa only [map_add] using (hseq_f u).add (hseq_f v))).symm
  have hsmul : ∀ (c : ℝ) u, g (c • u) = c • g u := fun c u ↦
    (hlim_unique (c • u) (fun n ↦ c • seq u n) (c • g u)
      (by simpa only [map_smul] using (hseq_e u).const_smul c)
      (by simpa only [map_smul] using (hseq_f u).const_smul c)).symm
  have hnorm_g : ∀ u, ‖g u‖ ≤ C * ‖u‖ := fun u ↦
    le_of_tendsto_of_tendsto (hseq_f u).norm ((hseq_e u).norm.const_mul C)
      (Eventually.of_forall fun n ↦ hbound (seq u n))
  let B : E →L[ℝ] F :=
    LinearMap.mkContinuous { toFun := g, map_add' := hadd, map_smul' := hsmul } C hnorm_g
  refine ⟨B, fun d ↦ ?_, fun u ↦ ?_⟩
  · exact (hlim_unique (e d) (fun _ ↦ d) (f d) tendsto_const_nhds tendsto_const_nhds).symm
  · exact hS.mem_of_tendsto (hseq_f u) (Eventually.of_forall fun n ↦ hmem (seq u n))

private lemma bogovskii_div_eq_of_dense {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (hdense : DenseRange (zeroMeanTestInclL hΩ_bdd))
    (T : Fin 3 → l2ZeroMeanSubmodule Ω →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
    (hdiv_test : ∀ φ : LinearMap.ker (testFunctionIntL Ω),
      ∑ j : Fin 3, T j (zeroMeanTestInclL hΩ_bdd φ) =
        (zeroMeanTestInclL hΩ_bdd φ :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))
    (f : l2ZeroMeanSubmodule Ω) :
    ∑ j : Fin 3, T j f =
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) := by
  set M : ℝ := (∑ j : Fin 3, ‖T j‖) + 1
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ j : Fin 3, ‖T j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    linarith
  have hnorm_zero :
      ‖(∑ j : Fin 3, T j f) -
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hf_cl := Metric.mem_closure_range_iff.mp
      (mem_closure_range_coe_zeroMeanTest hΩ_bdd hdense f) (ε / M) (div_pos hε hM_pos)
    obtain ⟨φ, hφ⟩ := hf_cl
    rw [dist_eq_norm] at hφ
    let eφ := zeroMeanTestInclL hΩ_bdd φ
    have hrewrite :
        (∑ j : Fin 3, T j f) -
          (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
        (∑ j : Fin 3, T j (f - eφ)) +
          ((eφ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) -
            (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))) := by
      have hsub : ∑ j : Fin 3, T j (f - eφ) =
          (∑ j : Fin 3, T j f) -
            (eφ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) := by
        simp_rw [(T _).map_sub, Finset.sum_sub_distrib]
        congr 1
        exact hdiv_test φ
      rw [hsub]
      abel
    rw [hrewrite]
    have h1 : ‖∑ j : Fin 3, T j (f - eφ)‖ ≤ (∑ j : Fin 3, ‖T j‖) * ‖f - eφ‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (T j).le_opNorm (f - eφ))
    have h2 : ‖(eφ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) -
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ = ‖f - eφ‖ := by
      rw [norm_sub_rev]
      rfl
    have hφ' : ‖f - eφ‖ < ε / M := hφ
    calc ‖(∑ j : Fin 3, T j (f - eφ)) +
            ((eφ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) -
              (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))))‖
        ≤ ‖∑ j : Fin 3, T j (f - eφ)‖ +
            ‖(eφ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) -
              (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))‖ :=
          norm_add_le _ _
      _ ≤ (∑ j : Fin 3, ‖T j‖) * ‖f - eφ‖ + ‖f - eφ‖ := add_le_add h1 (le_of_eq h2)
      _ = M * ‖f - eφ‖ := by simp only [M]; ring
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hφ'.le hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)

private lemma exists_bogovskii_starShaped_comp {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_comp : HasCompactSupport w)
    (hw_closedBall : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (hdense : DenseRange (zeroMeanTestInclL hΩ_bdd)) (j : Fin 3) :
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] W1p volume Ω 2,
      (∀ φ, B (zeroMeanTestInclL hΩ_bdd φ) =
        bogovskiiTestCompMap hU hw_smooth hw_closedBall j φ) ∧
      (∀ f, B f ∈ w1p0Submodule volume Ω 2) :=
  exists_clm_extend_dense (zeroMeanTestInclL hΩ_bdd)
    (bogovskiiTestCompMap hU hw_smooth hw_closedBall j) hdense
    (norm_bogovskiiTestCompMap_le hU hΩ_bdd hw_smooth hw_comp hw_closedBall j)
    (w1p0Submodule volume Ω 2).isClosed
    (fun _ ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule _)

private lemma exists_bogovskii_starShaped_opens {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set (EuclideanSpace ℝ (Fin 3))) x₀ r₀ R₁) :
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      ∀ f : l2ZeroMeanSubmodule Ω,
        sobolevDivH10L (B f) =
          (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) := by
  have hr₀ : 0 < r₀ := (isStarShapedBall_iff.mp hU).2.1
  have hin : ball x₀ r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    (isStarShapedBall_iff.mp hU).2.2.2.1
  have hout : (Ω : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ball x₀ R₁ :=
    (isStarShapedBall_iff.mp hU).2.2.2.2.1
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    isBounded_ball.subset hout
  obtain ⟨w, hw⟩ := exists_normed_weight_in_innerBall hr₀
  have hw_sub_U : tsupport w ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    hw.2.2.1.trans ((closedBall_subset_ball (by linarith)).trans hin)
  let w_test : 𝓓(Ω, ℝ) := ⟨w, hw.1, hw.2.1, hw_sub_U⟩
  have hdense : DenseRange (zeroMeanTestInclL hΩ_bdd) :=
    denseRange_zeroMean_testFunctions hΩ_bdd w_test hw.2.2.2
  choose Bcomp hBcomp_eq hBmem using fun j : Fin 3 ↦
    exists_bogovskii_starShaped_comp hU hΩ_bdd hw.1 hw.2.1 hw.2.2.1 hdense j
  let T : Fin 3 → l2ZeroMeanSubmodule Ω →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    fun j ↦ (w1pPartialDerivL (Ω := Ω) j).comp (Bcomp j)
  have hdiv_test : ∀ φ : LinearMap.ker (testFunctionIntL Ω),
      ∑ j : Fin 3, T j (zeroMeanTestInclL hΩ_bdd φ) =
        (zeroMeanTestInclL hΩ_bdd φ :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) := fun φ ↦ by
    simp_rw [T, ContinuousLinearMap.comp_apply, hBcomp_eq, coe_zeroMeanTestInclL]
    exact bogovskiiTestCompMap_div_eq hU hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 φ
  refine ⟨mkH10VecFromComp Bcomp hBmem, fun f ↦ ?_⟩
  rw [sobolevDivH10L_apply, sobolevDivL_apply]
  simp_rw [sobolevH10VecInclL_apply, mkH10VecFromComp_apply]
  simpa only [T, ContinuousLinearMap.comp_apply] using
    bogovskii_div_eq_of_dense hΩ_bdd hdense T hdiv_test f

/-- **Star-shaped Bogovskii right inverse theorem**: for every open set `U ⊆ ℝ³` star-shaped with
respect to an inner ball `B(x₀, r₀) ⊆ U ⊆ B(x₀, R₁)`, there exists a bounded linear operator
`B : L²₀(U) →L[ℝ] H¹₀(U; ℝ³)` satisfying `div (B f) = f` for all `f ∈ L²₀(U)`. -/
theorem exists_bogovskii_starShaped {U : Set Euclid3} {x₀ : Euclid3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall U x₀ r₀ R₁) :
    let Ω : Opens Euclid3 := ⟨U, (isStarShapedBall_iff.mp hU).1⟩
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      ∀ f : l2ZeroMeanSubmodule Ω, sobolevDivH10L (B f) = (f : Lp ℝ 2 (volume.restrict U)) :=
  exists_bogovskii_starShaped_opens (Ω := ⟨U, (isStarShapedBall_iff.mp hU).1⟩) hU

end StarShapedRightInverse

end TauCeti.PDE
