/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus
public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Factorization
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Hilbert-Space Doléans–Dade Wick Exponential and Walsh Integral Identity

Develops the $L^2(\mu)$ white-noise Wick exponential $\mathcal{E}_\lambda(\psi) =
\exp\bigl(\lambda W(\psi) - \frac{\lambda^2}{2}\|\psi\|_{L^2}^2\bigr)$, its Gaussian inner-product
covariance $\langle \mathcal{E}_\lambda(\psi_1), \mathcal{E}_\lambda(\psi_2)\rangle_{L^2(\mu)} =
\exp(\lambda^2 \langle \psi_1, \psi_2\rangle)$, space-time $L^2$ tensor products with
rectangle-inner-product extensionality, time-slice truncations, and the Hilbert-space Doléans–Dade
Itô–Walsh stochastic integral representation
$$\mathcal{E}_\lambda(\psi) - 1 = \lambda \int_{(0, t] \times \mathbb{R}}
  \psi(s, y)\,\mathcal{E}_\lambda(\psi \mathbf{1}_{r \le s})\,W(\mathrm{d}s, \mathrm{d}y)$$
on arbitrary causal space-time white-noise spaces `IsLineWalshIntegralFor μ ℱ T W J`.

## Main declarations

* `ProbabilityTheory.SheCore.whiteNoiseWickExpLp`,
  `ProbabilityTheory.SheCore.whiteNoiseWickExpLp_def`,
  `ProbabilityTheory.SheCore.whiteNoiseWickExpLp_coeFn_ae`,
  `ProbabilityTheory.SheCore.whiteNoiseWickExpLp_ae_eq`,
  `ProbabilityTheory.SheCore.whiteNoiseWickExpLp_nonneg_ae`,
  `ProbabilityTheory.SheCore.whiteNoiseWickExpLp_zero`,
  `ProbabilityTheory.SheCore.inner_whiteNoiseWickExpLp`,
  `ProbabilityTheory.SheCore.norm_sq_whiteNoiseWickExpLp`,
  `ProbabilityTheory.SheCore.norm_whiteNoiseWickExpLp`,
  `ProbabilityTheory.SheCore.norm_sub_sq_whiteNoiseWickExpLp`,
  `ProbabilityTheory.SheCore.continuous_whiteNoiseWickExpLp`.
* `ProbabilityTheory.SheCore.spaceTimeTensorLp`,
  `ProbabilityTheory.SheCore.spaceTimeTensorLp_def`,
  `ProbabilityTheory.SheCore.spaceTimeTensorLp_ae_eq`,
  `ProbabilityTheory.SheCore.inner_spaceTimeTensorLp`,
  `ProbabilityTheory.SheCore.ext_of_inner_spaceTimeTensorLp`.
* `ProbabilityTheory.SheCore.timeSliceLp`,
  `ProbabilityTheory.SheCore.timeSliceLp_def`,
  `ProbabilityTheory.SheCore.timeSliceLp_ae_eq`,
  `ProbabilityTheory.SheCore.timeSliceLp_of_nonpos`,
  `ProbabilityTheory.SheCore.norm_sq_timeSliceLp_sub`.
* `ProbabilityTheory.SheCore.exists_doleansDade_predictable`,
  `ProbabilityTheory.SheCore.exists_doleansDade_predictable_nontrivial`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory.SheCore

section PrivateHelpers

private lemma norm_sq_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp_eq_integral_sq (Lp.memLp u)

private lemma coeFn_finset_sum_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℝ 2 ν) :
    ((∑ i ∈ s, f i : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 ν).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma whiteNoise_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp φ₁ 2 posHalfLineSpaceTimeMeasure)
    (hae : φ₁ =ᵐ[posHalfLineSpaceTimeMeasure] φ₂) : W φ₁ =ᵐ[μ] W φ₂ := by
  have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have h₂ := h₁.ae_eq hae
  have hsq : ∫ ω, W (φ₁ - φ₂) ω ^ 2 ∂μ = 0 := by
    simpa only [sq] using (hW.integral_mul_eq _ _ (h₁.sub h₂) (h₁.sub h₂)).trans
      ((integral_congr_ae (hae.mono fun _ hz ↦ by simp [hz])).trans (integral_zero _ _))
  filter_upwards [whiteNoise_map_sub hW h₁ h₂, (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ sq_nonneg _) (hW.memLp_two _).integrable_sq).mp hsq] with ω h1 h2
  exact sub_eq_zero.mp (h1.symm.trans (sq_eq_zero_iff.mp h2))

private lemma integrable_exp_mul_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * W φ ω)) μ := by
  have hlaw := IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal hW hφ
  exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp
    (hlaw.map_eq ▸ integrable_exp_mul_gaussianReal c)

private lemma integral_exp_mul_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) (c : ℝ) :
    ∫ ω, Real.exp (c * W φ ω) ∂μ =
      Real.exp (c ^ 2 / 2 * ∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure) := by
  have hmgf := mgf_gaussianReal (IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal hW hφ) c
  change ∫ ω, Real.exp (c * W φ ω) ∂μ = _ at hmgf
  rw [hmgf, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]; congr 1; ring

end PrivateHelpers

/-! ### White-Noise Wick Exponential in `Lp ℝ 2 μ` -/

section WhiteNoiseWickExp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Square-integrability of the white-noise Wick exponential
$\omega \mapsto \exp(\lambda W(\psi)(\omega) - \frac{1}{2}\lambda^2 \|\psi\|_{L^2}^2)$. -/
theorem memLp_whiteNoiseWickExp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    MemLp (fun ω ↦ Real.exp (lam * W (ψ : ℝ × ℝ → ℝ) ω - lam ^ 2 / 2 * ‖ψ‖ ^ 2)) 2 μ := by
  have hW_aem : AEMeasurable (W (ψ : ℝ × ℝ → ℝ)) μ :=
    (IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal hW (Lp.memLp ψ)).aemeasurable
  have hasm : AEStronglyMeasurable
      (fun ω ↦ Real.exp (lam * W (ψ : ℝ × ℝ → ℝ) ω - lam ^ 2 / 2 * ‖ψ‖ ^ 2)) μ :=
    (((aemeasurable_const.mul hW_aem).sub aemeasurable_const).exp).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hasm).mpr
    (((integrable_exp_mul_whiteNoise hW (Lp.memLp ψ) (2 * lam)).const_mul
      (Real.exp (-lam ^ 2 * ‖ψ‖ ^ 2))).congr (.of_forall fun ω ↦ ?_))
  dsimp only; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring

/-- White-noise Doléans–Dade Wick exponential in $L^2(\mu)$ associated to `ψ ∈ L²((0, ∞) × ℝ)`:
$\mathcal{E}_\lambda(\psi) = \exp(\lambda W(\psi) - \frac{1}{2}\lambda^2 \|\psi\|^2)$. -/
noncomputable def whiteNoiseWickExpLp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ)
    (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) : Lp ℝ 2 μ :=
  (memLp_whiteNoiseWickExp hW lam ψ).toLp
    (fun ω ↦ Real.exp (lam * W (ψ : ℝ × ℝ → ℝ) ω - lam ^ 2 / 2 * ‖ψ‖ ^ 2))

/-- Definitional formula for `whiteNoiseWickExpLp`. -/
lemma whiteNoiseWickExpLp_def {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    whiteNoiseWickExpLp hW lam ψ =
      (memLp_whiteNoiseWickExp hW lam ψ).toLp
        (fun ω ↦ Real.exp (lam * W (ψ : ℝ × ℝ → ℝ) ω - lam ^ 2 / 2 * ‖ψ‖ ^ 2)) := rfl

/-- Almost-everywhere evaluation of `whiteNoiseWickExpLp` on an `Lp` element. -/
theorem whiteNoiseWickExpLp_coeFn_ae {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    (whiteNoiseWickExpLp hW lam ψ : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Real.exp (lam * W (ψ : ℝ × ℝ → ℝ) ω - lam ^ 2 / 2 * ‖ψ‖ ^ 2) :=
  (memLp_whiteNoiseWickExp hW lam ψ).coeFn_toLp

/-- Almost-everywhere evaluation of `whiteNoiseWickExpLp` on `hφ.toLp φ`. -/
theorem whiteNoiseWickExpLp_ae_eq {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) :
    (whiteNoiseWickExpLp hW lam (hφ.toLp φ) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Real.exp (lam * W φ ω - lam ^ 2 / 2 * ∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure) := by
  filter_upwards [whiteNoiseWickExpLp_coeFn_ae hW lam (hφ.toLp φ),
    whiteNoise_congr_ae hW (Lp.memLp (hφ.toLp φ)) hφ.coeFn_toLp] with ω h1 h2
  rw [h1, h2, norm_sq_toLp_eq_integral_sq hφ]

/-- Almost-everywhere nonnegativity of `whiteNoiseWickExpLp`. -/
theorem whiteNoiseWickExpLp_nonneg_ae {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    0 ≤ᵐ[μ] (whiteNoiseWickExpLp hW lam ψ : Ω → ℝ) :=
  (whiteNoiseWickExpLp_coeFn_ae hW lam ψ).mono fun _ hω ↦ hω ▸ (Real.exp_pos _).le

/-- Normalization at `ψ = 0`: `whiteNoiseWickExpLp hW lam 0 = 1` in $L^2(\mu)$. -/
@[simp] theorem whiteNoiseWickExpLp_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) :
    whiteNoiseWickExpLp hW lam 0 = (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) := by
  rw [Lp.ext_iff]
  filter_upwards [whiteNoiseWickExpLp_coeFn_ae hW lam 0, (memLp_const (1 : ℝ)).coeFn_toLp,
    whiteNoise_congr_ae hW (Lp.memLp (0 : Lp ℝ 2 posHalfLineSpaceTimeMeasure))
      (Lp.coeFn_zero ℝ 2 posHalfLineSpaceTimeMeasure), hW.map_zero] with ω h1 h2 h3 h4
  rw [h1, h2, h3.trans h4]; simp

/-- Exact $L^2(\mu)$ inner product of two white-noise Wick exponentials:
$\langle \mathcal{E}_\lambda(\psi_1), \mathcal{E}_\lambda(\psi_2)\rangle_{L^2(\mu)} =
\exp(\lambda^2 \langle \psi_1, \psi_2\rangle)$. -/
theorem inner_whiteNoiseWickExpLp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ)
    (ψ₁ ψ₂ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ⟪whiteNoiseWickExpLp hW lam ψ₁, whiteNoiseWickExpLp hW lam ψ₂⟫ =
      Real.exp (lam ^ 2 * ⟪ψ₁, ψ₂⟫) := by
  have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let f₁ : ℝ × ℝ → ℝ := ψ₁; let f₂ : ℝ × ℝ → ℝ := ψ₂
  have hint_eq : ⟪whiteNoiseWickExpLp hW lam ψ₁, whiteNoiseWickExpLp hW lam ψ₂⟫ =
      Real.exp (-lam ^ 2 / 2 * (‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2)) *
        ∫ ω, Real.exp (lam * W (f₁ + f₂) ω) ∂μ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [whiteNoiseWickExpLp_coeFn_ae hW lam ψ₁,
      whiteNoiseWickExpLp_coeFn_ae hW lam ψ₂,
      hW.map_add f₁ f₂ (Lp.memLp ψ₁) (Lp.memLp ψ₂)] with ω h1 h2 hadd
    rw [RCLike.inner_apply, conj_trivial, h1, h2, hadd, Pi.add_apply, ← Real.exp_add,
      ← Real.exp_add]; congr 1; ring
  have hnorm_add : ∫ z, (f₁ + f₂) z ^ 2 ∂posHalfLineSpaceTimeMeasure = ‖ψ₁ + ψ₂‖ ^ 2 := by
    rw [norm_sq_Lp (ψ₁ + ψ₂)]
    exact integral_congr_ae ((Lp.coeFn_add ψ₁ ψ₂).symm.mono fun z hz ↦ by simp [f₁, f₂, hz])
  rw [hint_eq, integral_exp_mul_whiteNoise hW ((Lp.memLp ψ₁).add (Lp.memLp ψ₂)) lam, hnorm_add,
    ← Real.exp_add, norm_add_sq_real ψ₁ ψ₂]; congr 1; ring

/-- Squared $L^2(\mu)$ norm of `whiteNoiseWickExpLp`. -/
theorem norm_sq_whiteNoiseWickExpLp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖whiteNoiseWickExpLp hW lam ψ‖ ^ 2 = Real.exp (lam ^ 2 * ‖ψ‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_whiteNoiseWickExpLp, real_inner_self_eq_norm_sq]

/-- $L^2(\mu)$ norm of `whiteNoiseWickExpLp`. -/
theorem norm_whiteNoiseWickExpLp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖whiteNoiseWickExpLp hW lam ψ‖ = Real.exp (lam ^ 2 / 2 * ‖ψ‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_whiteNoiseWickExpLp, ← Real.exp_half]; congr 1; ring

/-- Squared $L^2(\mu)$ distance between two white-noise Wick exponentials. -/
theorem norm_sub_sq_whiteNoiseWickExpLp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ)
    (ψ₁ ψ₂ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖whiteNoiseWickExpLp hW lam ψ₁ - whiteNoiseWickExpLp hW lam ψ₂‖ ^ 2 =
      Real.exp (lam ^ 2 * ‖ψ₁‖ ^ 2) + Real.exp (lam ^ 2 * ‖ψ₂‖ ^ 2) -
        2 * Real.exp (lam ^ 2 * ⟪ψ₁, ψ₂⟫) := by
  rw [norm_sub_sq_real, norm_sq_whiteNoiseWickExpLp, norm_sq_whiteNoiseWickExpLp,
    inner_whiteNoiseWickExpLp]; ring

/-- Continuity of `ψ ↦ whiteNoiseWickExpLp hW lam ψ` from $L^2((0, \infty) \times \mathbb{R})$ into
$L^2(\mu)$. -/
theorem continuous_whiteNoiseWickExpLp {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) : Continuous (whiteNoiseWickExpLp hW lam) := by
  rw [continuous_iff_seqContinuous]
  intro u v huv; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto
      (fun n ↦ ‖whiteNoiseWickExpLp hW lam (u n) - whiteNoiseWickExpLp hW lam v‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [norm_sub_sq_whiteNoiseWickExpLp]
    have h1 : Tendsto (fun n ↦ Real.exp (lam ^ 2 * ‖u n‖ ^ 2)) atTop
        (𝓝 (Real.exp (lam ^ 2 * ‖v‖ ^ 2))) :=
      (Real.continuous_exp.tendsto _).comp
        ((((continuous_norm.pow 2).tendsto v).comp huv).const_mul (lam ^ 2))
    have h2 : Tendsto (fun n ↦ 2 * Real.exp (lam ^ 2 * ⟪u n, v⟫)) atTop
        (𝓝 (2 * Real.exp (lam ^ 2 * ⟪v, v⟫))) :=
      ((Real.continuous_exp.tendsto _).comp
        ((((continuous_id.inner continuous_const).tendsto v).comp huv).const_mul
          (lam ^ 2))).const_mul 2
    have hlim : Tendsto (fun n ↦ Real.exp (lam ^ 2 * ‖u n‖ ^ 2) + Real.exp (lam ^ 2 * ‖v‖ ^ 2) -
        2 * Real.exp (lam ^ 2 * ⟪u n, v⟫)) atTop
        (𝓝 (Real.exp (lam ^ 2 * ‖v‖ ^ 2) + Real.exp (lam ^ 2 * ‖v‖ ^ 2) -
          2 * Real.exp (lam ^ 2 * ⟪v, v⟫))) := (h1.add tendsto_const_nhds).sub h2
    rwa [real_inner_self_eq_norm_sq, show Real.exp (lam ^ 2 * ‖v‖ ^ 2) +
      Real.exp (lam ^ 2 * ‖v‖ ^ 2) - 2 * Real.exp (lam ^ 2 * ‖v‖ ^ 2) = 0 by ring] at hlim
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ by
    dsimp only [Function.comp_apply]; exact Real.sqrt_sq (norm_nonneg _)

end WhiteNoiseWickExp

/-! ### Space-Time Tensor Product and Time-Slice Truncation -/

section SpaceTimeTensorAndSlice

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Space-time tensor product $\varphi \otimes \xi \in L^2(((0, \infty) \times \mathbb{R}) \times
\Omega)$ representing $(z, \omega) \mapsto \varphi(z)\xi(\omega)$. -/
noncomputable def spaceTimeTensorLp {μ : Measure Ω}
    (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ) :
    Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  (memLp_two_prod_mul (Lp.memLp φ) (Lp.memLp ξ)).toLp
    (fun p : (ℝ × ℝ) × Ω ↦ (φ : ℝ × ℝ → ℝ) p.1 * (ξ : Ω → ℝ) p.2)

/-- Definitional formula for `spaceTimeTensorLp`. -/
lemma spaceTimeTensorLp_def {μ : Measure Ω}
    (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ) :
    spaceTimeTensorLp φ ξ =
      (memLp_two_prod_mul (Lp.memLp φ) (Lp.memLp ξ)).toLp
        (fun p : (ℝ × ℝ) × Ω ↦ (φ : ℝ × ℝ → ℝ) p.1 * (ξ : Ω → ℝ) p.2) := rfl

/-- Almost-everywhere evaluation of `spaceTimeTensorLp`. -/
theorem spaceTimeTensorLp_ae_eq {μ : Measure Ω}
    (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ) :
    (spaceTimeTensorLp φ ξ : (ℝ × ℝ) × Ω → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      fun p ↦ (φ : ℝ × ℝ → ℝ) p.1 * (ξ : Ω → ℝ) p.2 :=
  (memLp_two_prod_mul (Lp.memLp φ) (Lp.memLp ξ)).coeFn_toLp

/-- Factorization of the $L^2$ inner product on `spaceTimeTensorLp`. -/
theorem inner_spaceTimeTensorLp {μ : Measure Ω} [SFinite μ]
    (φ₁ φ₂ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ₁ ξ₂ : Lp ℝ 2 μ) :
    ⟪spaceTimeTensorLp φ₁ ξ₁, spaceTimeTensorLp φ₂ ξ₂⟫ = ⟪φ₁, φ₂⟫ * ⟪ξ₁, ξ₂⟫ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [spaceTimeTensorLp_ae_eq φ₁ ξ₁, spaceTimeTensorLp_ae_eq φ₂ ξ₂] with p h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring

/-- Extensionality in $L^2(((0, \infty) \times \mathbb{R}) \times \Omega)$ against rank-one
space-time tensor products `spaceTimeTensorLp φ ξ`. -/
theorem ext_of_inner_spaceTimeTensorLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)}
    (h : ∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
      ⟪U, spaceTimeTensorLp φ ξ⟫ = ⟪V, spaceTimeTensorLp φ ξ⟫) : U = V := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let W : Lp ℝ 2 ν := U - V
  let C_R : Set (Set (ℝ × ℝ)) := {s | ∃ a b c d : ℝ, s = Ioc a b ×ˢ Ioc c d}
  let P_sys : Set (Set ((ℝ × ℝ) × Ω)) := Set.image2 (· ×ˢ ·) C_R {B : Set Ω | MeasurableSet B}
  have hcov : ∀ x y : ℝ, ∃ n : ℕ,
      (x, y) ∈ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    intro x y; obtain ⟨n, hn⟩ := exists_nat_gt (max |x| |y|)
    have hx := abs_lt.mp ((le_max_left _ _).trans_lt hn)
    have hy := abs_lt.mp ((le_max_right _ _).trans_lt hn)
    exact ⟨n, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace ((ℝ × ℝ) × Ω)) =
      MeasurableSpace.generateFrom P_sys := by
    have hR : Real.measurableSpace =
        MeasurableSpace.generateFrom {t : Set ℝ | ∃ c d : ℝ, t = Ioc c d} := by
      rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc ℝ]
      refine le_antisymm (MeasurableSpace.generateFrom_mono fun _ ⟨c, d, _, h⟩ ↦ ⟨c, d, h.symm⟩)
        (MeasurableSpace.generateFrom_le ?_)
      rintro _ ⟨c, d, rfl⟩; by_cases hlt : c < d
      · exact MeasurableSpace.measurableSet_generateFrom ⟨c, d, hlt, rfl⟩
      · rw [Ioc_eq_empty hlt]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    have hcovR : IsCountablySpanning {t : Set ℝ | ∃ c d : ℝ, t = Ioc c d} :=
      ⟨fun n : ℕ ↦ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1), fun _ ↦ ⟨_, _, rfl⟩,
        by ext x; simp only [mem_iUnion, mem_univ, iff_true]
           exact let ⟨n, hn⟩ := hcov x 0; ⟨n, hn.1⟩⟩
    have hC_R : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
        MeasurableSpace.generateFrom C_R := by
      have heq := (generateFrom_eq_prod hR.symm hR.symm hcovR hcovR).symm
      have himg : Set.image2 (· ×ˢ ·) {t : Set ℝ | ∃ c d : ℝ, t = Ioc c d}
          {t : Set ℝ | ∃ c d : ℝ, t = Ioc c d} = C_R := by
        ext s; simp only [Set.mem_image2, Set.mem_ofPred_eq, C_R]
        exact ⟨fun ⟨_, ⟨a, b, h1⟩, _, ⟨c, d, h2⟩, h3⟩ ↦ ⟨a, b, c, d, h3 ▸ h1 ▸ h2 ▸ rfl⟩,
          fun ⟨a, b, c, d, h⟩ ↦ ⟨_, ⟨a, b, rfl⟩, _, ⟨c, d, rfl⟩, h.symm⟩⟩
      rwa [himg] at heq
    have hcov_CR : IsCountablySpanning C_R :=
      ⟨fun n : ℕ ↦ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1),
        fun _ ↦ ⟨_, _, _, _, rfl⟩,
        by ext ⟨x, y⟩; simp only [mem_iUnion, mem_univ, iff_true]; exact hcov x y⟩
    exact (generateFrom_eq_prod hC_R.symm (MeasurableSpace.generateFrom_measurableSet (α := Ω))
      hcov_CR ⟨fun _ : ℕ ↦ univ, fun _ ↦ MeasurableSet.univ, iUnion_const univ⟩).symm
  have hpi : IsPiSystem P_sys := by
    rintro _ ⟨_, ⟨a₁, b₁, c₁, d₁, rfl⟩, B₁, hB₁, rfl⟩
      _ ⟨_, ⟨a₂, b₂, c₂, d₂, rfl⟩, B₂, hB₂, rfl⟩ _
    exact ⟨_, ⟨max a₁ a₂, min b₁ b₂, max c₁ c₂, min d₁ d₂, rfl⟩, B₁ ∩ B₂, hB₁.inter hB₂,
      by rw [prod_inter_prod, prod_inter_prod, Ioc_inter_Ioc, Ioc_inter_Ioc]⟩
  have hcover : IsCountablySpanning P_sys :=
    ⟨fun n : ℕ ↦ (Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1)) ×ˢ univ,
      fun _ ↦ ⟨_, ⟨_, _, _, _, rfl⟩, univ, MeasurableSet.univ, rfl⟩,
      by ext ⟨⟨x, y⟩, ω⟩; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
         exact hcov x y⟩
  have hA_fin : ∀ a b c d : ℝ, posHalfLineSpaceTimeMeasure (Ioc a b ×ˢ Ioc c d) < ∞ :=
    fun _ _ _ _ ↦ by
      rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod]
      exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hW_int : ∀ s ∈ P_sys, IntegrableOn (W : (ℝ × ℝ) × Ω → ℝ) s ν := by
    rintro _ ⟨_, ⟨a, b, c, d, rfl⟩, B, _, rfl⟩
    exact integrableOn_Lp_of_measure_ne_top W (by norm_num)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (hA_fin a b c d).ne (measure_ne_top μ B))
  have hW_zero : ∀ s ∈ P_sys, ∫ p in s, (W : (ℝ × ℝ) × Ω → ℝ) p ∂ν = 0 := by
    rintro _ ⟨_, ⟨a, b, c, d, rfl⟩, B, hB, rfl⟩
    let φ :=
      indicatorConstLp 2 (measurableSet_Ioc.prod measurableSet_Ioc) (hA_fin a b c d).ne (1 : ℝ)
    let ξ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ)
    have hinner : ⟪W, spaceTimeTensorLp φ ξ⟫ = 0 := by rw [inner_sub_left, h φ ξ, sub_self]
    rw [L2.inner_def] at hinner
    have hae : (fun p : (ℝ × ℝ) × Ω ↦ inner ℝ ((W : _ → ℝ) p) ((spaceTimeTensorLp φ ξ : _ → ℝ) p))
        =ᵐ[ν] ((Ioc a b ×ˢ Ioc c d) ×ˢ B).indicator (W : (ℝ × ℝ) × Ω → ℝ) := by
      have hφ_ae : ∀ᵐ p : (ℝ × ℝ) × Ω ∂ν, (φ : ℝ × ℝ → ℝ) p.1 =
          (Ioc a b ×ˢ Ioc c d).indicator (fun _ ↦ (1 : ℝ)) p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (indicatorConstLp_coeFn
          (hs := measurableSet_Ioc.prod measurableSet_Ioc)
          (hμs := (hA_fin a b c d).ne) (c := (1 : ℝ)))
      have hξ_ae : ∀ᵐ p : (ℝ × ℝ) × Ω ∂ν, (ξ : Ω → ℝ) p.2 = B.indicator (fun _ ↦ (1 : ℝ)) p.2 :=
        Measure.quasiMeasurePreserving_snd.ae
          (indicatorConstLp_coeFn (hs := hB) (hμs := measure_ne_top μ B) (c := (1 : ℝ)))
      filter_upwards [spaceTimeTensorLp_ae_eq φ ξ, hφ_ae, hξ_ae] with p hp hφp hξp
      rw [RCLike.inner_apply, conj_trivial, hp, hφp, hξp]
      by_cases h1 : p.1 ∈ Ioc a b ×ˢ Ioc c d <;> by_cases h2 : p.2 ∈ B <;>
        simp [Set.indicator, mem_prod, h1, h2]
    rwa [integral_congr_ae hae,
      integral_indicator ((measurableSet_Ioc.prod measurableSet_Ioc).prod hB)] at hinner
  rcases hcover with ⟨s_cov, hs_cov, hunion_cov⟩
  exact sub_eq_zero.mp (Lp.ext ((TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
    hgen hpi s_cov hs_cov hunion_cov (fun n ↦ hW_int _ (hs_cov n)) hW_zero).trans
    (Lp.coeFn_zero ℝ 2 ν).symm))

/-- Past time-slice truncation $z \mapsto \mathbf{1}_{z_1 \le s}\,\psi(z)$ in
$L^2((0, \infty) \times \mathbb{R})$. -/
noncomputable def timeSliceLp (s : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    Lp ℝ 2 posHalfLineSpaceTimeMeasure :=
  ((Lp.memLp ψ).indicator
    (measurableSet_le measurable_fst (measurable_const (a := s))).nullMeasurableSet).toLp
    ({z : ℝ × ℝ | z.1 ≤ s}.indicator (ψ : ℝ × ℝ → ℝ))

/-- Definitional formula for `timeSliceLp`. -/
lemma timeSliceLp_def (s : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    timeSliceLp s ψ =
      ((Lp.memLp ψ).indicator
        (measurableSet_le measurable_fst (measurable_const (a := s))).nullMeasurableSet).toLp
        ({z : ℝ × ℝ | z.1 ≤ s}.indicator (ψ : ℝ × ℝ → ℝ)) := rfl

/-- Almost-everywhere evaluation of `timeSliceLp`. -/
theorem timeSliceLp_ae_eq (s : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    (timeSliceLp s ψ : ℝ × ℝ → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure]
      fun z ↦ if z.1 ≤ s then (ψ : ℝ × ℝ → ℝ) z else 0 := by
  filter_upwards [((Lp.memLp ψ).indicator
    (measurableSet_le measurable_fst (measurable_const (a := s))).nullMeasurableSet).coeFn_toLp]
    with z hz
  rw [timeSliceLp_def, hz]; by_cases hzs : z.1 ≤ s <;> simp [Set.indicator, hzs]

/-- Vanishing of `timeSliceLp s ψ` for $s \le 0$. -/
@[simp] theorem timeSliceLp_of_nonpos {s : ℝ} (hs : s ≤ 0)
    (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) : timeSliceLp s ψ = 0 := by
  have hpos : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
    rw [posHalfLineSpaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  rw [Lp.ext_iff]
  filter_upwards [timeSliceLp_ae_eq s ψ, Lp.coeFn_zero ℝ 2 posHalfLineSpaceTimeMeasure, hpos]
    with z h1 h2 hz0
  rw [h1, h2, Pi.zero_apply, ite_eq_right_iff]; intro hle; linarith

private lemma timeSliceLp_sub_ae_eq {a b : ℝ} (hab : a ≤ b)
    (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ((timeSliceLp b ψ - timeSliceLp a ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) : ℝ × ℝ → ℝ) =ᵐ[
      posHalfLineSpaceTimeMeasure]
      fun z ↦ if a < z.1 ∧ z.1 ≤ b then (ψ : ℝ × ℝ → ℝ) z else 0 := by
  filter_upwards [Lp.coeFn_sub (timeSliceLp b ψ) (timeSliceLp a ψ),
    timeSliceLp_ae_eq b ψ, timeSliceLp_ae_eq a ψ] with z hsub hb ha
  rw [hsub, Pi.sub_apply, hb, ha]
  by_cases hza : z.1 ≤ a <;> by_cases hzb : z.1 ≤ b
  · simp [hza, hzb, not_lt.mpr hza]
  · exact False.elim (hzb (hza.trans hab))
  · simp [hza, hzb, not_le.mp hza]
  · simp [hza, hzb]

/-- Squared $L^2$ norm of a time-slice increment `timeSliceLp b ψ - timeSliceLp a ψ` for $a \le b$.
-/
theorem norm_sq_timeSliceLp_sub {a b : ℝ} (hab : a ≤ b)
    (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖timeSliceLp b ψ - timeSliceLp a ψ‖ ^ 2 =
      ∫ z in Ioc a b ×ˢ (univ : Set ℝ), (ψ : ℝ × ℝ → ℝ) z ^ 2
        ∂posHalfLineSpaceTimeMeasure := by
  rw [norm_sq_Lp, ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine integral_congr_ae ((timeSliceLp_sub_ae_eq hab ψ).mono fun z hz ↦ ?_)
  dsimp only; rw [hz]; by_cases h : a < z.1 ∧ z.1 ≤ b <;> simp [Set.indicator, mem_prod, mem_Ioc, h]

private lemma norm_sq_timeSliceLp_sub_symm (a b : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖timeSliceLp b ψ - timeSliceLp a ψ‖ ^ 2 =
      ∫ z in Ioc (min a b) (max a b) ×ˢ (univ : Set ℝ), (ψ : ℝ × ℝ → ℝ) z ^ 2
        ∂posHalfLineSpaceTimeMeasure := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, norm_sq_timeSliceLp_sub hab]
  · rw [min_eq_right hba, max_eq_left hba, ← norm_neg, neg_sub, norm_sq_timeSliceLp_sub hba]

private lemma norm_timeSliceLp_le (s : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖timeSliceLp s ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖timeSliceLp s ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_Lp, norm_sq_Lp]
    refine integral_mono_ae ((Lp.memLp (timeSliceLp s ψ)).integrable_sq)
      ((Lp.memLp ψ).integrable_sq) ((timeSliceLp_ae_eq s ψ).mono fun z hz ↦ ?_)
    dsimp only; rw [hz]; by_cases hzs : z.1 ≤ s <;> simp [hzs, sq_nonneg]
  nlinarith [norm_nonneg (timeSliceLp s ψ), norm_nonneg ψ]

private lemma inner_timeSliceLp_of_le {a b : ℝ} (hab : a ≤ b)
    (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ⟪timeSliceLp a ψ, timeSliceLp b ψ⟫ = ‖timeSliceLp a ψ‖ ^ 2 := by
  rw [L2.inner_def, norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [timeSliceLp_ae_eq a ψ, timeSliceLp_ae_eq b ψ] with z ha hb
  rw [RCLike.inner_apply, conj_trivial, ha, hb]
  by_cases hza : z.1 ≤ a
  · simp [hza, hza.trans hab, sq]
  · simp [hza]

private lemma continuous_timeSliceLp (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    Continuous (fun s : ℝ ↦ timeSliceLp s ψ) := by
  rw [continuous_iff_seqContinuous]
  intro u s hu; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖timeSliceLp (u n) ψ - timeSliceLp s ψ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sq_timeSliceLp_sub_symm,
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    have hae_ne : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ s := by
      have hnull : posHalfLineSpaceTimeMeasure ({s} ×ˢ (univ : Set ℝ)) = 0 := by
        rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod]
        have h1 : (volume.restrict (Ioi (0 : ℝ))) {s} = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
        rw [h1, zero_mul]
      rw [ae_iff, show {z : ℝ × ℝ | ¬ z.1 ≠ s} = {s} ×ˢ (univ : Set ℝ) by ext z; simp [mem_prod]]
      exact hnull
    rw [show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂posHalfLineSpaceTimeMeasure by simp]
    refine tendsto_integral_of_dominated_convergence
      (F := fun n z ↦ (Ioc (min s (u n)) (max s (u n)) ×ˢ (univ : Set ℝ)).indicator
        (fun z ↦ (ψ : ℝ × ℝ → ℝ) z ^ 2) z) (f := fun _ ↦ (0 : ℝ))
      (fun z ↦ (ψ : ℝ × ℝ → ℝ) z ^ 2)
      (fun n ↦ ((Lp.memLp ψ).integrable_sq.indicator
        (measurableSet_Ioc.prod MeasurableSet.univ)).aestronglyMeasurable)
      (Lp.memLp ψ).integrable_sq
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        by_cases hm : z ∈ Ioc (min s (u n)) (max s (u n)) ×ˢ (univ : Set ℝ)
        · simp [Set.indicator_of_mem hm]
        · simp [Set.indicator_of_notMem hm, sq_nonneg]) ?_
    filter_upwards [hae_ne] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · obtain ⟨N, hN⟩ :=
        eventually_atTop.mp ((tendsto_order.1 hu).1 (z.1 + (s - z.1) / 2) (by linarith))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hun := hN n hn
      have hnot : z ∉ Ioc (min s (u n)) (max s (u n)) ×ˢ (univ : Set ℝ) := fun hm ↦ by
        rcases min_le_iff.mp hm.1.1.le with _ | _ <;> linarith
      simp [Set.indicator_of_notMem hnot]
    · obtain ⟨N, hN⟩ :=
        eventually_atTop.mp ((tendsto_order.1 hu).2 (z.1 - (z.1 - s) / 2) (by linarith))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hun := hN n hn
      have hnot : z ∉ Ioc (min s (u n)) (max s (u n)) ×ˢ (univ : Set ℝ) := fun hm ↦ by
        rcases le_max_iff.mp hm.1.2 with _ | _ <;> linarith
      simp [Set.indicator_of_notMem hnot]
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ by
    dsimp only [Function.comp_apply]; exact Real.sqrt_sq (norm_nonneg _)

private lemma timeSliceLp_eq_self_of_support {t s : ℝ} (hts : t ≤ s) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 t → ψ z = 0) :
    timeSliceLp s (hψ.toLp ψ) = hψ.toLp ψ := by
  have hpos : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
    rw [posHalfLineSpaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  rw [Lp.ext_iff]
  filter_upwards [timeSliceLp_ae_eq s (hψ.toLp ψ), hψ.coeFn_toLp, hpos] with z h1 h2 _
  rw [h1, h2]; by_cases hzs : z.1 ≤ s
  · simp [hzs]
  · simp only [hzs, ↓reduceIte]; exact (hsupp z fun hm ↦ hzs (hm.2.trans hts)).symm

end SpaceTimeTensorAndSlice

/-! ### Doléans–Dade Walsh Integral Identity and Non-Vacuity Witness -/

section DoleansDadeIdentity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma gaussian_wick_rem_props {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (lam : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 posHalfLineSpaceTimeMeasure) :
    let v₀ := ∫ z, g z ^ 2 ∂posHalfLineSpaceTimeMeasure
    let R : Ω → ℝ := fun ω ↦ Real.exp (lam * W g ω - lam ^ 2 / 2 * v₀) - 1 - lam * W g ω
    MemLp R 2 μ ∧ (∫ ω, R ω ∂μ = 0) ∧
      ∫ ω, R ω ^ 2 ∂μ = Real.exp (lam ^ 2 * v₀) - 1 - lam ^ 2 * v₀ := by
  intro v₀ R
  have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let E : Ω → ℝ := fun ω ↦ Real.exp (lam * W g ω - lam ^ 2 / 2 * v₀)
  have hE_lp : MemLp E 2 μ :=
    (Lp.memLp (whiteNoiseWickExpLp hW lam (hg.toLp g))).ae_eq (whiteNoiseWickExpLp_ae_eq hW lam hg)
  have hR_lp : MemLp R 2 μ :=
    (hE_lp.sub (memLp_const (1 : ℝ))).sub ((hW.memLp_two g).const_mul lam)
  have hE_pt : ∀ ω, E ω = Real.exp (-lam ^ 2 / 2 * v₀) * Real.exp (lam * W g ω) := fun ω ↦ by
    dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
  have hE_int : ∫ ω, E ω ∂μ = 1 := by
    simp_rw [hE_pt]
    rw [integral_const_mul, integral_exp_mul_whiteNoise hW hg lam, ← Real.exp_add,
      show -lam ^ 2 / 2 * v₀ + lam ^ 2 / 2 * v₀ = 0 by ring, Real.exp_zero]
  have h1 := hE_lp.integrable one_le_two
  have h2 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  have h3 := ((hW.memLp_two g).const_mul lam).integrable one_le_two
  have hR_mean : ∫ ω, R ω ∂μ = 0 := by
    have hsub1 : ∫ ω, (E ω - 1) - lam * W g ω ∂μ =
        (∫ ω, E ω - 1 ∂μ) - ∫ ω, lam * W g ω ∂μ := integral_sub (h1.sub h2) h3
    have hsub2 : ∫ ω, E ω - 1 ∂μ = (∫ ω, E ω ∂μ) - ∫ _ : Ω, (1 : ℝ) ∂μ := integral_sub h1 h2
    change ∫ ω, (E ω - 1) - lam * W g ω ∂μ = 0
    rw [hsub1, hsub2, hE_int, integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_const_mul, hW.integral_eq_zero g hg, mul_zero, sub_self, sub_zero]
  refine ⟨hR_lp, hR_mean, ?_⟩
  have hmem_int : lam ∈ interior (integrableExpSet (W g) μ) := by
    have huniv : integrableExpSet (W g) μ = univ :=
      eq_univ_of_forall fun c ↦ integrable_exp_mul_whiteNoise hW hg c
    rw [huniv, interior_univ]; exact mem_univ lam
  have hderiv_mgf : ∫ ω, W g ω * Real.exp (lam * W g ω) ∂μ =
      lam * v₀ * Real.exp (lam ^ 2 / 2 * v₀) := by
    have hd2 : HasDerivAt (fun c ↦ Real.exp (c ^ 2 / 2 * v₀))
        (lam * v₀ * Real.exp (lam ^ 2 / 2 * v₀)) lam := by
      have hp : HasDerivAt (fun c : ℝ ↦ c ^ 2 / 2 * v₀) (lam * v₀) lam := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          (((hasDerivAt_pow 2 lam).div_const 2).mul_const v₀)
      simpa [mul_comm] using hp.exp
    exact (hasDerivAt_mgf hmem_int).unique (hd2.congr_of_eventuallyEq
      (.of_forall fun c ↦ integral_exp_mul_whiteNoise hW hg c))
  have hEW_int : ∫ ω, E ω * (lam * W g ω) ∂μ = lam ^ 2 * v₀ := by
    rw [show (fun ω ↦ E ω * (lam * W g ω)) = fun ω ↦ (lam * Real.exp (-lam ^ 2 / 2 * v₀)) *
        (W g ω * Real.exp (lam * W g ω)) by ext ω; rw [hE_pt]; ring,
      integral_const_mul, hderiv_mgf, mul_assoc, ← mul_assoc (Real.exp _),
      mul_comm (Real.exp (-lam ^ 2 / 2 * v₀)) (lam * v₀), mul_assoc (lam * v₀), ← Real.exp_add,
      show -lam ^ 2 / 2 * v₀ + lam ^ 2 / 2 * v₀ = 0 by ring, Real.exp_zero, mul_one]; ring
  have hE2_int : ∫ ω, E ω ^ 2 ∂μ = Real.exp (lam ^ 2 * v₀) := by
    rw [show (fun ω ↦ E ω ^ 2) = fun ω ↦ Real.exp (-lam ^ 2 * v₀) * Real.exp ((2 * lam) * W g ω) by
        ext ω; dsimp only [E]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring,
      integral_const_mul, integral_exp_mul_whiteNoise hW hg (2 * lam), ← Real.exp_add]
    congr 1; ring
  have hW2_int : ∫ ω, (lam * W g ω) ^ 2 ∂μ = lam ^ 2 * v₀ := by
    have hsqW : ∫ ω, W g ω ^ 2 ∂μ = v₀ := by
      dsimp only [v₀]; simp_rw [sq]; exact hW.integral_mul_eq g g hg hg
    simp_rw [mul_pow, integral_const_mul, hsqW]
  have hI1 := hE_lp.integrable_sq
  have hI2 := ((hW.memLp_two g).const_mul lam).integrable_sq
  have hI3 : Integrable (fun ω ↦ E ω * (lam * W g ω)) μ :=
    hE_lp.integrable_mul ((hW.memLp_two g).const_mul lam)
  have hexp : (fun ω ↦ R ω ^ 2) = fun ω ↦ ((E ω ^ 2 + 1) + (lam * W g ω) ^ 2) +
        (((-2 * E ω) + (-2 * (E ω * (lam * W g ω)))) + 2 * (lam * W g ω)) := by
    ext ω; dsimp only [R, E]; ring
  have hsplit : ∫ ω, R ω ^ 2 ∂μ =
      (((∫ ω, E ω ^ 2 ∂μ) + (∫ _ : Ω, (1 : ℝ) ∂μ)) + (∫ ω, (lam * W g ω) ^ 2 ∂μ)) +
        (((∫ ω, -2 * E ω ∂μ) + (∫ ω, -2 * (E ω * (lam * W g ω)) ∂μ)) +
          (∫ ω, 2 * (lam * W g ω) ∂μ)) := by
    rw [hexp,
      integral_add (f := fun ω ↦ (E ω ^ 2 + 1) + (lam * W g ω) ^ 2)
        (g := fun ω ↦ (-2 * E ω + -2 * (E ω * (lam * W g ω))) + 2 * (lam * W g ω))
        ((hI1.add h2).add hI2)
        (((h1.const_mul (-2)).add (hI3.const_mul (-2))).add (h3.const_mul 2)),
      integral_add (f := fun ω ↦ E ω ^ 2 + 1) (g := fun ω ↦ (lam * W g ω) ^ 2) (hI1.add h2) hI2,
      integral_add hI1 h2,
      integral_add (f := fun ω ↦ -2 * E ω + -2 * (E ω * (lam * W g ω)))
        (g := fun ω ↦ 2 * (lam * W g ω)) ((h1.const_mul (-2)).add (hI3.const_mul (-2)))
        (h3.const_mul 2),
      integral_add (f := fun ω ↦ -2 * E ω) (g := fun ω ↦ -2 * (E ω * (lam * W g ω)))
        (h1.const_mul (-2)) (hI3.const_mul (-2))]
  rw [hsplit, integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_const_mul, hW.integral_eq_zero g hg, hE2_int,
    hW2_int, hE_int, hEW_int]; ring

private noncomputable def gridPt (t : ℝ) (n k : ℕ) : ℝ := (k : ℝ) / ((n + 1 : ℕ) : ℝ) * t

private lemma gridPt_zero (t : ℝ) (n : ℕ) : gridPt t n 0 = 0 := by simp [gridPt]

private lemma gridPt_last (t : ℝ) (n : ℕ) : gridPt t n (n + 1) = t := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [gridPt, div_self hn]

private lemma gridPt_mono {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    gridPt t n j ≤ gridPt t n k :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hjk) (by positivity)) ht

private lemma gridPt_sub (t : ℝ) (n k : ℕ) :
    gridPt t n (k + 1) - gridPt t n k = t / ((n + 1 : ℕ) : ℝ) := by
  unfold gridPt; push_cast; ring

private lemma existsUnique_gridPt_Ioc {t r : ℝ} (ht : 0 < t) (hr : r ∈ Ioc 0 t) (n : ℕ) :
    ∃! k : Fin (n + 1), gridPt t n k.1 < r ∧ r ≤ gridPt t n (k.1 + 1) := by
  let S : Finset ℕ := (Finset.range (n + 2)).filter (fun m ↦ r ≤ gridPt t n m)
  have hS : S.Nonempty := ⟨n + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [gridPt_last]; exact hr.2⟩⟩
  let m := S.min' hS
  have hm_mem := S.min'_mem hS; rw [Finset.mem_filter, Finset.mem_range] at hm_mem
  have hm_le : m ≤ n + 1 := Nat.lt_succ_iff.mp hm_mem.1
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    have hle : r ≤ gridPt t n m := hm_mem.2; rw [hm_eq, gridPt_zero] at hle; linarith [hr.1]
  let k₀ : Fin (n + 1) := ⟨m - 1, by omega⟩
  have hk₀_val : k₀.1 = m - 1 := rfl
  have hk₀_eq : k₀.1 + 1 = m := by omega
  have hk₀_le : r ≤ gridPt t n (k₀.1 + 1) := by rw [hk₀_eq]; exact hm_mem.2
  have hk₀_lt : gridPt t n k₀.1 < r := by
    by_contra hle
    exact absurd (S.min'_le k₀.1 (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩)) (by omega)
  refine ⟨k₀, ⟨hk₀_lt, hk₀_le⟩, fun k hk ↦ Fin.ext ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hk.2, hk₀_lt, gridPt_mono ht.le n (show k.1 + 1 ≤ k₀.1 by omega)]
  · linarith [hk.1, hk₀_le, gridPt_mono ht.le n (show k₀.1 + 1 ≤ k.1 by omega)]

private noncomputable def stepPrev (t : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), if gridPt t n k.1 < r ∧ r ≤ gridPt t n (k.1 + 1) then gridPt t n k.1 else 0

private lemma stepPrev_eq_gridPt {t r : ℝ} (ht : 0 < t) (hr : r ∈ Ioc 0 t) (n : ℕ)
    {k₀ : Fin (n + 1)} (hk₀ : gridPt t n k₀.1 < r ∧ r ≤ gridPt t n (k₀.1 + 1)) :
    stepPrev t n r = gridPt t n k₀.1 := by
  obtain ⟨k₁, _, hk₁_uniq⟩ := existsUnique_gridPt_Ioc ht hr n
  have huniq : ∀ k : Fin (n + 1), gridPt t n k.1 < r ∧ r ≤ gridPt t n (k.1 + 1) → k = k₀ :=
    fun k hk ↦ (hk₁_uniq k hk).trans (hk₁_uniq k₀ hk₀).symm
  rw [stepPrev, Finset.sum_eq_single k₀
    (fun k _ hne ↦ by simp [show ¬ (gridPt t n k.1 < r ∧ r ≤ gridPt t n (k.1 + 1)) from
      fun hk ↦ hne (huniq k hk)]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
  simp [hk₀]

private lemma stepPrev_spec {t r : ℝ} (ht : 0 < t) (hr : r ∈ Ioc 0 t) (n : ℕ) :
    0 ≤ stepPrev t n r ∧ stepPrev t n r < r ∧ r ≤ stepPrev t n r + t / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨k₀, hk₀, _⟩ := existsUnique_gridPt_Ioc ht hr n
  rw [stepPrev_eq_gridPt ht hr n hk₀]
  exact ⟨by unfold gridPt; positivity, hk₀.1, by linarith [hk₀.2, gridPt_sub t n k₀.1]⟩

private lemma adapted_whiteNoiseWickExpLp {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ∃ Y : Ω → ℝ, Measurable[ℱ s] Y ∧
      (whiteNoiseWickExpLp hJ.whiteNoise lam (timeSliceLp s ψ) : Ω → ℝ) =ᵐ[μ] Y := by
  let χ : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ s then (ψ : ℝ × ℝ → ℝ) z else 0
  obtain ⟨Z, hZm, hZae⟩ := hJ.causal_past s hs χ
    ((Lp.memLp (timeSliceLp s ψ)).ae_eq (timeSliceLp_ae_eq s ψ))
    fun z hz ↦ by simp [χ, not_le.mpr hz]
  refine ⟨fun ω ↦ Real.exp (lam * Z ω - lam ^ 2 / 2 * ‖timeSliceLp s ψ‖ ^ 2),
    ((measurable_const.mul hZm).sub measurable_const).exp, ?_⟩
  filter_upwards [whiteNoiseWickExpLp_coeFn_ae hJ.whiteNoise lam (timeSliceLp s ψ),
    (whiteNoise_congr_ae hJ.whiteNoise (Lp.memLp (timeSliceLp s ψ))
      (timeSliceLp_ae_eq s ψ)).trans hZae] with ω h1 h2
  rw [h1, h2]

private lemma slab_tensor_mem_predictable {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    let M_a := whiteNoiseWickExpLp hJ.whiteNoise lam (timeSliceLp a ψ)
    let g_ab := timeSliceLp b ψ - timeSliceLp a ψ
    ∃ hm : spaceTimeTensorLp g_ab M_a ∈ lineWalshPredictableSubspace μ ℱ T,
      (IsLineWalshIntegralFor.toLinearIsometry hJ ⟨spaceTimeTensorLp g_ab M_a, hm⟩ : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (M_a : Ω → ℝ) ω * W (g_ab : ℝ × ℝ → ℝ) ω := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  intro M_a g_ab
  obtain ⟨Y_a, hYm, hYae⟩ := adapted_whiteNoiseWickExpLp hJ lam ha ψ
  let χ : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then (ψ : ℝ × ℝ → ℝ) z else 0
  have hg_ae : (g_ab : ℝ × ℝ → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure] χ := timeSliceLp_sub_ae_eq hab ψ
  obtain ⟨hpred, hJ_eq⟩ := IsLineWalshIntegralFor.pull_out_factor ha hJ
    ((Lp.memLp g_ab).ae_eq hg_ae)
    (fun z hz ↦ by
      simp only [χ, ite_eq_right_iff]; intro h; exact False.elim (hz ⟨h.1, h.2.trans hbT⟩))
    hYm ((Lp.memLp M_a).ae_eq hYae)
  have hprod_ae : (fun p : (ℝ × ℝ) × Ω ↦ (g_ab : ℝ × ℝ → ℝ) p.1 * (M_a : Ω → ℝ) p.2) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ] (Function.uncurry fun z ω ↦ χ z * Y_a ω) := by
    have h1 : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(posHalfLineSpaceTimeMeasure.prod μ),
        (g_ab : ℝ × ℝ → ℝ) p.1 = χ p.1 := Measure.quasiMeasurePreserving_fst.ae hg_ae
    have h2 : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(posHalfLineSpaceTimeMeasure.prod μ),
        (M_a : Ω → ℝ) p.2 = Y_a p.2 := Measure.quasiMeasurePreserving_snd.ae hYae
    filter_upwards [h1, h2] with p hp1 hp2; exact congrArg₂ (· * ·) hp1 hp2
  have hlp_eq : spaceTimeTensorLp g_ab M_a =
      hpred.1.toLp (Function.uncurry fun z ω ↦ χ z * Y_a ω) :=
    Lp.ext <| (spaceTimeTensorLp_ae_eq g_ab M_a).trans (hprod_ae.trans hpred.1.coeFn_toLp.symm)
  refine ⟨hlp_eq ▸ hpred.2, ?_⟩
  rw [show (⟨spaceTimeTensorLp g_ab M_a, hlp_eq ▸ hpred.2⟩ : lineWalshPredictableSubspace μ ℱ T) =
      ⟨hpred.1.toLp (Function.uncurry fun z ω ↦ χ z * Y_a ω), hpred.2⟩ from Subtype.ext hlp_eq]
  filter_upwards [IsLineWalshIntegralFor.toLinearIsometry_apply_ae hJ hpred, hJ_eq, hYae,
    whiteNoise_congr_ae hJ.whiteNoise (Lp.memLp g_ab) hg_ae] with ω h1 h2 h3 h4
  rw [h1, h2, ← h3, h4]

private lemma norm_sq_sum_of_orthog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j hj hne ↦ horth i hi j hj hne.symm)
    (fun h ↦ absurd hi h), real_inner_self_eq_norm_sq]

private lemma norm_sq_timeSliceLp_sub_le {t v : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      ∫ z in Ioc a b ×ˢ (univ : Set ℝ), ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure ≤ (b - a) * v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    ‖timeSliceLp b (hψ.toLp ψ) - timeSliceLp a (hψ.toLp ψ)‖ ^ 2 ≤ (b - a) * v := by
  rw [norm_sq_timeSliceLp_sub hab]
  have heq : ∫ z in Ioc a b ×ˢ (univ : Set ℝ), (hψ.toLp ψ : ℝ × ℝ → ℝ) z ^ 2
      ∂posHalfLineSpaceTimeMeasure =
      ∫ z in Ioc a b ×ˢ (univ : Set ℝ), ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure :=
    integral_congr_ae (ae_restrict_of_ae (hψ.coeFn_toLp.mono fun _ hz ↦ by
      change (hψ.toLp ψ : ℝ × ℝ → ℝ) _ ^ 2 = ψ _ ^ 2; rw [hz]))
  exact heq.le.trans (hbound a b ha hab hbt)

private noncomputable def doleansDadeApprox {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (t lam : ℝ) (ψLp : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (n : ℕ) :
    Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  ∑ k : Fin (n + 1), spaceTimeTensorLp
    (timeSliceLp (gridPt t n (k.1 + 1)) ψLp - timeSliceLp (gridPt t n k.1) ψLp)
    (whiteNoiseWickExpLp hW lam (timeSliceLp (gridPt t n k.1) ψLp))

private lemma doleansDade_seq_ae {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    {t : ℝ} (ht0 : 0 < t) (lam : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 t → ψ z = 0) (n : ℕ) :
    (doleansDadeApprox hW t lam (hψ.toLp ψ) n : (ℝ × ℝ) × Ω → ℝ) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ] fun p ↦ ψ p.1 *
        (whiteNoiseWickExpLp hW lam
          (timeSliceLp (stepPrev t n p.1.1) (hψ.toLp ψ)) : Ω → ℝ) p.2 := by
  let ψLp := hψ.toLp ψ
  let M : ℝ → Lp ℝ 2 μ := fun s ↦ whiteNoiseWickExpLp hW lam (timeSliceLp s ψLp)
  let g : ℕ → Lp ℝ 2 posHalfLineSpaceTimeMeasure :=
    fun k ↦ timeSliceLp (gridPt t n (k + 1)) ψLp - timeSliceLp (gridPt t n k) ψLp
  let term : Fin (n + 1) → Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    fun k ↦ spaceTimeTensorLp (g k.1) (M (gridPt t n k.1))
  have hcoe_sum : (doleansDadeApprox hW t lam ψLp n : (ℝ × ℝ) × Ω → ℝ) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ] fun p ↦ ∑ k : Fin (n + 1), (term k : _ → ℝ) p :=
    coeFn_finset_sum_Lp Finset.univ term
  have hsp_all : ∀ᵐ p : (ℝ × ℝ) × Ω ∂(posHalfLineSpaceTimeMeasure.prod μ), ∀ k : Fin (n + 1),
      (term k : (ℝ × ℝ) × Ω → ℝ) p = (g k.1 : ℝ × ℝ → ℝ) p.1 * (M (gridPt t n k.1) : Ω → ℝ) p.2 :=
    ae_all_iff.mpr fun k ↦ spaceTimeTensorLp_ae_eq (g k.1) (M (gridPt t n k.1))
  have hg_ae_all : ∀ᵐ z ∂posHalfLineSpaceTimeMeasure, ∀ k : Fin (n + 1),
      (g k.1 : ℝ × ℝ → ℝ) z =
        if gridPt t n k.1 < z.1 ∧ z.1 ≤ gridPt t n (k.1 + 1) then ψ z else 0 :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [timeSliceLp_sub_ae_eq (gridPt_mono ht0.le n (Nat.le_succ k.1)) ψLp,
        hψ.coeFn_toLp] with z h1 h2; rw [h1, h2]
  filter_upwards [hcoe_sum, hsp_all, Measure.quasiMeasurePreserving_fst.ae hg_ae_all]
    with p h1 hsp h2
  rw [h1, Finset.sum_congr rfl fun k _ ↦ hsp k]
  by_cases hp : p.1.1 ∈ Ioc 0 t
  · obtain ⟨k₀, hk₀, hk₀_uniq⟩ := existsUnique_gridPt_Ioc ht0 hp n
    rw [stepPrev_eq_gridPt ht0 hp n hk₀, Finset.sum_eq_single k₀ (fun k _ hne ↦ by
        rw [h2 k]; simp [show ¬ (gridPt t n k.1 < p.1.1 ∧ p.1.1 ≤ gridPt t n (k.1 + 1)) from
          fun hk ↦ hne (hk₀_uniq k hk)]) (fun h ↦ absurd (Finset.mem_univ k₀) h), h2 k₀,
      ite_eq_left hk₀]
  · rw [hsupp p.1 hp, zero_mul]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [h2 k, hsupp p.1 hp]; simp

private lemma doleansDade_diff_norm_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    {t : ℝ} (ht0 : 0 < t) (lam : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 t → ψ z = 0) {v : ℝ} (hv : 0 ≤ v)
    (hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      ∫ z in Ioc a b ×ˢ (univ : Set ℝ), ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure ≤ (b - a) * v)
    (n m : ℕ) :
    ‖doleansDadeApprox hW t lam (hψ.toLp ψ) n - doleansDadeApprox hW t lam (hψ.toLp ψ) m‖ ^ 2 ≤
      t * v * Real.exp (lam ^ 2 * t * v) *
        (Real.exp (lam ^ 2 * max (t / ((n + 1 : ℕ) : ℝ)) (t / ((m + 1 : ℕ) : ℝ)) * v) - 1) := by
  let ψLp := hψ.toLp ψ
  let M : ℝ → Lp ℝ 2 μ := fun s ↦ whiteNoiseWickExpLp hW lam (timeSliceLp s ψLp)
  let Uf : ℕ → Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) := doleansDadeApprox hW t lam ψLp
  let δ := max (t / ((n + 1 : ℕ) : ℝ)) (t / ((m + 1 : ℕ) : ℝ))
  have hψ_le : ‖ψLp‖ ^ 2 ≤ t * v := by
    have h := norm_sq_timeSliceLp_sub_le hψ hbound le_rfl ht0.le le_rfl
    rwa [timeSliceLp_of_nonpos le_rfl, sub_zero, timeSliceLp_eq_self_of_support le_rfl hψ hsupp,
      sub_zero] at h
  have hdiff_ae : ((Uf n - Uf m : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
      (ℝ × ℝ) × Ω → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] fun p ↦
      ψ p.1 * ((M (stepPrev t n p.1.1) : Ω → ℝ) p.2 - (M (stepPrev t m p.1.1) : Ω → ℝ) p.2) := by
    filter_upwards [Lp.coeFn_sub (Uf n) (Uf m),
      doleansDade_seq_ae hW ht0 lam hψ hsupp n, doleansDade_seq_ae hW ht0 lam hψ hsupp m]
      with p hs hn hm
    rw [hs, Pi.sub_apply, hn, hm]; ring
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1 ^ 2 *
      ((M (stepPrev t n p.1.1) : Ω → ℝ) p.2 - (M (stepPrev t m p.1.1) : Ω → ℝ) p.2) ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) :=
    ((Lp.memLp (Uf n - Uf m)).integrable_sq).congr (hdiff_ae.mono fun p hp ↦ by
      dsimp only; rw [hp, mul_pow])
  have hinner_z : ∀ z : ℝ × ℝ, (∫ ω, ψ z ^ 2 * ((M (stepPrev t n z.1) : Ω → ℝ) ω -
        (M (stepPrev t m z.1) : Ω → ℝ) ω) ^ 2 ∂μ) =
      ψ z ^ 2 * ‖M (stepPrev t n z.1) - M (stepPrev t m z.1)‖ ^ 2 := fun z ↦ by
    rw [integral_const_mul, norm_sq_Lp]
    refine congrArg (ψ z ^ 2 * ·) (integral_congr_ae
      ((Lp.coeFn_sub (M (stepPrev t n z.1)) (M (stepPrev t m z.1))).symm.mono fun ω hω ↦ ?_))
    change ((M (stepPrev t n z.1) : Ω → ℝ) ω - (M (stepPrev t m z.1) : Ω → ℝ) ω) ^ 2 =
      ((M (stepPrev t n z.1) - M (stepPrev t m z.1) : Lp ℝ 2 μ) : Ω → ℝ) ω ^ 2
    rw [← Pi.sub_apply, hω]
  have hM_dist : ∀ z : ℝ × ℝ, z.1 ∈ Ioc 0 t →
      ‖M (stepPrev t n z.1) - M (stepPrev t m z.1)‖ ^ 2 ≤
        Real.exp (lam ^ 2 * t * v) * (Real.exp (lam ^ 2 * δ * v) - 1) := fun z hz ↦ by
    obtain ⟨hn0, hnr, hrn⟩ := stepPrev_spec ht0 hz n
    obtain ⟨hm0, hmr, hrm⟩ := stepPrev_spec ht0 hz m
    let a := min (stepPrev t n z.1) (stepPrev t m z.1)
    let b := max (stepPrev t n z.1) (stepPrev t m z.1)
    have hab : a ≤ b := min_le_max
    have hba : b - a ≤ δ := by
      have hδ1 : t / ((n + 1 : ℕ) : ℝ) ≤ δ := le_max_left _ _
      have hδ2 : t / ((m + 1 : ℕ) : ℝ) ≤ δ := le_max_right _ _
      rcases le_total (stepPrev t n z.1) (stepPrev t m z.1) with hle | hle
      · rw [show a = _ from min_eq_left hle, show b = _ from max_eq_right hle]; linarith
      · rw [show a = _ from min_eq_right hle, show b = _ from max_eq_left hle]; linarith
    have hsymm : ‖M (stepPrev t n z.1) - M (stepPrev t m z.1)‖ ^ 2 = ‖M b - M a‖ ^ 2 := by
      rcases le_total (stepPrev t n z.1) (stepPrev t m z.1) with hle | hle
      · rw [show a = _ from min_eq_left hle, show b = _ from max_eq_right hle,
          ← norm_neg (M _ - M _), neg_sub]
      · rw [show a = _ from min_eq_right hle, show b = _ from max_eq_left hle]
    rw [hsymm, norm_sub_sq_whiteNoiseWickExpLp, real_inner_comm, inner_timeSliceLp_of_le hab]
    have hba_norm : ‖timeSliceLp b ψLp‖ ^ 2 - ‖timeSliceLp a ψLp‖ ^ 2 =
        ‖timeSliceLp b ψLp - timeSliceLp a ψLp‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm, inner_timeSliceLp_of_le hab]; ring
    have hdiff_le : ‖timeSliceLp b ψLp‖ ^ 2 - ‖timeSliceLp a ψLp‖ ^ 2 ≤ δ * v := by
      rw [hba_norm]
      exact (norm_sq_timeSliceLp_sub_le hψ hbound (le_min hn0 hm0) hab
        ((max_le hnr.le hmr.le).trans hz.2)).trans (mul_le_mul_of_nonneg_right hba hv)
    have ha_le : ‖timeSliceLp a ψLp‖ ^ 2 ≤ t * v :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_timeSliceLp_le a ψLp) 2).trans hψ_le
    have hexp_b : Real.exp (lam ^ 2 * ‖timeSliceLp a ψLp‖ ^ 2) *
        Real.exp (lam ^ 2 * (‖timeSliceLp b ψLp‖ ^ 2 - ‖timeSliceLp a ψLp‖ ^ 2)) =
        Real.exp (lam ^ 2 * ‖timeSliceLp b ψLp‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [show Real.exp (lam ^ 2 * ‖timeSliceLp b ψLp‖ ^ 2) +
        Real.exp (lam ^ 2 * ‖timeSliceLp a ψLp‖ ^ 2) -
        2 * Real.exp (lam ^ 2 * ‖timeSliceLp a ψLp‖ ^ 2) =
        Real.exp (lam ^ 2 * ‖timeSliceLp a ψLp‖ ^ 2) *
          (Real.exp (lam ^ 2 * (‖timeSliceLp b ψLp‖ ^ 2 - ‖timeSliceLp a ψLp‖ ^ 2)) - 1) by
      rw [mul_sub, mul_one, hexp_b]; ring]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam]))
      (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])) 1)
      (sub_nonneg.mpr (Real.one_le_exp (by rw [hba_norm]; positivity))) (Real.exp_pos _).le
  have h1 : ∫ p, ((Uf n - Uf m : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) p) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ∫ p, ψ p.1 ^ 2 * ((M (stepPrev t n p.1.1) : Ω → ℝ) p.2 -
        (M (stepPrev t m p.1.1) : Ω → ℝ) p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
    integral_congr_ae (hdiff_ae.mono fun p hp ↦ by dsimp only; rw [hp, mul_pow])
  rw [norm_sq_Lp, h1, integral_prod _ hint_prod, integral_congr_ae (.of_forall hinner_z)]
  have hdom : ∫ z, ψ z ^ 2 * ‖M (stepPrev t n z.1) - M (stepPrev t m z.1)‖ ^ 2
      ∂posHalfLineSpaceTimeMeasure ≤
      ∫ z, ψ z ^ 2 * (Real.exp (lam ^ 2 * t * v) * (Real.exp (lam ^ 2 * δ * v) - 1))
        ∂posHalfLineSpaceTimeMeasure :=
    integral_mono (hint_prod.integral_prod_left.congr (.of_forall hinner_z))
      (hψ.integrable_sq.mul_const _) fun z ↦ by
        by_cases hz : z.1 ∈ Ioc 0 t
        · exact mul_le_mul_of_nonneg_left (hM_dist z hz) (sq_nonneg _)
        · rw [hsupp z hz]; simp
  have hδ0 : 0 ≤ δ := le_trans (by positivity) (le_max_left _ _)
  have hfac0 : 0 ≤ Real.exp (lam ^ 2 * t * v) * (Real.exp (lam ^ 2 * δ * v) - 1) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  refine hdom.trans ?_
  rw [integral_mul_const]
  calc (∫ z, ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure) * _
      ≤ (t * v) * (Real.exp (lam ^ 2 * t * v) * (Real.exp (lam ^ 2 * δ * v) - 1)) :=
        mul_le_mul_of_nonneg_right (by rwa [← norm_sq_toLp_eq_integral_sq hψ]) hfac0
    _ = t * v * Real.exp (lam ^ 2 * t * v) * (Real.exp (lam ^ 2 * δ * v) - 1) := by ring

private lemma doleansDade_rem_norm_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (lam : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 t → ψ z = 0) {v : ℝ}
    (hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      ∫ z in Ioc a b ×ˢ (univ : Set ℝ), ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure ≤ (b - a) * v)
    (n : ℕ) (U_n : lineWalshPredictableSubspace μ ℱ T)
    (hUn : (U_n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) =
      doleansDadeApprox hJ.whiteNoise t lam (hψ.toLp ψ) n) :
    ‖whiteNoiseWickExpLp hJ.whiteNoise lam (hψ.toLp ψ) -
        (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) -
        lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) U_n‖ ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * (Real.exp (lam ^ 2 * t * v) *
        (Real.exp (lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ) * v)) - 1 -
          lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ) * v))) := by
  let hW := hJ.whiteNoise; let ψLp := hψ.toLp ψ
  let M : ℝ → Lp ℝ 2 μ := fun s ↦ whiteNoiseWickExpLp hW lam (timeSliceLp s ψLp)
  let g : ℕ → Lp ℝ 2 posHalfLineSpaceTimeMeasure :=
    fun k ↦ timeSliceLp (gridPt t n (k + 1)) ψLp - timeSliceLp (gridPt t n k) ψLp
  have hgpt_le : ∀ k : Fin (n + 1), gridPt t n (k.1 + 1) ≤ t := fun k ↦
    (gridPt_mono ht0.le n (Nat.succ_le_of_lt k.2)).trans_eq (gridPt_last t n)
  have hM_le : ∀ s : ℝ, ‖M s‖ ^ 2 ≤ Real.exp (lam ^ 2 * t * v) := fun s ↦ by
    have hψ_le : ‖ψLp‖ ^ 2 ≤ t * v := by
      have h := norm_sq_timeSliceLp_sub_le hψ hbound le_rfl ht0.le le_rfl
      rwa [timeSliceLp_of_nonpos le_rfl, sub_zero, timeSliceLp_eq_self_of_support le_rfl hψ hsupp,
        sub_zero] at h
    rw [norm_sq_whiteNoiseWickExpLp]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_timeSliceLp_le s ψLp) 2
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
  have hterm_mem : ∀ k : Fin (n + 1),
      spaceTimeTensorLp (g k.1) (M (gridPt t n k.1)) ∈ lineWalshPredictableSubspace μ ℱ T :=
    fun k ↦ (slab_tensor_mem_predictable hJ lam (by unfold gridPt; positivity)
      (gridPt_mono ht0.le n (Nat.le_succ k.1)) ((hgpt_le k).trans htT) ψLp).1
  have hUn_eq : U_n = ∑ k : Fin (n + 1),
      (⟨spaceTimeTensorLp (g k.1) (M (gridPt t n k.1)), hterm_mem k⟩ :
        lineWalshPredictableSubspace μ ℱ T) := Subtype.ext (by simpa [doleansDadeApprox] using hUn)
  let D : Fin (n + 1) → Lp ℝ 2 μ := fun k ↦
    (M (gridPt t n (k.1 + 1)) - M (gridPt t n k.1)) -
      lam • (IsLineWalshIntegralFor.toLinearIsometry hJ)
        ⟨spaceTimeTensorLp (g k.1) (M (gridPt t n k.1)), hterm_mem k⟩
  have htele : whiteNoiseWickExpLp hW lam ψLp - (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) -
      lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) U_n = ∑ k : Fin (n + 1), D k := by
    have hMt : M t = whiteNoiseWickExpLp hW lam ψLp := by
      dsimp only [M]; rw [timeSliceLp_eq_self_of_support le_rfl hψ hsupp]
    have hM0 : M 0 = (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) := by
      simp only [M, timeSliceLp_of_nonpos le_rfl, whiteNoiseWickExpLp_zero]
    have hM_sum :
        ∑ k : Fin (n + 1), (M (gridPt t n (k.1 + 1)) - M (gridPt t n k.1)) = M t - M 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ M (gridPt t n (k + 1)) - M (gridPt t n k)),
        Finset.sum_range_sub (fun k ↦ M (gridPt t n k)) (n + 1), gridPt_last, gridPt_zero]
    rw [← hMt, ← hM0, hUn_eq]
    simp only [D, Finset.sum_sub_distrib, hM_sum, map_sum, Finset.smul_sum]
  have hD_info : ∀ k : Fin (n + 1),
      ∃ (Y_k R_k : Ω → ℝ), Measurable[ℱ (gridPt t n k.1)] Y_k ∧ MemLp Y_k 2 μ ∧
        (M (gridPt t n k.1) : Ω → ℝ) =ᵐ[μ] Y_k ∧
        Measurable[ℱ (gridPt t n (k.1 + 1))] (fun ω ↦ Y_k ω * R_k ω) ∧
        IndepFun Y_k R_k μ ∧
        (∀ Z : Ω → ℝ, Measurable[ℱ (gridPt t n k.1)] Z → IndepFun Z R_k μ) ∧
        MemLp R_k 2 μ ∧ (∫ ω, R_k ω ∂μ = 0) ∧
        (∫ ω, R_k ω ^ 2 ∂μ = Real.exp (lam ^ 2 * ‖g k.1‖ ^ 2) - 1 - lam ^ 2 * ‖g k.1‖ ^ 2) ∧
        (D k : Ω → ℝ) =ᵐ[μ] fun ω ↦ Y_k ω * R_k ω := fun k ↦ by
    let a := gridPt t n k.1; let b := gridPt t n (k.1 + 1)
    have ha : 0 ≤ a := by unfold a gridPt; positivity
    have hab : a ≤ b := gridPt_mono ht0.le n (Nat.le_succ k.1)
    obtain ⟨Y_k, hYm, hYae⟩ := adapted_whiteNoiseWickExpLp hJ lam ha ψLp
    let χ : ℝ × ℝ → ℝ := fun z ↦ if a < z.1 ∧ z.1 ≤ b then (ψLp : ℝ × ℝ → ℝ) z else 0
    have hg_ae : (g k.1 : ℝ × ℝ → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure] χ :=
      timeSliceLp_sub_ae_eq hab ψLp
    have hχ := (Lp.memLp (g k.1)).ae_eq hg_ae
    have hχ_norm : ∫ z, χ z ^ 2 ∂posHalfLineSpaceTimeMeasure = ‖g k.1‖ ^ 2 := by
      rw [norm_sq_Lp]; exact integral_congr_ae (hg_ae.symm.mono fun _ hz ↦ by dsimp only; rw [hz])
    obtain ⟨G_k, hGm, hGae⟩ := hJ.causal_past b (ha.trans hab) χ hχ
      fun z hz ↦ by simp [χ, not_le.mpr hz]
    let fR : ℝ → ℝ := fun x ↦ Real.exp (lam * x - lam ^ 2 / 2 * ‖g k.1‖ ^ 2) - 1 - lam * x
    have hfR_meas : Measurable fR :=
      (((measurable_const.mul measurable_id).sub measurable_const).exp.sub measurable_const).sub
        (measurable_const.mul measurable_id)
    let R_k : Ω → ℝ := fun ω ↦ fR (G_k ω)
    have hR_ae : R_k =ᵐ[μ] fun ω ↦ fR (W χ ω) := hGae.symm.mono fun _ hω ↦ by simp [R_k, hω]
    obtain ⟨hR0_lp, hR0_mean, hR0_sq⟩ := gaussian_wick_rem_props hW lam hχ
    rw [hχ_norm] at hR0_lp hR0_mean hR0_sq
    have hind_R : ∀ Z : Ω → ℝ, Measurable[ℱ a] Z → IndepFun Z R_k μ := fun Z hZm ↦
      (((indepFun_of_indep_indicator (fun A hA ↦
        hJ.indep_future a ha χ hχ (fun z hz ↦ by simp [χ, not_lt.mpr hz]) A hA) hZm).symm).comp
        measurable_id hfR_meas).congr EventuallyEq.rfl hR_ae.symm
    have hD_ae : (D k : Ω → ℝ) =ᵐ[μ] fun ω ↦ Y_k ω * R_k ω := by
      have hW_split : W (timeSliceLp b ψLp : ℝ × ℝ → ℝ) =ᵐ[μ]
          W (timeSliceLp a ψLp : ℝ × ℝ → ℝ) + W (g k.1 : ℝ × ℝ → ℝ) :=
        (whiteNoise_congr_ae hW (Lp.memLp _) ((Lp.coeFn_sub (timeSliceLp b ψLp)
          (timeSliceLp a ψLp)).mono fun z hz ↦ by
            rw [Pi.add_apply, hz, Pi.sub_apply]; ring)).trans
          (hW.map_add _ _ (Lp.memLp _) (Lp.memLp _))
      have hnorm_split : ‖timeSliceLp b ψLp‖ ^ 2 = ‖timeSliceLp a ψLp‖ ^ 2 + ‖g k.1‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm, inner_timeSliceLp_of_le hab]; ring
      let Jk : Lp ℝ 2 μ := (IsLineWalshIntegralFor.toLinearIsometry hJ)
        ⟨spaceTimeTensorLp (g k.1) (M (gridPt t n k.1)), hterm_mem k⟩
      filter_upwards [Lp.coeFn_sub (M b - M a) (lam • Jk), Lp.coeFn_sub (M b) (M a),
        Lp.coeFn_smul lam Jk,
        whiteNoiseWickExpLp_coeFn_ae hW lam (timeSliceLp b ψLp),
        whiteNoiseWickExpLp_coeFn_ae hW lam (timeSliceLp a ψLp),
        (slab_tensor_mem_predictable hJ lam ha hab ((hgpt_le k).trans htT) ψLp).2,
        hYae, hW_split, (whiteNoise_congr_ae hW (Lp.memLp _) hg_ae).trans hGae]
        with ω h1 h2 h3 hMb hMa hJs hY hWs hWG
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, hJs,
        hMb, hWs, Pi.add_apply, hnorm_split, ← hY, hMa, hWG]
      dsimp only [R_k, fR]
      rw [show Real.exp (lam * (W (timeSliceLp a ψLp : ℝ × ℝ → ℝ) ω + G_k ω) -
          lam ^ 2 / 2 * (‖timeSliceLp a ψLp‖ ^ 2 + ‖g k.1‖ ^ 2)) =
          Real.exp (lam * W (timeSliceLp a ψLp : ℝ × ℝ → ℝ) ω -
            lam ^ 2 / 2 * ‖timeSliceLp a ψLp‖ ^ 2) *
          Real.exp (lam * G_k ω - lam ^ 2 / 2 * ‖g k.1‖ ^ 2) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    refine ⟨Y_k, R_k, hYm, (Lp.memLp (M a)).ae_eq hYae, hYae,
      (hYm.mono (ℱ.mono hab) le_rfl).mul (hfR_meas.comp hGm), hind_R Y_k hYm, hind_R,
      hR0_lp.ae_eq hR_ae.symm, (integral_congr_ae hR_ae).trans hR0_mean,
      (integral_congr_ae (hR_ae.mono fun _ hω ↦ by dsimp only; rw [hω])).trans hR0_sq, hD_ae⟩
  have hD_orth : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), i ≠ j → ⟪D i, D j⟫ = 0 := by
    intro i _ j _ hij
    suffices ∀ p q : Fin (n + 1), p.1 < q.1 → ⟪D p, D q⟫ = 0 by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact this i j hlt
      · rw [real_inner_comm]; exact this j i hlt
    intro p q hpq
    obtain ⟨Yp, Rp, _, _, _, hpm, _, _, _, _, _, hDp⟩ := hD_info p
    obtain ⟨Yq, Rq, hYqm, _, _, _, _, hindq, hRq2, hRq0, _, hDq⟩ := hD_info q
    have hZm : Measurable[ℱ (gridPt t n q.1)] (fun ω ↦ (Yp ω * Rp ω) * Yq ω) :=
      (hpm.mono (ℱ.mono (gridPt_mono ht0.le n (Nat.succ_le_of_lt hpq))) le_rfl).mul hYqm
    have hae : (fun ω ↦ inner ℝ (D p ω) (D q ω)) =ᵐ[μ] fun ω ↦ ((Yp ω * Rp ω) * Yq ω) * Rq ω := by
      filter_upwards [hDp, hDq] with ω hp hq
      rw [RCLike.inner_apply, conj_trivial, hp, hq]; ring
    rw [L2.inner_def, integral_congr_ae hae, (hindq _ hZm).integral_fun_mul_eq_mul_integral
      (hZm.mono (ℱ.le _) le_rfl).aestronglyMeasurable hRq2.aestronglyMeasurable, hRq0, mul_zero]
  rw [htele, norm_sq_sum_of_orthog _ _ hD_orth]
  calc ∑ k : Fin (n + 1), ‖D k‖ ^ 2
      ≤ ∑ _k : Fin (n + 1), Real.exp (lam ^ 2 * t * v) *
          (Real.exp (lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ) * v)) - 1 -
            lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ) * v)) := Finset.sum_le_sum fun k _ ↦ by
        obtain ⟨Yk, Rk, _, hYk2, hYae, _, hind, _, hRk2, _, hRk_sq, hDk⟩ := hD_info k
        have hDk_sq : ‖D k‖ ^ 2 = (∫ ω, Yk ω ^ 2 ∂μ) * (∫ ω, Rk ω ^ 2 ∂μ) := by
          have h1 : ∫ ω, (D k : Ω → ℝ) ω ^ 2 ∂μ = ∫ ω, Yk ω ^ 2 * Rk ω ^ 2 ∂μ :=
            integral_congr_ae (hDk.mono fun ω hω ↦ by
              change (D k : Ω → ℝ) ω ^ 2 = Yk ω ^ 2 * Rk ω ^ 2; rw [hω, mul_pow])
          rw [norm_sq_Lp, h1]
          simpa only [Function.comp_apply, id_eq] using
            (hind.comp (measurable_id.pow_const 2)
              (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
              hYk2.integrable_sq.aestronglyMeasurable hRk2.integrable_sq.aestronglyMeasurable
        have hYk_sq : ∫ ω, Yk ω ^ 2 ∂μ = ‖M (gridPt t n k.1)‖ ^ 2 := by
          rw [norm_sq_Lp]
          exact integral_congr_ae (hYae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
        rw [hDk_sq, hYk_sq, hRk_sq]
        have hgn_le : ‖g k.1‖ ^ 2 ≤ t / ((n + 1 : ℕ) : ℝ) * v := by
          simpa only [gridPt_sub] using norm_sq_timeSliceLp_sub_le hψ hbound
            (by unfold gridPt; positivity) (gridPt_mono ht0.le n (Nat.le_succ k.1)) (hgpt_le k)
        have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
            Real.exp x - 1 - x ≤ Real.exp y - 1 - y := fun x y hx hxy ↦ by
          have := Real.add_one_le_exp (y - x); have := Real.one_le_exp hx
          have : Real.exp y = Real.exp x * Real.exp (y - x) := by
            rw [← Real.exp_add]; congr 1; ring
          nlinarith
        exact mul_le_mul (hM_le _) (hmono _ _ (by positivity) (by nlinarith [sq_nonneg lam]))
          (by linarith [Real.add_one_le_exp (lam ^ 2 * ‖g k.1‖ ^ 2)]) (Real.exp_pos _).le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Hilbert-space Doléans–Dade Walsh integral identity**: for any causal space-time white-noise
Walsh integral `hJ : IsLineWalshIntegralFor μ ℱ T W J`, time `0 < t ≤ T`, coupling `lam : ℝ`, and
kernel `ψ ∈ L²((0, ∞) × ℝ)` supported on `(0, t] × ℝ` with uniform slab energy bound `v ≥ 0`,
there exists a unique predictable integrand `U : lineWalshPredictableSubspace μ ℱ T` such that:
1. $\mathcal{E}_\lambda(\psi) - 1 = \lambda\,\mathcal{J}(U)$ in $L^2(\mu)$,
2. $\langle U, \varphi \otimes \xi \rangle = \int \varphi(z)\psi(z)
   \langle \mathcal{E}_\lambda(\psi \mathbf{1}_{r \le z_1}), \xi \rangle\,\mathrm{d}z$ for all
   $\varphi \in L^2((0, \infty) \times \mathbb{R})$ and $\xi \in L^2(\mu)$, and
3. $\|U\|^2 \le t v \exp(\lambda^2 t v)$. -/
theorem exists_doleansDade_predictable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (lam : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 t → ψ z = 0) {v : ℝ} (hv : 0 ≤ v)
    (hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      ∫ z in Ioc a b ×ˢ (univ : Set ℝ), ψ z ^ 2 ∂posHalfLineSpaceTimeMeasure ≤ (b - a) * v) :
    ∃! U : lineWalshPredictableSubspace μ ℱ T,
      (whiteNoiseWickExpLp hJ.whiteNoise lam (hψ.toLp ψ) -
          (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) =
        lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) U) ∧
      (∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
        ⟪(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫ =
        ∫ z, (φ : ℝ × ℝ → ℝ) z * ψ z *
          ⟪whiteNoiseWickExpLp hJ.whiteNoise lam (timeSliceLp z.1 (hψ.toLp ψ)), ξ⟫
          ∂posHalfLineSpaceTimeMeasure) ∧
      ‖(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 ≤
        t * v * Real.exp (lam ^ 2 * t * v) := by
  let hW := hJ.whiteNoise; let ψLp := hψ.toLp ψ
  let M : ℝ → Lp ℝ 2 μ := fun s ↦ whiteNoiseWickExpLp hW lam (timeSliceLp s ψLp)
  let g : ℕ → ℕ → Lp ℝ 2 posHalfLineSpaceTimeMeasure :=
    fun n k ↦ timeSliceLp (gridPt t n (k + 1)) ψLp - timeSliceLp (gridPt t n k) ψLp
  have hgpt_le : ∀ (n : ℕ) (k : Fin (n + 1)), gridPt t n (k.1 + 1) ≤ t := fun n k ↦
    (gridPt_mono ht0.le n (Nat.succ_le_of_lt k.2)).trans_eq (gridPt_last t n)
  have hM_norm_le : ∀ s : ℝ, ‖M s‖ ^ 2 ≤ Real.exp (lam ^ 2 * t * v) := fun s ↦ by
    have hψ_le : ‖ψLp‖ ^ 2 ≤ t * v := by
      have h := norm_sq_timeSliceLp_sub_le hψ hbound le_rfl ht0.le le_rfl
      rwa [timeSliceLp_of_nonpos le_rfl, sub_zero, timeSliceLp_eq_self_of_support le_rfl hψ hsupp,
        sub_zero] at h
    rw [norm_sq_whiteNoiseWickExpLp]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_timeSliceLp_le s ψLp) 2
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
  have hterm_mem : ∀ (n : ℕ) (k : Fin (n + 1)),
      spaceTimeTensorLp (g n k.1) (M (gridPt t n k.1)) ∈ lineWalshPredictableSubspace μ ℱ T :=
    fun n k ↦ (slab_tensor_mem_predictable hJ lam (by unfold gridPt; positivity)
      (gridPt_mono ht0.le n (Nat.le_succ k.1)) ((hgpt_le n k).trans htT) ψLp).1
  let U_seq : ℕ → lineWalshPredictableSubspace μ ℱ T := fun n ↦
    ∑ k : Fin (n + 1), ⟨spaceTimeTensorLp (g n k.1) (M (gridPt t n k.1)), hterm_mem n k⟩
  have hU_val : ∀ n : ℕ, (U_seq n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) =
      doleansDadeApprox hW t lam ψLp n := fun n ↦ by simp [U_seq, doleansDadeApprox, g, M]
  have hU_cauchy : CauchySeq U_seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ t * v * Real.exp (lam ^ 2 * t * v) *
        (Real.exp (lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ)) * v) - 1)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ)) * v) - 1)
          atTop (𝓝 0) := by
        simpa [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp
          (by simpa using (hdiv.const_mul (lam ^ 2)).mul_const v)).sub
          (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hexp.const_mul (t * v * Real.exp (lam ^ 2 * t * v))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2 (ε ^ 2) (sq_pos_of_pos hε))
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    have hmax : max (t / ((n + 1 : ℕ) : ℝ)) (t / ((m + 1 : ℕ) : ℝ)) ≤ t / ((N + 1 : ℕ) : ℝ) :=
      max_le
        (div_le_div_of_nonneg_left ht0.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn))
        (div_le_div_of_nonneg_left ht0.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))
    have hdiff : ‖(U_seq n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) -
        (U_seq m : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 ≤
        t * v * Real.exp (lam ^ 2 * t * v) *
          (Real.exp (lam ^ 2 * max (t / ((n + 1 : ℕ) : ℝ)) (t / ((m + 1 : ℕ) : ℝ)) * v) - 1) := by
      rw [hU_val n, hU_val m]
      exact doleansDade_diff_norm_sq_le hW ht0 lam hψ hsupp hv hbound n m
    have hsq : ‖(U_seq n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) -
        (U_seq m : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 < ε ^ 2 :=
      hdiff.trans_lt ((mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (sq_nonneg lam)) hv)) 1)
        (by positivity)).trans_lt (hN N le_rfl))
    nlinarith [norm_nonneg ((U_seq n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) -
      (U_seq m : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)))]
  have hcomplete : CompleteSpace (lineWalshPredictableSubspace μ ℱ T) := by
    rw [lineWalshPredictableSubspace_def]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  have hU_lim_coe : Tendsto (fun n ↦ (U_seq n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)))
      atTop (𝓝 (U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))) :=
    continuous_subtype_val.continuousAt.tendsto.comp hU_lim
  have hU_norm_bound : ‖(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 ≤
      t * v * Real.exp (lam ^ 2 * t * v) := by
    refine le_of_tendsto ((continuous_norm.pow 2).continuousAt.tendsto.comp hU_lim_coe)
      (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply, Pi.pow_apply]
    rw [hU_val n, doleansDadeApprox, norm_sq_sum_of_orthog]
    · calc ∑ k : Fin (n + 1), ‖spaceTimeTensorLp (g n k.1) (M (gridPt t n k.1))‖ ^ 2
          = ∑ k : Fin (n + 1), ‖g n k.1‖ ^ 2 * ‖M (gridPt t n k.1)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [← real_inner_self_eq_norm_sq, inner_spaceTimeTensorLp,
                real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        _ ≤ ∑ _k : Fin (n + 1), (t / ((n + 1 : ℕ) : ℝ) * v) * Real.exp (lam ^ 2 * t * v) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul ((norm_sq_timeSliceLp_sub_le hψ hbound
              (by unfold gridPt; positivity) (gridPt_mono ht0.le n (Nat.le_succ k.1))
              (hgpt_le n k)).trans_eq (by rw [gridPt_sub])) (hM_norm_le _) (sq_nonneg _)
              (by positivity)
        _ = t * v * Real.exp (lam ^ 2 * t * v) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    · intro i _ j _ hij
      rw [inner_spaceTimeTensorLp]
      suffices ⟪g n i.1, g n j.1⟫ = 0 by rw [this, zero_mul]
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [timeSliceLp_sub_ae_eq (gridPt_mono ht0.le n (Nat.le_succ i.1)) ψLp,
        timeSliceLp_sub_ae_eq (gridPt_mono ht0.le n (Nat.le_succ j.1)) ψLp] with z hi hj
      rw [RCLike.inner_apply, conj_trivial, hi, hj]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have := gridPt_mono ht0.le n (Nat.succ_le_of_lt hlt)
        by_cases h1 : gridPt t n i.1 < z.1 ∧ z.1 ≤ gridPt t n (i.1 + 1)
        · simp [h1, show ¬ gridPt t n j.1 < z.1 by linarith]
        · simp [h1]
      · have := gridPt_mono ht0.le n (Nat.succ_le_of_lt hlt)
        by_cases h1 : gridPt t n j.1 < z.1 ∧ z.1 ≤ gridPt t n (j.1 + 1)
        · simp [h1, show ¬ gridPt t n i.1 < z.1 by linarith]
        · simp [h1]
  have hU_ident : whiteNoiseWickExpLp hW lam ψLp - (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) =
      lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) U := by
    have hrem : Tendsto (fun n ↦ ‖whiteNoiseWickExpLp hW lam ψLp -
        (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) -
        lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) (U_seq n)‖ ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun n ↦ doleansDade_rem_norm_sq_le hJ ht0 htT lam hψ hsupp hbound n (U_seq n)
          (hU_val n))
        (squeeze_zero (fun n ↦ mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
          (by linarith [Real.add_one_le_exp (lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ) * v))])))
          (fun n ↦ by
            let x := lam ^ 2 * (t / ((n + 1 : ℕ) : ℝ) * v)
            have hx0 : 0 ≤ x := by dsimp only [x]; positivity
            have hxt : x ≤ lam ^ 2 * t * v := by
              dsimp only [x]; rw [mul_assoc (lam ^ 2) t v]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (div_le_self ht0.le (by exact_mod_cast Nat.succ_pos n)) hv) (sq_nonneg lam)
            have hexp_q : Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
              have h1 := Real.add_one_le_exp (-x)
              have h2 : Real.exp x * Real.exp (-x) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              have h3 : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith [Real.exp_pos x, h1, h2]
              nlinarith [hx0, h3]
            have h5 := hexp_q.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr hxt) (sq_nonneg x))
            have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hx_sq : ((n + 1 : ℕ) : ℝ) * x ^ 2 =
                (lam ^ 2 * t * v) ^ 2 / ((n + 1 : ℕ) : ℝ) := by dsimp only [x]; field_simp
            calc ((n + 1 : ℕ) : ℝ) * (Real.exp (lam ^ 2 * t * v) * (Real.exp x - 1 - x))
                ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp (lam ^ 2 * t * v) *
                    (x ^ 2 * Real.exp (lam ^ 2 * t * v))) := by gcongr
              _ = Real.exp (lam ^ 2 * t * v) * Real.exp (lam ^ 2 * t * v) *
                    (((n + 1 : ℕ) : ℝ) * x ^ 2) := by ring
              _ = Real.exp (lam ^ 2 * t * v) * Real.exp (lam ^ 2 * t * v) *
                    (lam ^ 2 * t * v) ^ 2 / ((n + 1 : ℕ) : ℝ) := by rw [hx_sq]; ring)
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))))
    have hsub0 : Tendsto
        (fun n ↦ lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) (U_seq n)) atTop
        (𝓝 (whiteNoiseWickExpLp hW lam ψLp - (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hrem).congr
        fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [← norm_neg, neg_sub, Real.sqrt_sq (norm_nonneg _)]
    exact tendsto_nhds_unique hsub0
      (((IsLineWalshIntegralFor.toLinearIsometry hJ).continuous.continuousAt.tendsto.comp
        hU_lim).const_smul lam)
  have hU_inner : ∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
      ⟪(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫ =
      ∫ z, (φ : ℝ × ℝ → ℝ) z * ψ z * ⟪M z.1, ξ⟫ ∂posHalfLineSpaceTimeMeasure := fun φ ξ ↦ by
    have hlim_lhs : Tendsto (fun n ↦ ⟪(U_seq n : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)),
        spaceTimeTensorLp φ ξ⟫) atTop
        (𝓝 ⟪(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hU_lim_coe
    have hstep_eq : ∀ n : ℕ, ⟪(U_seq n : Lp ℝ 2 _), spaceTimeTensorLp φ ξ⟫ =
        ∫ z, (φ : ℝ × ℝ → ℝ) z * ψ z * ⟪M (stepPrev t n z.1), ξ⟫
          ∂posHalfLineSpaceTimeMeasure := fun n ↦ by
      let Un : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) := U_seq n
      change ⟪Un, spaceTimeTensorLp φ ξ⟫ = _; rw [L2.inner_def]
      have hae : (fun p : (ℝ × ℝ) × Ω ↦ inner ℝ (Un p) ((spaceTimeTensorLp φ ξ : _ → ℝ) p))
          =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] fun p ↦ (φ : ℝ × ℝ → ℝ) p.1 * ψ p.1 *
            ((ξ : Ω → ℝ) p.2 * (M (stepPrev t n p.1.1) : Ω → ℝ) p.2) := by
        have hUn_ae : (Un : (ℝ × ℝ) × Ω → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
            fun p ↦ ψ p.1 * (M (stepPrev t n p.1.1) : Ω → ℝ) p.2 := by
          dsimp only [Un]; rw [hU_val n]; exact doleansDade_seq_ae hW ht0 lam hψ hsupp n
        filter_upwards [spaceTimeTensorLp_ae_eq φ ξ, hUn_ae] with p h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
      have hint_in : Integrable (fun p : (ℝ × ℝ) × Ω ↦
          inner ℝ (Un p) ((spaceTimeTensorLp φ ξ : _ → ℝ) p))
          (posHalfLineSpaceTimeMeasure.prod μ) :=
        ((Lp.memLp Un).integrable_mul (Lp.memLp (spaceTimeTensorLp φ ξ))).congr
          (.of_forall fun p ↦ by
            dsimp only [Pi.mul_apply]; rw [RCLike.inner_apply, conj_trivial]; ring)
      rw [integral_congr_ae hae, integral_prod _ (hint_in.congr hae)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only; rw [integral_const_mul, L2.inner_def]
      refine congrArg ((φ : ℝ × ℝ → ℝ) z * ψ z * ·) (integral_congr_ae (.of_forall fun ω ↦ ?_))
      dsimp only; rw [RCLike.inner_apply, conj_trivial]
    have hcont_inner : Continuous (fun s : ℝ ↦ ⟪M s, ξ⟫) :=
      (continuous_id.inner continuous_const).comp
        ((continuous_whiteNoiseWickExpLp hW lam).comp (continuous_timeSliceLp ψLp))
    have hstep_meas : ∀ n : ℕ, Measurable (fun z : ℝ × ℝ ↦ stepPrev t n z.1) := fun n ↦
      Finset.measurable_sum _ fun _ _ ↦ Measurable.ite
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const)) measurable_const measurable_const
    have hlim_rhs : Tendsto (fun n ↦ ∫ z, (φ : ℝ × ℝ → ℝ) z * ψ z * ⟪M (stepPrev t n z.1), ξ⟫
          ∂posHalfLineSpaceTimeMeasure) atTop
        (𝓝 (∫ z, (φ : ℝ × ℝ → ℝ) z * ψ z * ⟪M z.1, ξ⟫ ∂posHalfLineSpaceTimeMeasure)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z ↦ |(φ : ℝ × ℝ → ℝ) z * ψ z| * (Real.exp (lam ^ 2 / 2 * t * v) * ‖ξ‖))
        (fun n ↦ ((Lp.memLp φ).aestronglyMeasurable.mul hψ.aestronglyMeasurable).mul
          (hcont_inner.measurable.comp (hstep_meas n)).aestronglyMeasurable)
        (((Lp.memLp φ).integrable_mul hψ).norm.mul_const _) (fun n ↦ .of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ξ))) (abs_nonneg _)
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact (Real.sqrt_le_sqrt (hM_norm_le _)).trans_eq
            (by rw [← Real.exp_half]; congr 1; ring)) (.of_forall fun z ↦ ?_)
      by_cases hz : z.1 ∈ Ioc 0 t
      · refine (hcont_inner.continuousAt.tendsto.comp
          (tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ z.1 - t / ((n + 1 : ℕ) : ℝ))
            (h := fun _ ↦ z.1) (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))))
            tendsto_const_nhds (fun n ↦ by linarith [(stepPrev_spec ht0 hz n).2.2])
            (fun n ↦ (stepPrev_spec ht0 hz n).2.1.le))).const_mul _
      · simp [hsupp z hz]
    simp_rw [hstep_eq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  refine ⟨U, ⟨hU_ident, hU_inner, hU_norm_bound⟩, fun V hV ↦ Subtype.ext ?_⟩
  exact ext_of_inner_spaceTimeTensorLp fun φ ξ ↦ (hV.2.1 φ ξ).trans (hU_inner φ ξ).symm

/-- Under standard Lean axioms, non-vacuity witness for `exists_doleansDade_predictable` on a
`[Nontrivial]` canonical
causal white-noise space with $T = t = \lambda = 1$ and the indicator kernel
$\psi = \mathbf{1}_{(0, 1] \times [0, 1]}$. -/
theorem exists_doleansDade_predictable_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
      (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (hJ : IsLineWalshIntegralFor μ ℱ 1 W J) (ψ : ℝ × ℝ → ℝ)
      (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) (U : lineWalshPredictableSubspace μ ℱ 1),
      (whiteNoiseWickExpLp hJ.whiteNoise 1 (hψ.toLp ψ) -
          (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) =
        (1 : ℝ) • (IsLineWalshIntegralFor.toLinearIsometry hJ) U) ∧
      ‖(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 ≤ Real.exp 1 ∧
      0 < ‖hψ.toLp ψ‖ := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let ψ : ℝ × ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hS_vol : posHalfLineSpaceTimeMeasure S = 1 := by
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
      Real.volume_Ioc, Real.volume_Icc]; norm_num
  have hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℝ) (Or.inr (by rw [hS_vol]; simp))
  have hsq : (fun z ↦ ψ z ^ 2) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; by_cases hz : z ∈ S <;> simp [ψ, hz]
  obtain ⟨U, ⟨hident, _, hnorm⟩, _⟩ := exists_doleansDade_predictable hJ zero_lt_one le_rfl 1 hψ
    (fun z hz ↦ Set.indicator_of_notMem (fun (hm : z ∈ S) ↦ hz hm.1) _) zero_le_one
    fun a b ha hab hb1 ↦ by
      rw [hsq, integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply hS_meas,
        show S ∩ (Ioc a b ×ˢ (univ : Set ℝ)) = Ioc a b ×ˢ Icc (0 : ℝ) 1 by
          rw [prod_inter_prod, inter_univ, Ioc_inter_Ioc, max_eq_right ha, min_eq_right hb1],
        posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)),
        Real.volume_Ioc, Real.volume_Icc]
      simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hψ_pos : 0 < ‖hψ.toLp ψ‖ := by
    have h1 : ‖hψ.toLp ψ‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_integral_sq hψ, hsq, integral_indicator hS_meas, setIntegral_const,
        Measure.real_def, hS_vol]; simp
    nlinarith [norm_nonneg (hψ.toLp ψ)]
  exact ⟨Ω, hnt, mΩ, μ, hprob, ℱ, W, J, hJ, ψ, hψ, U, hident, by simpa using hnorm, hψ_pos⟩

end DoleansDadeIdentity

end ProbabilityTheory.SheCore
