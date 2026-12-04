module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smooth Gauge Regularization of Symmetric Anisotropic Norms

Let `E` be a finite-dimensional real inner product space of dimension `n = Module.finrank ℝ E`.
To establish sharp geometric inequalities for arbitrary (possibly non-smooth, crystalline)
anisotropic norms `H : E → ℝ` without imposing `C²` or uniform-convexity hypotheses, this module
constructs the linear-operator mollification `PaperLib.AnisotropicBV.smoothAnisotropicNorm H δ`
and proves that for small `δ > 0` it preserves positive `1`-homogeneity, subadditivity, positive
definiteness, and symmetry while gaining `C^∞` smoothness on `E \ {0}`, quantitative uniform
Lipschitz and multiplicative approximation to `H`, convergence of unit Wulff volumes, and
pointwise Euler and dual-norm eikonal identities away from the origin.

## Main declarations

* `PaperLib.AnisotropicBV.smoothAnisotropicNorm`,
  `PaperLib.AnisotropicBV.smoothAnisotropicNorm_def`,
  `PaperLib.AnisotropicBV.smoothAnisotropicNorm_of_finrank_eq_zero`,
  `PaperLib.AnisotropicBV.smoothAnisotropicNorm_of_nonpos`,
  `PaperLib.AnisotropicBV.smoothAnisotropicNorm_zero`,
  `PaperLib.AnisotropicBV.smoothAnisotropicNorm_neg`: linear-perturbation convolution
  regularization `H_δ` of an anisotropic gauge `H : E → ℝ`.
* `PaperLib.AnisotropicBV.isAnisotropicNorm_smoothAnisotropicNorm`,
  `PaperLib.AnisotropicBV.isSymmetricAnisotropicNorm_smoothAnisotropicNorm`: for
  `δ < 1 / (2 * finrank ℝ E + 1)`, `smoothAnisotropicNorm H δ` is an anisotropic norm (and
  symmetric whenever `H` is symmetric).
* `PaperLib.AnisotropicBV.exists_abs_smoothAnisotropicNorm_sub_le`,
  `PaperLib.AnisotropicBV.exists_mul_le_smoothAnisotropicNorm_and_le`,
  `PaperLib.AnisotropicBV.tendsto_unitWulffVolume_smoothAnisotropicNorm`: uniform linear error
  bound `|H_δ ξ - H ξ| ≤ L * δ * ‖ξ‖`, multiplicative gauge sandwich
  `(1 - K * δ) * H ξ ≤ H_δ ξ ≤ (1 + K * δ) * H ξ`, and convergence
  `unitWulffVolume (H_δ) → unitWulffVolume H` as `δ → 0⁺`.
* `PaperLib.AnisotropicBV.contDiffOn_smoothAnisotropicNorm`,
  `PaperLib.AnisotropicBV.contDiffAt_smoothAnisotropicNorm`,
  `PaperLib.AnisotropicBV.contDiffOn_gradient_smoothAnisotropicNorm`,
  `PaperLib.AnisotropicBV.differentiableAt_smoothAnisotropicNorm`,
  `PaperLib.AnisotropicBV.inner_gradient_smoothAnisotropicNorm_self`,
  `PaperLib.AnisotropicBV.dualNorm_gradient_smoothAnisotropicNorm`: `C^∞` regularity of `H_δ` and
  `∇H_δ` on `E \ {0}`, together with Euler's homogeneous relation and the dual-norm eikonal
  identity at every `ξ ≠ 0`.
-/

public section

namespace PaperLib.AnisotropicBV

open TauCeti MeasureTheory Filter Metric Set Module
open scoped Topology ContDiff NNReal RealInnerProductSpace

/-! ### 1. Smooth homogeneous approximation of symmetric anisotropic norms -/

private noncomputable abbrev unitBump (E : Type*) [NormedAddCommGroup E]
    {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : E) :=
  { rIn := δ / 2
    rOut := δ
    rIn_pos := half_pos hδ
    rIn_lt_rOut := half_lt_self hδ }

section SmoothGaugeApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear-operator convolution regularization `H_δ` of a gauge `H : E → ℝ`: when
`Module.finrank ℝ E ≠ 0` and `0 < δ`, `smoothAnisotropicNorm H δ ξ` integrates
`(∏ i, ρ_δ (y i)) * H (ξ + ∑ i, ⟪ξ, e_i⟫ • y i)` over `y : Fin (finrank ℝ E) → E`, where `(e_i)` is
`stdOrthonormalBasis ℝ E` and `ρ_δ` is a smooth nonnegative normalized bump supported in
`Metric.ball 0 δ`; otherwise it equals `H ξ`. -/
noncomputable def smoothAnisotropicNorm (H : E → ℝ) (δ : ℝ) (ξ : E) : ℝ :=
  if h : finrank ℝ E ≠ 0 ∧ 0 < δ then
    let b := stdOrthonormalBasis ℝ E
    let φ : ContDiffBump (0 : E) :=
      { rIn := δ / 2, rOut := δ, rIn_pos := half_pos h.2, rIn_lt_rOut := half_lt_self h.2 }
    ∫ y : Fin (finrank ℝ E) → E,
      (∏ i, φ.normed (volume : Measure E) (y i)) * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i)
  else
    H ξ

/-- Definitional unfolding of `PaperLib.AnisotropicBV.smoothAnisotropicNorm`. -/
theorem smoothAnisotropicNorm_def (H : E → ℝ) (δ : ℝ) (ξ : E) :
    smoothAnisotropicNorm H δ ξ =
      if h : finrank ℝ E ≠ 0 ∧ 0 < δ then
        let b := stdOrthonormalBasis ℝ E
        let φ : ContDiffBump (0 : E) :=
          { rIn := δ / 2, rOut := δ, rIn_pos := half_pos h.2, rIn_lt_rOut := half_lt_self h.2 }
        ∫ y : Fin (finrank ℝ E) → E,
          (∏ i, φ.normed (volume : Measure E) (y i)) * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i)
      else
        H ξ := (rfl)

/-- In dimension `0`, `smoothAnisotropicNorm H δ` coincides with `H`. -/
theorem smoothAnisotropicNorm_of_finrank_eq_zero (h0 : finrank ℝ E = 0) (H : E → ℝ) (δ : ℝ)
    (ξ : E) : smoothAnisotropicNorm H δ ξ = H ξ := by
  simp [smoothAnisotropicNorm_def, h0]

/-- For `δ ≤ 0`, `smoothAnisotropicNorm H δ` coincides with `H`. -/
@[simp]
theorem smoothAnisotropicNorm_of_nonpos (H : E → ℝ) {δ : ℝ} (hδ : δ ≤ 0) (ξ : E) :
    smoothAnisotropicNorm H δ ξ = H ξ := by
  rw [smoothAnisotropicNorm_def, dite_eq_right_iff]
  rintro ⟨_, hpos⟩
  exact absurd hpos (not_lt.mpr hδ)

private lemma smoothAnisotropicNorm_of_pos (H : E → ℝ) (hn : finrank ℝ E ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (ξ : E) :
    smoothAnisotropicNorm H δ ξ =
      ∫ y : Fin (finrank ℝ E) → E,
        (∏ i, (unitBump E hδ).normed (volume : Measure E) (y i)) *
          H (ξ + ∑ i, ⟪ξ, stdOrthonormalBasis ℝ E i⟫ • y i) := by
  simp [smoothAnisotropicNorm_def, hn, hδ, unitBump]

private lemma integral_prod_unitBump_normed {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) :
    (∫ y : ι → E, ∏ i, (unitBump E hδ).normed (volume : Measure E) (y i)) = 1 := by
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow, (unitBump E hδ).integral_normed, one_pow]

private lemma prod_unitBump_normed_nonneg {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (y : ι → E) :
    0 ≤ ∏ i, (unitBump E hδ).normed (volume : Measure E) (y i) :=
  Finset.prod_nonneg fun i _ ↦ (unitBump E hδ).nonneg_normed (y i)

private lemma prod_unitBump_normed_eq_zero_of_exists_ge {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ : 0 < δ) {y : ι → E} {i : ι} (hi : δ ≤ ‖y i‖) :
    (∏ j, (unitBump E hδ).normed (volume : Measure E) (y j)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_contra hne
  have hmem : y i ∈ Function.support ((unitBump E hδ).normed (volume : Measure E)) := hne
  rw [(unitBump E hδ).support_normed_eq, unitBump, mem_ball, dist_zero_right] at hmem
  exact not_lt_of_ge hi hmem

private lemma hasCompactSupport_prod_unitBump_normed {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ : 0 < δ) :
    HasCompactSupport (fun y : ι → E ↦
      ∏ i, (unitBump E hδ).normed (volume : Measure E) (y i)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ι → E) δ) fun y hy ↦ ?_
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hδ.le]
  intro i
  by_contra hlt
  exact hy (prod_unitBump_normed_eq_zero_of_exists_ge hδ (le_of_not_ge hlt))

private lemma integrable_prod_unitBump_normed_mul {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {G : (ι → E) → ℝ} (hG : Continuous G) :
    Integrable (fun y : ι → E ↦
      (∏ i, (unitBump E hδ).normed (volume : Measure E) (y i)) * G y) := by
  have hw_cont : Continuous (fun y : ι → E ↦
      ∏ i, (unitBump E hδ).normed (volume : Measure E) (y i)) :=
    continuous_finsetProd _ fun i _ ↦
      (unitBump E hδ).continuous_normed.comp (continuous_apply i)
  exact (hw_cont.mul hG).integrable_of_hasCompactSupport
    (hasCompactSupport_prod_unitBump_normed hδ).mul_right

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_perturbedGauge {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (ξ : E) :
    Continuous (fun y : Fin (finrank ℝ E) → E ↦
      H (ξ + ∑ i, ⟪ξ, stdOrthonormalBasis ℝ E i⟫ • y i)) :=
  hH.continuous.comp (continuous_const.add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.smul (continuous_apply i)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_perturbation_le {δ : ℝ} (ξ : E) {y : Fin (finrank ℝ E) → E}
    (hy : ∀ i, ‖y i‖ < δ) :
    ‖∑ i, ⟪ξ, stdOrthonormalBasis ℝ E i⟫ • y i‖ ≤ (finrank ℝ E : ℝ) * δ * ‖ξ‖ := by
  let b := stdOrthonormalBasis ℝ E
  calc ‖∑ i, ⟪ξ, b i⟫ • y i‖
      ≤ ∑ i, ‖⟪ξ, b i⟫ • y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), ‖ξ‖ * δ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
        have hinner : |⟪ξ, b i⟫| ≤ ‖ξ‖ := by
          calc |⟪ξ, b i⟫| ≤ ‖ξ‖ * ‖b i‖ := abs_real_inner_le_norm ξ (b i)
            _ = ‖ξ‖ := by rw [hb1, mul_one]
        exact mul_le_mul hinner (hy i).le (norm_nonneg _) (norm_nonneg ξ)
    _ = (finrank ℝ E : ℝ) * δ * ‖ξ‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- For any anisotropic norm `H`, `smoothAnisotropicNorm H δ 0 = 0`. -/
@[simp]
theorem smoothAnisotropicNorm_zero {H : E → ℝ} (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    (δ : ℝ) : smoothAnisotropicNorm H δ 0 = 0 := by
  rw [smoothAnisotropicNorm_def]
  split_ifs with h
  · simp [hH.map_zero]
  · exact hH.map_zero

/-- Evenness `H (-w) = H w` passes directly to `smoothAnisotropicNorm H δ` for every `δ : ℝ`. -/
theorem smoothAnisotropicNorm_neg {H : E → ℝ} (hEven : ∀ w, H (-w) = H w) (δ : ℝ) (ξ : E) :
    smoothAnisotropicNorm H δ (-ξ) = smoothAnisotropicNorm H δ ξ := by
  rw [smoothAnisotropicNorm_def, smoothAnisotropicNorm_def]
  split_ifs with h
  · dsimp only
    congr 1 with y
    congr 1
    have hneg : (-ξ + ∑ i, ⟪-ξ, stdOrthonormalBasis ℝ E i⟫ • y i) =
        -(ξ + ∑ i, ⟪ξ, stdOrthonormalBasis ℝ E i⟫ • y i) := by
      simp only [inner_neg_left, neg_smul, Finset.sum_neg_distrib, neg_add_rev]
      abel
    rw [hneg, hEven]
  · exact hEven ξ

/-- For `δ < 1 / (2 * finrank ℝ E + 1)`, `smoothAnisotropicNorm H δ` is an anisotropic norm
whenever `H` is an anisotropic norm. -/
theorem isAnisotropicNorm_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ}
    (hδ : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1)) :
    HypersurfaceRigidity.IsAnisotropicNorm (smoothAnisotropicNorm H δ) := by
  by_cases hcond : finrank ℝ E ≠ 0 ∧ 0 < δ
  · obtain ⟨hn, hδ_pos⟩ := hcond
    let b := stdOrthonormalBasis ℝ E
    let w : (Fin (finrank ℝ E) → E) → ℝ :=
      fun y ↦ ∏ i, (unitBump E hδ_pos).normed (volume : Measure E) (y i)
    have heq (ξ : E) : smoothAnisotropicNorm H δ ξ =
        ∫ y : Fin (finrank ℝ E) → E, w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) :=
      smoothAnisotropicNorm_of_pos H hn hδ_pos ξ
    refine ⟨fun ξ ↦ ?_, fun ξ h0 ↦ ?_, fun t ht ξ ↦ ?_, fun ξ η ↦ ?_⟩
    · rw [heq]
      exact integral_nonneg fun y ↦ mul_nonneg (prod_unitBump_normed_nonneg hδ_pos y) (hH.nonneg _)
    · obtain ⟨c, _, hc_pos, _, hbounds⟩ := hH.exists_bounds
      have hcoerc : c / 2 * ‖ξ‖ ≤ smoothAnisotropicNorm H δ ξ := by
        have hpt : ∀ y : Fin (finrank ℝ E) → E,
            w y * (c / 2 * ‖ξ‖) ≤ w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) := fun y ↦ by
          by_cases hy : ∀ i, ‖y i‖ < δ
          · refine mul_le_mul_of_nonneg_left ?_ (prod_unitBump_normed_nonneg hδ_pos y)
            have hnδ : (finrank ℝ E : ℝ) * δ ≤ 1 / 2 := by
              have hdenom : 0 < 2 * (finrank ℝ E : ℝ) + 1 := by positivity
              have h1 := (lt_div_iff₀ hdenom).mp hδ
              linarith
            have hpert : ‖∑ i, ⟪ξ, b i⟫ • y i‖ ≤ 1 / 2 * ‖ξ‖ :=
              (norm_perturbation_le ξ hy).trans
                (mul_le_mul_of_nonneg_right hnδ (norm_nonneg ξ))
            have htri : 1 / 2 * ‖ξ‖ ≤ ‖ξ + ∑ i, ⟪ξ, b i⟫ • y i‖ := by
              have h2 := norm_sub_le (ξ + ∑ i, ⟪ξ, b i⟫ • y i) (∑ i, ⟪ξ, b i⟫ • y i)
              rw [add_sub_cancel_right] at h2
              linarith
            calc c / 2 * ‖ξ‖ = c * (1 / 2 * ‖ξ‖) := by ring
              _ ≤ c * ‖ξ + ∑ i, ⟪ξ, b i⟫ • y i‖ := mul_le_mul_of_nonneg_left htri hc_pos.le
              _ ≤ H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) := (hbounds _).1
          · push Not at hy
            obtain ⟨i, hi⟩ := hy
            have hw0 : w y = 0 := prod_unitBump_normed_eq_zero_of_exists_ge hδ_pos hi
            simp [hw0]
        calc c / 2 * ‖ξ‖
            = (∫ y, w y) * (c / 2 * ‖ξ‖) := by rw [integral_prod_unitBump_normed hδ_pos, one_mul]
          _ = ∫ y, w y * (c / 2 * ‖ξ‖) := (integral_mul_const _ _).symm
          _ ≤ ∫ y, w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) :=
              integral_mono (integrable_prod_unitBump_normed_mul hδ_pos continuous_const)
                (integrable_prod_unitBump_normed_mul hδ_pos (continuous_perturbedGauge hH ξ)) hpt
          _ = smoothAnisotropicNorm H δ ξ := (heq ξ).symm
      rw [h0] at hcoerc
      have hnorm0 : ‖ξ‖ ≤ 0 := by nlinarith [hc_pos]
      exact norm_le_zero_iff.mp hnorm0
    · rw [heq, heq, ← integral_const_mul]
      congr 1 with y
      have hsmul : (t • ξ + ∑ i, ⟪t • ξ, b i⟫ • y i) = t • (ξ + ∑ i, ⟪ξ, b i⟫ • y i) := by
        simp only [real_inner_smul_left, mul_smul, ← Finset.smul_sum, smul_add]
      rw [hsmul, hH.map_smul_of_nonneg ht]
      ring
    · rw [heq, heq, heq, ← integral_add
        (integrable_prod_unitBump_normed_mul hδ_pos (continuous_perturbedGauge hH ξ))
        (integrable_prod_unitBump_normed_mul hδ_pos (continuous_perturbedGauge hH η))]
      refine integral_mono
        (integrable_prod_unitBump_normed_mul hδ_pos (continuous_perturbedGauge hH (ξ + η)))
        ((integrable_prod_unitBump_normed_mul hδ_pos (continuous_perturbedGauge hH ξ)).add
          (integrable_prod_unitBump_normed_mul hδ_pos (continuous_perturbedGauge hH η)))
        fun y ↦ ?_
      dsimp only [Pi.add_apply]
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (prod_unitBump_normed_nonneg hδ_pos y)
      have hadd : (ξ + η + ∑ i, ⟪ξ + η, b i⟫ • y i) =
          (ξ + ∑ i, ⟪ξ, b i⟫ • y i) + (η + ∑ i, ⟪η, b i⟫ • y i) := by
        simp only [inner_add_left, add_smul, Finset.sum_add_distrib]
        abel
      rw [hadd]
      exact hH.map_add_le _ _
  · have hsame : smoothAnisotropicNorm H δ = H := by
      ext ξ; simp [smoothAnisotropicNorm_def, hcond]
    rwa [hsame]

/-- For `δ < 1 / (2 * finrank ℝ E + 1)`, `smoothAnisotropicNorm H δ` is a symmetric anisotropic
norm whenever `H` is a symmetric anisotropic norm. -/
theorem isSymmetricAnisotropicNorm_smoothAnisotropicNorm {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) {δ : ℝ}
    (hδ : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1)) :
    IsSymmetricAnisotropicNorm (smoothAnisotropicNorm H δ) :=
  (isSymmetricAnisotropicNorm_iff _).mpr
    ⟨isAnisotropicNorm_smoothAnisotropicNorm hH.toIsAnisotropicNorm hδ,
      smoothAnisotropicNorm_neg hH.map_neg δ⟩

/-- **Uniform Lipschitz error bound for `smoothAnisotropicNorm`.** For every anisotropic norm `H`
on `E`, there exists `L > 0` independent of `δ` such that
`|smoothAnisotropicNorm H δ ξ - H ξ| ≤ L * δ * ‖ξ‖` for all `δ > 0` and `ξ : E`. -/
theorem exists_abs_smoothAnisotropicNorm_sub_le {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    ∃ L > 0, ∀ δ > 0, ∀ ξ : E, |smoothAnisotropicNorm H δ ξ - H ξ| ≤ L * δ * ‖ξ‖ := by
  obtain ⟨L₀, hL₀⟩ := exists_lipschitzWith_of_isAnisotropicNorm hH
  refine ⟨((L₀ : ℝ) + 1) * (finrank ℝ E : ℝ) + 1, by positivity, fun δ hδ ξ ↦ ?_⟩
  set L : ℝ := ((L₀ : ℝ) + 1) * (finrank ℝ E : ℝ) + 1
  by_cases hn : finrank ℝ E = 0
  · rw [smoothAnisotropicNorm_of_finrank_eq_zero hn, sub_self, abs_zero]
    positivity
  · let b := stdOrthonormalBasis ℝ E
    let w : (Fin (finrank ℝ E) → E) → ℝ :=
      fun y ↦ ∏ i, (unitBump E hδ).normed (volume : Measure E) (y i)
    have hw_int : Integrable (fun y ↦ w y * H ξ) :=
      integrable_prod_unitBump_normed_mul hδ continuous_const
    have hp_int : Integrable (fun y ↦ w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i)) :=
      integrable_prod_unitBump_normed_mul hδ (continuous_perturbedGauge hH ξ)
    have hHξ : H ξ = ∫ y, w y * H ξ := by
      rw [integral_mul_const, integral_prod_unitBump_normed hδ, one_mul]
    rw [smoothAnisotropicNorm_of_pos H hn hδ ξ]
    conv_lhs => rw [hHξ, ← integral_sub hp_int hw_int]
    calc |∫ y, (w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) - w y * H ξ)|
        = ‖∫ y, (w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) - w y * H ξ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖w y * H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) - w y * H ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, w y * ((L₀ : ℝ) * ((finrank ℝ E : ℝ) * δ * ‖ξ‖)) := by
          refine integral_mono (hp_int.sub hw_int).norm
            (integrable_prod_unitBump_normed_mul hδ continuous_const) fun y ↦ ?_
          dsimp only
          rw [← mul_sub, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (prod_unitBump_normed_nonneg hδ y)]
          by_cases hy : ∀ i, ‖y i‖ < δ
          · refine mul_le_mul_of_nonneg_left ?_ (prod_unitBump_normed_nonneg hδ y)
            have hlip : |H (ξ + ∑ i, ⟪ξ, b i⟫ • y i) - H ξ| ≤
                (L₀ : ℝ) * ‖∑ i, ⟪ξ, b i⟫ • y i‖ := by
              have hd := hL₀.dist_le_mul (ξ + ∑ i, ⟪ξ, b i⟫ • y i) ξ
              simpa [Real.dist_eq, dist_eq_norm] using hd
            exact hlip.trans (mul_le_mul_of_nonneg_left (norm_perturbation_le ξ hy) L₀.2)
          · push Not at hy
            obtain ⟨i, hi⟩ := hy
            have hw0 : w y = 0 := prod_unitBump_normed_eq_zero_of_exists_ge hδ hi
            change w y * _ ≤ _
            simp [hw0]
      _ = (L₀ : ℝ) * ((finrank ℝ E : ℝ) * δ * ‖ξ‖) := by
          rw [integral_mul_const, integral_prod_unitBump_normed hδ, one_mul]
      _ ≤ L * δ * ‖ξ‖ := by
          have hle : (L₀ : ℝ) * (finrank ℝ E : ℝ) ≤ L := by
            dsimp [L]; nlinarith [L₀.2, (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)]
          nlinarith [mul_nonneg hδ.le (norm_nonneg ξ)]

/-- **Multiplicative gauge sandwich for `smoothAnisotropicNorm`.** For every anisotropic norm `H`
on `E`, there exists `K > 0` independent of `δ` such that
`(1 - K * δ) * H ξ ≤ smoothAnisotropicNorm H δ ξ ≤ (1 + K * δ) * H ξ` for all `δ > 0` and
`ξ : E`. -/
theorem exists_mul_le_smoothAnisotropicNorm_and_le {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    ∃ K > 0, ∀ δ > 0, ∀ ξ : E,
      (1 - K * δ) * H ξ ≤ smoothAnisotropicNorm H δ ξ ∧
        smoothAnisotropicNorm H δ ξ ≤ (1 + K * δ) * H ξ := by
  obtain ⟨c, _, hc_pos, _, hbounds⟩ := hH.exists_bounds
  obtain ⟨L, hL_pos, hLip⟩ := exists_abs_smoothAnisotropicNorm_sub_le hH
  refine ⟨L / c, div_pos hL_pos hc_pos, fun δ hδ ξ ↦ ?_⟩
  have h1 : |smoothAnisotropicNorm H δ ξ - H ξ| ≤ (L / c) * δ * H ξ := by
    calc |smoothAnisotropicNorm H δ ξ - H ξ|
        ≤ L * δ * ‖ξ‖ := hLip δ hδ ξ
      _ = (L / c) * δ * (c * ‖ξ‖) := by field_simp [hc_pos.ne']
      _ ≤ (L / c) * δ * H ξ :=
          mul_le_mul_of_nonneg_left (hbounds ξ).1
            (mul_nonneg (div_nonneg hL_pos.le hc_pos.le) hδ.le)
  obtain ⟨hl, hu⟩ := abs_sub_le_iff.mp h1
  exact ⟨by linarith, by linarith⟩

/-- **Convergence of unit Wulff volumes.** As `δ → 0⁺`,
`unitWulffVolume (smoothAnisotropicNorm H δ)` converges to `unitWulffVolume H`. -/
theorem tendsto_unitWulffVolume_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    Tendsto (fun δ ↦ unitWulffVolume (smoothAnisotropicNorm H δ))
      (𝓝[>] 0) (𝓝 (unitWulffVolume H)) := by
  obtain ⟨K, hK_pos, hsand⟩ := exists_mul_le_smoothAnisotropicNorm_and_le hH
  let δ₀ : ℝ := min (1 / (2 * (finrank ℝ E : ℝ) + 1)) (1 / (2 * K))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hlow_lim : Tendsto (fun δ : ℝ ↦ unitWulffVolume H * (1 - K * δ) ^ finrank ℝ E)
      (𝓝[>] 0) (𝓝 (unitWulffVolume H)) := by
    have hcont : Continuous (fun δ : ℝ ↦ unitWulffVolume H * (1 - K * δ) ^ finrank ℝ E) :=
      continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow _)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhigh_lim : Tendsto (fun δ : ℝ ↦ unitWulffVolume H * (1 + K * δ) ^ finrank ℝ E)
      (𝓝[>] 0) (𝓝 (unitWulffVolume H)) := by
    have hcont : Continuous (fun δ : ℝ ↦ unitWulffVolume H * (1 + K * δ) ^ finrank ℝ E) :=
      continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow _)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ ⟨hδ_pos, hδ_lt⟩
    have hδ1 : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1) := hδ_lt.trans_le (min_le_left _ _)
    have hδ2 : δ < 1 / (2 * K) := hδ_lt.trans_le (min_le_right _ _)
    have ha_pos : 0 < 1 - K * δ := by
      have : K * δ < 1 / 2 := by
        have h := mul_lt_mul_of_pos_left hδ2 hK_pos
        field_simp [hK_pos.ne'] at h
        linarith
      linarith
    have hHδ := isAnisotropicNorm_smoothAnisotropicNorm hH hδ1
    have hsub : openWulffBall H 0 (1 - K * δ) ⊆ openWulffBall (smoothAnisotropicNorm H δ) 0 1 := by
      intro x hx
      rw [mem_openWulffBall, sub_zero] at hx ⊢
      have hd_le : HypersurfaceRigidity.dualNorm (smoothAnisotropicNorm H δ) x ≤
          (1 - K * δ)⁻¹ * HypersurfaceRigidity.dualNorm H x := by
        rw [HypersurfaceRigidity.dualNorm_def]
        refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hHδ x) ?_
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        have hav : (1 - K * δ) * H v ≤ 1 := (hsand δ hδ_pos v).1.trans hv
        have hcs := HypersurfaceRigidity.inner_le_dualNorm_mul hH x v
        have hmul : (1 - K * δ) * ⟪x, v⟫ ≤ HypersurfaceRigidity.dualNorm H x := by
          nlinarith [HypersurfaceRigidity.dualNorm_nonneg hH x]
        exact (le_inv_mul_iff₀ ha_pos).mpr hmul
      exact hd_le.trans_lt ((inv_mul_lt_iff₀ ha_pos).mpr (by linarith))
    rw [← volume_real_openWulffBall_of_pos hH 0 ha_pos, unitWulffVolume_def]
    exact measureReal_mono hsub (isBounded_openWulffBall hHδ 0 1).measure_lt_top.ne
  · filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ ⟨hδ_pos, hδ_lt⟩
    have hδ1 : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1) := hδ_lt.trans_le (min_le_left _ _)
    have hb_pos : 0 < 1 + K * δ := by positivity
    have hHδ := isAnisotropicNorm_smoothAnisotropicNorm hH hδ1
    have hsub : openWulffBall (smoothAnisotropicNorm H δ) 0 1 ⊆ openWulffBall H 0 (1 + K * δ) := by
      intro x hx
      rw [mem_openWulffBall, sub_zero] at hx ⊢
      have hd_le : HypersurfaceRigidity.dualNorm H x ≤
          (1 + K * δ) * HypersurfaceRigidity.dualNorm (smoothAnisotropicNorm H δ) x := by
        rw [HypersurfaceRigidity.dualNorm_def]
        refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH x) ?_
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        change H v ≤ 1 at hv
        have hbv : smoothAnisotropicNorm H δ v ≤ 1 + K * δ :=
          (hsand δ hδ_pos v).2.trans (by nlinarith)
        have hcs := HypersurfaceRigidity.inner_le_dualNorm_mul hHδ x v
        nlinarith [HypersurfaceRigidity.dualNorm_nonneg hHδ x]
      linarith [mul_lt_mul_of_pos_left hx hb_pos]
    rw [← volume_real_openWulffBall_of_pos hH 0 hb_pos, unitWulffVolume_def]
    exact measureReal_mono hsub (isBounded_openWulffBall hH 0 (1 + K * δ)).measure_lt_top.ne

private lemma integral_mollifier_mul_comp_affine (ρ H : E → ℝ) (a : E) {s : ℝ} (hs : s ≠ 0) :
    (∫ w : E, ρ w * H (a + s • w)) =
      |s|⁻¹ ^ finrank ℝ E * ∫ z : E, ρ (s⁻¹ • (z - a)) * H z := by
  let f : E → ℝ := fun w ↦ ρ w * H (a + s • w)
  have hscale : (∫ u : E, f (s⁻¹ • u)) = |s| ^ finrank ℝ E * ∫ w : E, f w := by
    have h := (volume : Measure E).integral_comp_inv_smul f s
    simpa [abs_pow, smul_eq_mul] using h
  have htrans : (∫ z : E, f (s⁻¹ • (z - a))) = ∫ u : E, f (s⁻¹ • u) := by
    simpa using integral_sub_right_eq_self (fun u : E ↦ f (s⁻¹ • u)) a
  have hsimp : ∀ z : E, f (s⁻¹ • (z - a)) = ρ (s⁻¹ • (z - a)) * H z := fun z ↦ by
    dsimp [f]
    rw [smul_inv_smul₀ hs, add_sub_cancel]
  have hs_pow : |s| ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hs)
  calc (∫ w : E, f w)
      = (|s| ^ finrank ℝ E)⁻¹ * ∫ u : E, f (s⁻¹ • u) := by
          rw [hscale, inv_mul_cancel_left₀ hs_pow]
    _ = |s|⁻¹ ^ finrank ℝ E * ∫ z : E, ρ (s⁻¹ • (z - a)) * H z := by
          rw [inv_pow, ← htrans]
          simp_rw [hsimp]

/-- **`C^∞` smoothness of `smoothAnisotropicNorm` away from the origin.** For any anisotropic norm
`H : E → ℝ` and any `δ > 0`, `smoothAnisotropicNorm H δ` is `C^∞` on `E \ {0}`. -/
theorem contDiffOn_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (smoothAnisotropicNorm H δ) ({(0 : E)}ᶜ) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.mp hn
    have hempty : ({(0 : E)}ᶜ : Set E) = ∅ := by
      ext ξ
      simp [Subsingleton.elim ξ 0]
    rw [hempty]
    exact contDiffOn_empty
  · intro ξ₀ hξ₀
    have hξ₀_ne : ξ₀ ≠ 0 := by simpa using hξ₀
    set n := finrank ℝ E
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let b := stdOrthonormalBasis ℝ E
    have hex_coord : ∃ i : Fin n, ⟪ξ₀, b i⟫ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ξ₀ = 0 := by
        rw [← b.sum_repr' ξ₀]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [real_inner_comm, hall i, zero_smul]
      exact hξ₀_ne h0
    obtain ⟨i_orig, hi_orig⟩ := hex_coord
    let e₀ : Fin (m + 1) ≃ Fin n := finCongr hm.symm
    let b' : Fin (m + 1) → E := fun k ↦ b (e₀ k)
    let i₀ : Fin (m + 1) := e₀.symm i_orig
    have hs₀_ne : ⟪ξ₀, b' i₀⟫ ≠ 0 := by
      simpa [b', i₀] using hi_orig
    let ε₀ : ℝ := if 0 < ⟪ξ₀, b' i₀⟫ then 1 else -1
    have hε₀_abs : |ε₀| = 1 := by
      dsimp [ε₀]; split_ifs <;> norm_num
    let c₀ : ℝ := ε₀ * ⟪ξ₀, b' i₀⟫
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀, ε₀]
      split_ifs with hpos
      · linarith
      · have hneg : ⟪ξ₀, b' i₀⟫ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs₀_ne
        linarith
    let M₀ : ℝ := ‖ξ₀‖ + 1
    have hM₀_pos : 0 < M₀ := by positivity
    let U₀ : Set E := {ξ : E | c₀ / 2 < ε₀ * ⟪ξ, b' i₀⟫} ∩ {ξ : E | ‖ξ‖ < M₀}
    have hU₀_open : IsOpen U₀ :=
      IsOpen.inter
        (isOpen_lt (f := fun _ : E ↦ c₀ / 2) (g := fun ξ : E ↦ ε₀ * ⟪ξ, b' i₀⟫)
          continuous_const
          (continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const))))
        (isOpen_lt (f := fun ξ : E ↦ ‖ξ‖) (g := fun _ : E ↦ M₀)
          continuous_norm continuous_const)
    have hξ₀_mem : ξ₀ ∈ U₀ := ⟨half_lt_self hc₀_pos, lt_add_one ‖ξ₀‖⟩
    let ρ : E → ℝ := (unitBump E hδ).normed (volume : Measure E)
    let P := E × (Fin m → E)
    let R_param : ℝ := max δ (M₀ + ((m : ℝ) + 1) * M₀ * δ)
    let K_param : Set P := Metric.closedBall 0 R_param
    have hK_compact : IsCompact K_param := isCompact_closedBall 0 R_param
    have : CompactSpace ↥K_param := isCompact_iff_compactSpace.mp hK_compact
    let μ_K : Measure ↥K_param := Measure.comap Subtype.val (volume : Measure P)
    have : IsFiniteMeasure μ_K := by
      refine ⟨?_⟩
      rw [Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ ht ↦ measurableSet_closedBall.subtype_image ht) _ MeasurableSet.univ,
        Subtype.coe_image_univ]
      exact isBounded_closedBall.measure_lt_top
    let g_full : P → ℝ := fun q ↦ (∏ j : Fin m, ρ (q.2 j)) * H q.1
    let g : ↥K_param → ℝ := fun q ↦ g_full (q : P)
    have hg_cont : Continuous g :=
      ((continuous_finsetProd _ fun j _ ↦
        (unitBump E hδ).continuous_normed.comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))).mul
        (hH.continuous.comp (continuous_fst.comp continuous_subtype_val)))
    have hg_int : Integrable g μ_K :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    let W : Set (E × P) := {p : E × P | 0 < ε₀ * ⟪p.1, b' i₀⟫}
    have hW_open : IsOpen W :=
      isOpen_lt (f := fun _ : E × P ↦ (0 : ℝ)) (g := fun p : E × P ↦ ε₀ * ⟪p.1, b' i₀⟫)
        continuous_const
        (continuous_const.mul (continuous_inner.comp (continuous_fst.prodMk continuous_const)))
    let F : E × P → ℝ := fun p ↦
      ((ε₀ * ⟪p.1, b' i₀⟫)⁻¹ ^ n) *
        ρ (⟪p.1, b' i₀⟫⁻¹ •
          (p.2.1 - p.1 - ∑ j : Fin m, ⟪p.1, b' (i₀.succAbove j)⟫ • p.2.2 j))
    have hF_smooth : ContDiffOn ℝ ∞ F W := by
      have hs_cd : ContDiff ℝ ∞ (fun p : E × P ↦ ⟪p.1, b' i₀⟫) :=
        contDiff_fst.inner ℝ contDiff_const
      have hpos_ne : ∀ p ∈ W, ε₀ * ⟪p.1, b' i₀⟫ ≠ 0 := fun _ hp ↦ ne_of_gt hp
      have hs_ne : ∀ p ∈ W, ⟪p.1, b' i₀⟫ ≠ 0 := fun _ hp ↦ right_ne_zero_of_mul (ne_of_gt hp)
      have hjac : ContDiffOn ℝ ∞ (fun p : E × P ↦ (ε₀ * ⟪p.1, b' i₀⟫)⁻¹ ^ n) W :=
        ((contDiff_const.mul hs_cd).contDiffOn.inv hpos_ne).pow n
      have hsum : ContDiff ℝ ∞
          (fun p : E × P ↦ ∑ j : Fin m, ⟪p.1, b' (i₀.succAbove j)⟫ • p.2.2 j) :=
        ContDiff.sum fun j _ ↦
          (contDiff_fst.inner ℝ contDiff_const).smul
            ((contDiff_apply ℝ (fun _ : Fin m ↦ E) j).comp (contDiff_snd.comp contDiff_snd))
      have harg : ContDiffOn ℝ ∞ (fun p : E × P ↦
          ⟪p.1, b' i₀⟫⁻¹ •
            (p.2.1 - p.1 - ∑ j : Fin m, ⟪p.1, b' (i₀.succAbove j)⟫ • p.2.2 j)) W :=
        (hs_cd.contDiffOn.inv hs_ne).smul
          (((contDiff_fst.comp contDiff_snd).sub contDiff_fst).sub hsum).contDiffOn
      exact hjac.mul ((unitBump E hδ).contDiff_normed.comp_contDiffOn harg)
    have hUW : ∀ ξ ∈ U₀, ∀ q : ↥K_param, (ξ, (q : P)) ∈ W :=
      fun _ hξ _ ↦ (half_pos hc₀_pos).trans hξ.1
    have h_integral_smooth : ContDiffOn ℝ ∞
        (fun ξ : E ↦ ∫ q : ↥K_param, g q • F (ξ, (q : P)) ∂μ_K) U₀ :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) hg_int
        continuous_subtype_val hW_open hF_smooth hUW
    have h_eq_on : EqOn (fun ξ : E ↦ ∫ q : ↥K_param, g q • F (ξ, (q : P)) ∂μ_K)
        (smoothAnisotropicNorm H δ) U₀ := by
      intro ξ hξ
      have hεs_pos : 0 < ε₀ * ⟪ξ, b' i₀⟫ := (half_pos hc₀_pos).trans hξ.1
      have hs_ne : ⟪ξ, b' i₀⟫ ≠ 0 := right_ne_zero_of_mul hεs_pos.ne'
      have habs_s : |⟪ξ, b' i₀⟫| = ε₀ * ⟪ξ, b' i₀⟫ := by
        calc |⟪ξ, b' i₀⟫| = |ε₀| * |⟪ξ, b' i₀⟫| := by rw [hε₀_abs, one_mul]
          _ = |ε₀ * ⟪ξ, b' i₀⟫| := (abs_mul _ _).symm
          _ = ε₀ * ⟪ξ, b' i₀⟫ := abs_of_pos hεs_pos
      have hsupp_K : ∀ q : P, q ∉ K_param → g_full q * F (ξ, q) = 0 := by
        intro q hq
        by_contra hne
        have hg_ne : g_full q ≠ 0 := left_ne_zero_of_mul hne
        have hF_ne : F (ξ, q) ≠ 0 := right_ne_zero_of_mul hne
        have hprod_ne : (∏ j : Fin m, ρ (q.2 j)) ≠ 0 := left_ne_zero_of_mul hg_ne
        have hρ_ne : ρ (⟪ξ, b' i₀⟫⁻¹ •
            (q.1 - ξ - ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j)) ≠ 0 :=
          right_ne_zero_of_mul hF_ne
        have hy'_le : ‖q.2‖ ≤ δ := by
          rw [pi_norm_le_iff_of_nonneg hδ.le]
          intro j
          by_contra hj
          have h0 : ρ (q.2 j) = 0 := by
            by_contra hnj
            have hm : q.2 j ∈ Function.support ρ := hnj
            rw [(unitBump E hδ).support_normed_eq, unitBump, mem_ball, dist_zero_right] at hm
            exact hj hm.le
          exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        have harg_lt : ‖⟪ξ, b' i₀⟫⁻¹ •
            (q.1 - ξ - ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j)‖ < δ := by
          have hm : _ ∈ Function.support ρ := hρ_ne
          rwa [(unitBump E hδ).support_normed_eq, unitBump, mem_ball, dist_zero_right] at hm
        have hb'_norm (k : Fin (m + 1)) : |⟪ξ, b' k⟫| ≤ M₀ := by
          have hb1 : ‖b' k‖ = 1 := b.orthonormal.1 (e₀ k)
          calc |⟪ξ, b' k⟫| ≤ ‖ξ‖ * ‖b' k‖ := abs_real_inner_le_norm ξ (b' k)
            _ = ‖ξ‖ := by rw [hb1, mul_one]
            _ ≤ M₀ := hξ.2.le
        have hdiff_le : ‖q.1 - (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j)‖ ≤ M₀ * δ := by
          have h1 : q.1 - ξ - ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j =
              ⟪ξ, b' i₀⟫ • (⟪ξ, b' i₀⟫⁻¹ •
                (q.1 - ξ - ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j)) :=
            (smul_inv_smul₀ hs_ne _).symm
          rw [sub_add_eq_sub_sub, h1, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hb'_norm i₀) harg_lt.le (norm_nonneg _) hM₀_pos.le
        have hsum_le : ‖∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j‖ ≤ (m : ℝ) * (M₀ * δ) := by
          calc ‖∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j‖
              ≤ ∑ j : Fin m, ‖⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin m, M₀ * δ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hb'_norm _) ((norm_le_pi_norm q.2 j).trans hy'_le)
                  (norm_nonneg _) hM₀_pos.le
            _ = (m : ℝ) * (M₀ * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hq1_le : ‖q.1‖ ≤ M₀ + ((m : ℝ) + 1) * M₀ * δ := by
          have ht := norm_add_le (q.1 - (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j))
            (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j)
          rw [sub_add_cancel] at ht
          have ht2 := norm_add_le ξ (∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • q.2 j)
          have hξ_lt : ‖ξ‖ < M₀ := hξ.2
          linarith
        have hq_mem : q ∈ K_param := by
          rw [mem_closedBall, dist_zero_right, Prod.norm_def]
          exact max_le (hq1_le.trans (le_max_right _ _)) (hy'_le.trans (le_max_left _ _))
        exact hq hq_mem
      have hψ_cont : Continuous (fun q : P ↦ g_full q * F (ξ, q)) :=
        ((continuous_finsetProd _ fun j _ ↦
          (unitBump E hδ).continuous_normed.comp ((continuous_apply j).comp continuous_snd)).mul
          (hH.continuous.comp continuous_fst)).mul
          (hF_smooth.continuousOn.comp_continuous
            (continuous_const.prodMk continuous_id) (fun _ ↦ hεs_pos))
      have hψ_int : Integrable (fun q : P ↦ g_full q * F (ξ, q)) :=
        hψ_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK_compact fun q hq ↦ by
            by_contra hnot; exact hq (hsupp_K q hnot))
      have hstep1 : (∫ q : ↥K_param, g q • F (ξ, (q : P)) ∂μ_K) =
          ∫ q : P, g_full q * F (ξ, q) := by
        simp_rw [smul_eq_mul]
        rw [integral_subtype_comap measurableSet_closedBall (fun q : P ↦ g_full q * F (ξ, q)),
          setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_K]
      have hstep2 : (∫ q : P, g_full q * F (ξ, q)) =
          ∫ y' : Fin m → E, (∏ j : Fin m, ρ (y' j)) *
            (|⟪ξ, b' i₀⟫|⁻¹ ^ n *
              ∫ z : E, ρ (⟪ξ, b' i₀⟫⁻¹ •
                (z - (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j))) * H z) := by
        change (∫ q : E × (Fin m → E), g_full q * F (ξ, q) ∂(volume.prod volume)) = _
        rw [integral_prod_symm _ hψ_int]
        congr 1 with y'
        simp_rw [g_full, F, ← habs_s, sub_add_eq_sub_sub]
        have hpull : ∀ z : E,
            ((∏ j : Fin m, ρ (y' j)) * H z) *
              (|⟪ξ, b' i₀⟫|⁻¹ ^ n *
                ρ (⟪ξ, b' i₀⟫⁻¹ •
                  (z - ξ - ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j))) =
            ((∏ j : Fin m, ρ (y' j)) * |⟪ξ, b' i₀⟫|⁻¹ ^ n) *
              (ρ (⟪ξ, b' i₀⟫⁻¹ •
                (z - ξ - ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j)) * H z) :=
          fun _ ↦ by ring
        simp_rw [hpull, integral_const_mul, mul_assoc]
      have hstep3 : (∫ y : Fin (m + 1) → E,
            (∏ k : Fin (m + 1), ρ (y k)) * H (ξ + ∑ k : Fin (m + 1), ⟪ξ, b' k⟫ • y k)) =
          ∫ y' : Fin m → E, (∏ j : Fin m, ρ (y' j)) *
            (|⟪ξ, b' i₀⟫|⁻¹ ^ n *
              ∫ z : E, ρ (⟪ξ, b' i₀⟫⁻¹ •
                (z - (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j))) * H z) := by
        have hmp_succ :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure E)) i₀).symm
        have hint_m1 : Integrable (fun y : Fin (m + 1) → E ↦
            (∏ k : Fin (m + 1), ρ (y k)) * H (ξ + ∑ k : Fin (m + 1), ⟪ξ, b' k⟫ • y k)) :=
          integrable_prod_unitBump_normed_mul hδ
            (hH.continuous.comp (continuous_const.add
              (continuous_finsetSum _ fun k _ ↦ continuous_const.smul (continuous_apply k))))
        have hint_prod : Integrable (fun p : E × (Fin m → E) ↦
            (∏ k : Fin (m + 1), ρ (i₀.insertNth (α := fun _ ↦ E) p.1 p.2 k)) *
              H (ξ + ∑ k : Fin (m + 1), ⟪ξ, b' k⟫ •
                i₀.insertNth (α := fun _ ↦ E) p.1 p.2 k))
            ((volume : Measure E).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure E))) := by
          simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Function.comp_def] using
            (hmp_succ.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint_m1
        rw [volume_pi, ← hmp_succ.integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
        rw [integral_prod_symm _ hint_prod, ← volume_pi]
        congr 1 with y'
        have hrewrite : ∀ w : E,
            (∏ k : Fin (m + 1), ρ (i₀.insertNth (α := fun _ ↦ E) w y' k)) *
              H (ξ + ∑ k : Fin (m + 1), ⟪ξ, b' k⟫ •
                i₀.insertNth (α := fun _ ↦ E) w y' k) =
            (∏ j : Fin m, ρ (y' j)) *
              (ρ w * H ((ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j) +
                ⟪ξ, b' i₀⟫ • w)) := fun w ↦ by
          rw [i₀.prod_univ_succAbove, i₀.sum_univ_succAbove]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hvec : ξ + (⟪ξ, b' i₀⟫ • w + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j) =
              (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j) + ⟪ξ, b' i₀⟫ • w := by abel
          rw [hvec]
          ring
        simp_rw [hrewrite, integral_const_mul]
        rw [integral_mollifier_mul_comp_affine ρ H
          (ξ + ∑ j : Fin m, ⟪ξ, b' (i₀.succAbove j)⟫ • y' j) hs_ne]
      have hstep4 : smoothAnisotropicNorm H δ ξ =
          ∫ y : Fin (m + 1) → E,
            (∏ k : Fin (m + 1), ρ (y k)) * H (ξ + ∑ k : Fin (m + 1), ⟪ξ, b' k⟫ • y k) := by
        rw [smoothAnisotropicNorm_of_pos H hn hδ ξ,
          ← (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ E) e₀).integral_comp']
        congr 1 with y
        have hp : (∏ i : Fin n, ρ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E) e₀ y i)) =
            ∏ k : Fin (m + 1), ρ (y k) := by
          rw [← e₀.prod_comp]
          simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        have hs : (∑ i : Fin n, ⟪ξ, b i⟫ •
              MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E) e₀ y i) =
            ∑ k : Fin (m + 1), ⟪ξ, b' k⟫ • y k := by
          rw [← e₀.sum_comp]
          simp [b', MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        rw [hp, hs]
      dsimp only
      rw [hstep1, hstep2, ← hstep3, ← hstep4]
    exact ((h_integral_smooth.congr h_eq_on.symm).contDiffAt
      (hU₀_open.mem_nhds hξ₀_mem)).contDiffWithinAt

/-- At every nonzero point `ξ ≠ 0` and for every `δ > 0`, `smoothAnisotropicNorm H δ` is `C^∞` at
`ξ`. -/
theorem contDiffAt_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ} (hδ : 0 < δ) {ξ : E} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (smoothAnisotropicNorm H δ) ξ :=
  (contDiffOn_smoothAnisotropicNorm hH hδ).contDiffAt
    (isOpen_compl_singleton.mem_nhds hξ)

/-- The gradient `gradient (smoothAnisotropicNorm H δ)` is `C^∞` on `E \ {0}` for every `δ > 0`. -/
theorem contDiffOn_gradient_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (gradient (smoothAnisotropicNorm H δ)) ({(0 : E)}ᶜ) := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (smoothAnisotropicNorm H δ)) ({(0 : E)}ᶜ) :=
    (contDiffOn_smoothAnisotropicNorm hH hδ).fderiv_of_isOpen isOpen_compl_singleton (by simp)
  exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfd).congr fun _ _ ↦ rfl

/-- For every `δ > 0` and `ξ ≠ 0`, `smoothAnisotropicNorm H δ` is Fréchet differentiable at `ξ`. -/
theorem differentiableAt_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ} (hδ : 0 < δ) {ξ : E} (hξ : ξ ≠ 0) :
    DifferentiableAt ℝ (smoothAnisotropicNorm H δ) ξ :=
  (contDiffAt_smoothAnisotropicNorm hH hδ hξ).differentiableAt (by simp)

/-- **Euler's homogeneous relation for `smoothAnisotropicNorm`.** For `0 < δ < 1 / (2 * n + 1)` and
`ξ ≠ 0`, `⟪gradient (smoothAnisotropicNorm H δ) ξ, ξ⟫ = smoothAnisotropicNorm H δ ξ`. -/
theorem inner_gradient_smoothAnisotropicNorm_self {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1)) {ξ : E} (hξ : ξ ≠ 0) :
    ⟪gradient (smoothAnisotropicNorm H δ) ξ, ξ⟫ = smoothAnisotropicNorm H δ ξ :=
  inner_gradient_self (isAnisotropicNorm_smoothAnisotropicNorm hH hδ)
    (differentiableAt_smoothAnisotropicNorm hH hδ0 hξ)

/-- **Pointwise eikonal identity for `smoothAnisotropicNorm`.** For `0 < δ < 1 / (2 * n + 1)` and
`ξ ≠ 0`, `dualNorm (smoothAnisotropicNorm H δ) (gradient (smoothAnisotropicNorm H δ) ξ) = 1`. -/
theorem dualNorm_gradient_smoothAnisotropicNorm {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1)) {ξ : E} (hξ : ξ ≠ 0) :
    HypersurfaceRigidity.dualNorm (smoothAnisotropicNorm H δ)
      (gradient (smoothAnisotropicNorm H δ) ξ) = 1 :=
  dualNorm_gradient (isAnisotropicNorm_smoothAnisotropicNorm hH hδ) hξ
    (differentiableAt_smoothAnisotropicNorm hH hδ0 hξ)

end SmoothGaugeApprox

end PaperLib.AnisotropicBV
