module

public import PaperLib.Probability.StochasticProcess.TwoSidedFbm

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Scaled Two-Sided and One-Sided Fractional Brownian Motion

Extends `PaperLib.Probability.StochasticProcess.TwoSidedFbm` and
`PaperLib.Probability.StochasticProcess.FractionalBrownian` to arbitrary diffusion scale `D : ℝ`:

1. **Scaled Covariance Kernels**: `scaledTwoSidedFbmCov D H` on `ℝ` and
   `scaledOneSidedFbmCov D H` on `ℝ≥0`, together with explicit bridge identities to
   `twoSidedFbmCov H` and `fbmCov H`, increment stationarity, self-similarity, joint continuity,
   positive semidefiniteness for `0 ≤ D` and `0 < H ≤ 1`, and sharpness failure at `H = 2`.
2. **Scaled Processes**: `IsScaledTwoSidedFBM D H` and `IsScaledOneSidedFBM D H`, equivalence at
   `D = 1 / 2` with `IsTwoSidedFBM H` and `IsFractionalBrownianMotion H`, scaling transfers
   `IsTwoSidedFBM.smul_scaled` and `IsFractionalBrownianMotion.smul_scaled`, continuous
   realization `exists_continuous_isScaledTwoSidedFBM`, and zero-process non-membership.

## Main declarations

* `ProbabilityTheory.scaledTwoSidedFbmCov`, `ProbabilityTheory.scaledOneSidedFbmCov`,
  `ProbabilityTheory.scaledTwoSidedFbmCov_eq_two_mul`,
  `ProbabilityTheory.scaledTwoSidedFbmCov_half_eq`,
  `ProbabilityTheory.scaledOneSidedFbmCov_eq_two_mul_fbmCov`,
  `ProbabilityTheory.continuous_scaledTwoSidedFbmCov`,
  `ProbabilityTheory.continuous_scaledOneSidedFbmCov`,
  `ProbabilityTheory.isCovarianceKernel_scaledTwoSidedFbmCov`,
  `ProbabilityTheory.isCovarianceKernel_scaledOneSidedFbmCov`,
  `ProbabilityTheory.not_isCovarianceKernel_scaledTwoSidedFbmCov_two`.
* `ProbabilityTheory.IsScaledTwoSidedFBM`, `ProbabilityTheory.IsScaledOneSidedFBM`,
  `ProbabilityTheory.isScaledTwoSidedFBM_half_iff`,
  `ProbabilityTheory.isScaledOneSidedFBM_half_iff`,
  `ProbabilityTheory.IsTwoSidedFBM.smul_scaled`,
  `ProbabilityTheory.IsFractionalBrownianMotion.smul_scaled`,
  `ProbabilityTheory.exists_continuous_isScaledTwoSidedFBM`,
  `ProbabilityTheory.not_isScaledTwoSidedFBM_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Scaled two-sided and one-sided fBM covariance kernels -/

section ScaledFbmCovariance

/-- The **scaled two-sided fractional Brownian motion covariance kernel** on `ℝ` with diffusion
scale `D : ℝ` and Hurst exponent `H : ℝ`:
`scaledTwoSidedFbmCov D H s t = D * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))`. -/
@[expose] noncomputable def scaledTwoSidedFbmCov (D H : ℝ) (s t : ℝ) : ℝ :=
  D * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))

/-- The **scaled one-sided fractional Brownian motion covariance kernel** on `ℝ≥0` with diffusion
scale `D : ℝ` and Hurst exponent `H : ℝ`. -/
@[expose] noncomputable def scaledOneSidedFbmCov (D H : ℝ) (s t : ℝ≥0) : ℝ :=
  D * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H))

/-- Definitional expansion of `scaledTwoSidedFbmCov`. -/
theorem scaledTwoSidedFbmCov_def (D H : ℝ) :
    scaledTwoSidedFbmCov D H =
      fun s t : ℝ ↦ D * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := rfl

/-- Pointwise evaluation formula for `scaledTwoSidedFbmCov`. -/
@[grind =]
theorem scaledTwoSidedFbmCov_apply (D H s t : ℝ) :
    scaledTwoSidedFbmCov D H s t =
      D * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := rfl

/-- Relationship between `scaledTwoSidedFbmCov D H` and standard `twoSidedFbmCov H`. -/
theorem scaledTwoSidedFbmCov_eq_two_mul (D H s t : ℝ) :
    scaledTwoSidedFbmCov D H s t = (2 * D) * twoSidedFbmCov H s t := by
  rw [scaledTwoSidedFbmCov_apply, twoSidedFbmCov_apply]; ring

/-- At `D = 1 / 2`, `scaledTwoSidedFbmCov (1 / 2) H` coincides identically with `twoSidedFbmCov H`.
-/
theorem scaledTwoSidedFbmCov_half_eq (H s t : ℝ) :
    scaledTwoSidedFbmCov (1 / 2) H s t = twoSidedFbmCov H s t := by
  rw [scaledTwoSidedFbmCov_eq_two_mul]; ring

/-- Symmetry of `scaledTwoSidedFbmCov`. -/
theorem scaledTwoSidedFbmCov_symm (D H s t : ℝ) :
    scaledTwoSidedFbmCov D H s t = scaledTwoSidedFbmCov D H t s := by
  rw [scaledTwoSidedFbmCov_eq_two_mul, twoSidedFbmCov_symm, scaledTwoSidedFbmCov_eq_two_mul]

/-- Diagonal value of `scaledTwoSidedFbmCov` (`H ≠ 0`). -/
@[simp]
theorem scaledTwoSidedFbmCov_self (D : ℝ) {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    scaledTwoSidedFbmCov D H t t = 2 * D * |t| ^ (2 * H) := by
  rw [scaledTwoSidedFbmCov_eq_two_mul, twoSidedFbmCov_self hH]

/-- Left boundary value of `scaledTwoSidedFbmCov` for `H ≠ 0`. -/
@[simp]
theorem scaledTwoSidedFbmCov_zero_left (D : ℝ) {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    scaledTwoSidedFbmCov D H 0 t = 0 := by
  rw [scaledTwoSidedFbmCov_eq_two_mul, twoSidedFbmCov_zero_left hH, mul_zero]

/-- Right boundary value of `scaledTwoSidedFbmCov` for `H ≠ 0`. -/
@[simp]
theorem scaledTwoSidedFbmCov_zero_right (D : ℝ) {H : ℝ} (hH : H ≠ 0) (s : ℝ) :
    scaledTwoSidedFbmCov D H s 0 = 0 := by
  rw [scaledTwoSidedFbmCov_symm, scaledTwoSidedFbmCov_zero_left D hH]

/-- Definitional expansion of `scaledOneSidedFbmCov`. -/
theorem scaledOneSidedFbmCov_def (D H : ℝ) :
    scaledOneSidedFbmCov D H = fun s t : ℝ≥0 ↦
      D * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := rfl

/-- Pointwise evaluation formula for `scaledOneSidedFbmCov`. -/
@[grind =]
theorem scaledOneSidedFbmCov_apply (D H : ℝ) (s t : ℝ≥0) :
    scaledOneSidedFbmCov D H s t =
      D * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := rfl

/-- Relationship between `scaledOneSidedFbmCov D H` and standard `fbmCov H`. -/
theorem scaledOneSidedFbmCov_eq_two_mul_fbmCov (D H : ℝ) (s t : ℝ≥0) :
    scaledOneSidedFbmCov D H s t = 2 * D * fbmCov H s t := by
  rw [scaledOneSidedFbmCov_apply, fbmCov_apply]; ring

/-- At `D = 1 / 2`, `scaledOneSidedFbmCov (1 / 2) H` coincides identically with `fbmCov H`. -/
theorem scaledOneSidedFbmCov_half_eq (H : ℝ) (s t : ℝ≥0) :
    scaledOneSidedFbmCov (1 / 2) H s t = fbmCov H s t := by
  rw [scaledOneSidedFbmCov_eq_two_mul_fbmCov]; ring

/-- Symmetry of `scaledOneSidedFbmCov`. -/
theorem scaledOneSidedFbmCov_symm (D H : ℝ) (s t : ℝ≥0) :
    scaledOneSidedFbmCov D H s t = scaledOneSidedFbmCov D H t s := by
  rw [scaledOneSidedFbmCov_eq_two_mul_fbmCov, fbmCov_symm, scaledOneSidedFbmCov_eq_two_mul_fbmCov]

/-- Diagonal value of `scaledOneSidedFbmCov` for `H ≠ 0`. -/
@[simp]
theorem scaledOneSidedFbmCov_self (D : ℝ) {H : ℝ} (hH : H ≠ 0) (t : ℝ≥0) :
    scaledOneSidedFbmCov D H t t = 2 * D * (t : ℝ) ^ (2 * H) := by
  rw [scaledOneSidedFbmCov_eq_two_mul_fbmCov, fbmCov_self hH]

/-- Left boundary value of `scaledOneSidedFbmCov` for `H ≠ 0`. -/
@[simp]
theorem scaledOneSidedFbmCov_zero_left (D : ℝ) {H : ℝ} (hH : H ≠ 0) (t : ℝ≥0) :
    scaledOneSidedFbmCov D H 0 t = 0 := by
  rw [scaledOneSidedFbmCov_eq_two_mul_fbmCov, fbmCov_zero_left hH, mul_zero]

/-- Right boundary value of `scaledOneSidedFbmCov` for `H ≠ 0`. -/
@[simp]
theorem scaledOneSidedFbmCov_zero_right (D : ℝ) {H : ℝ} (hH : H ≠ 0) (s : ℝ≥0) :
    scaledOneSidedFbmCov D H s 0 = 0 := by
  rw [scaledOneSidedFbmCov_symm, scaledOneSidedFbmCov_zero_left D hH]

/-- Restricting `scaledTwoSidedFbmCov D H` to `ℝ≥0 × ℝ≥0` yields `scaledOneSidedFbmCov D H`. -/
theorem scaledTwoSidedFbmCov_coe_coe (D H : ℝ) (s t : ℝ≥0) :
    scaledTwoSidedFbmCov D H (s : ℝ) (t : ℝ) = scaledOneSidedFbmCov D H s t := by
  simp only [scaledTwoSidedFbmCov_apply, scaledOneSidedFbmCov_apply,
    abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg]

/-- Time-reflection invariance of `scaledTwoSidedFbmCov`. -/
theorem scaledTwoSidedFbmCov_neg_neg (D H s t : ℝ) :
    scaledTwoSidedFbmCov D H (-s) (-t) = scaledTwoSidedFbmCov D H s t := by
  rw [scaledTwoSidedFbmCov_eq_two_mul, twoSidedFbmCov_neg, scaledTwoSidedFbmCov_eq_two_mul]

/-- At Hurst exponent `H = 1`, `scaledTwoSidedFbmCov D 1 s t = 2 * D * s * t`. -/
@[simp]
theorem scaledTwoSidedFbmCov_one (D s t : ℝ) : scaledTwoSidedFbmCov D 1 s t = 2 * D * s * t := by
  rw [scaledTwoSidedFbmCov_eq_two_mul, twoSidedFbmCov_one]; ring

/-- At `H = 1 / 2`, `scaledTwoSidedFbmCov D (1 / 2)` splits into two independent Brownian kernels.
-/
theorem scaledTwoSidedFbmCov_half (D s t : ℝ) :
    scaledTwoSidedFbmCov D (1 / 2) s t =
      2 * D * min (max s 0) (max t 0) + 2 * D * min (max (-s) 0) (max (-t) 0) := by
  rw [scaledTwoSidedFbmCov_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]
  rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
  · simp only [abs_of_nonpos hs, abs_of_nonpos ht, max_eq_right hs, max_eq_right ht,
      max_eq_left (neg_nonneg.mpr hs), max_eq_left (neg_nonneg.mpr ht), min_self]
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst), min_eq_right (neg_le_neg hst)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), min_eq_left (neg_le_neg hst)]; ring
  · simp only [abs_of_nonpos hs, abs_of_nonneg ht, max_eq_right hs, max_eq_left ht,
      max_eq_left (neg_nonneg.mpr hs), max_eq_right (neg_nonpos.mpr ht),
      min_eq_left ht, min_eq_right (neg_nonneg.mpr hs),
      abs_of_nonneg (sub_nonneg.mpr (hs.trans ht))]; ring
  · simp only [abs_of_nonneg hs, abs_of_nonpos ht, max_eq_left hs, max_eq_right ht,
      max_eq_right (neg_nonpos.mpr hs), max_eq_left (neg_nonneg.mpr ht),
      min_eq_right hs, min_eq_left (neg_nonneg.mpr ht),
      abs_of_nonpos (sub_nonpos.mpr (ht.trans hs))]; ring
  · simp only [abs_of_nonneg hs, abs_of_nonneg ht, max_eq_left hs, max_eq_left ht,
      max_eq_right (neg_nonpos.mpr hs), max_eq_right (neg_nonpos.mpr ht), min_self]
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst), min_eq_left hst]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), min_eq_right hst]; ring

/-- Increment stationarity under time shift (`H ≠ 0`). -/
theorem scaledTwoSidedFbmCov_shift_increment (D : ℝ) {H : ℝ} (hH : H ≠ 0) (s t t₀ : ℝ) :
    scaledTwoSidedFbmCov D H (s + t₀) (t + t₀) - scaledTwoSidedFbmCov D H (s + t₀) t₀ -
      scaledTwoSidedFbmCov D H t₀ (t + t₀) + scaledTwoSidedFbmCov D H t₀ t₀ =
      scaledTwoSidedFbmCov D H s t := by
  simp only [scaledTwoSidedFbmCov_apply, sub_self, abs_zero,
    Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  rw [show (t + t₀) - (s + t₀) = t - s by ring, show t₀ - (s + t₀) = -s by ring,
    show (t + t₀) - t₀ = t by ring, abs_neg]; ring

/-- Four-point additive increment covariance formula for `scaledTwoSidedFbmCov`. -/
theorem scaledTwoSidedFbmCov_add_increment (D H s t h k : ℝ) :
    scaledTwoSidedFbmCov D H (s + h) (t + k) - scaledTwoSidedFbmCov D H (s + h) t -
      scaledTwoSidedFbmCov D H s (t + k) + scaledTwoSidedFbmCov D H s t =
      D * (|t - s - h| ^ (2 * H) + |t + k - s| ^ (2 * H) -
        |t + k - s - h| ^ (2 * H) - |t - s| ^ (2 * H)) := by
  simp only [scaledTwoSidedFbmCov_apply]
  rw [show (t + k) - (s + h) = t + k - s - h by ring,
    show t - (s + h) = t - s - h by ring, show (t + k) - s = t + k - s by ring]; ring

/-- Self-similarity scaling of `scaledTwoSidedFbmCov`. -/
theorem scaledTwoSidedFbmCov_scale (D H c s t : ℝ) :
    scaledTwoSidedFbmCov D H (c * s) (c * t) =
      |c| ^ (2 * H) * scaledTwoSidedFbmCov D H s t := by
  rw [scaledTwoSidedFbmCov_eq_two_mul, twoSidedFbmCov_scale, scaledTwoSidedFbmCov_eq_two_mul]; ring

/-- Joint continuity of `(s, t) ↦ scaledTwoSidedFbmCov D H s t` on `ℝ × ℝ` for every `0 < H`. -/
theorem continuous_scaledTwoSidedFbmCov (D : ℝ) {H : ℝ} (hH : 0 < H) :
    Continuous (fun p : ℝ × ℝ ↦ scaledTwoSidedFbmCov D H p.1 p.2) := by
  simp only [scaledTwoSidedFbmCov_apply]; fun_prop (disch := exact (by linarith : 0 ≤ 2 * H))

/-- Joint continuity of `(s, t) ↦ scaledOneSidedFbmCov D H s t` on `ℝ≥0 × ℝ≥0` for `0 < H`. -/
theorem continuous_scaledOneSidedFbmCov (D : ℝ) {H : ℝ} (hH : 0 < H) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ scaledOneSidedFbmCov D H p.1 p.2) := by
  simp only [scaledOneSidedFbmCov_apply]; fun_prop (disch := exact (by linarith : 0 ≤ 2 * H))

/-- **Positive semidefiniteness of `scaledTwoSidedFbmCov`** for `0 ≤ D` and `0 < H ≤ 1`. -/
theorem isCovarianceKernel_scaledTwoSidedFbmCov {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H)
    (hH1 : H ≤ 1) : IsCovarianceKernel (scaledTwoSidedFbmCov D H) :=
  (funext₂ (scaledTwoSidedFbmCov_eq_two_mul D H)) ▸
    (isCovarianceKernel_twoSidedFbmCov hH0 hH1).smul (by positivity)

/-- **Positive semidefiniteness of `scaledOneSidedFbmCov`** for `0 ≤ D` and `0 < H ≤ 1`. -/
theorem isCovarianceKernel_scaledOneSidedFbmCov {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H)
    (hH1 : H ≤ 1) : IsCovarianceKernel (scaledOneSidedFbmCov D H) :=
  (funext₂ (scaledOneSidedFbmCov_eq_two_mul_fbmCov D H)) ▸
    (isCovarianceKernel_fbmCov hH0 hH1).smul (by positivity)

/-- **Sharpness witness**: for `0 < D`, `scaledTwoSidedFbmCov D 2` is not positive semidefinite.
-/
theorem not_isCovarianceKernel_scaledTwoSidedFbmCov_two {D : ℝ} (hD : 0 < D) :
    ¬ IsCovarianceKernel (scaledTwoSidedFbmCov D 2) := fun hK ↦
  not_isCovarianceKernel_twoSidedFbmCov_two <|
    (show twoSidedFbmCov 2 = fun s t : ℝ ↦ (1 / (2 * D)) * scaledTwoSidedFbmCov D 2 s t by
      ext s t; rw [scaledTwoSidedFbmCov_eq_two_mul]; field_simp [hD.ne']) ▸
        hK.smul (by positivity)

end ScaledFbmCovariance

/-! ### Scaled two-sided and one-sided fBM predicates and realization -/

section ScaledFbmProcesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` on `(Ω, P)` is a
**scaled two-sided fractional Brownian motion** with diffusion scale `D : ℝ` and Hurst exponent
`H : ℝ` if it is a centered Gaussian process with covariance kernel `scaledTwoSidedFbmCov D H` and
`P`-almost surely continuous sample paths. -/
structure IsScaledTwoSidedFBM (D H : ℝ) (X : ℝ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `X` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess X P
  /-- `X t` has zero expectation under `P` for every `t : ℝ`. -/
  integral_eval : ∀ t : ℝ, ∫ ω, X t ω ∂P = 0
  /-- The covariance of `X s` and `X t` under `P` equals `scaledTwoSidedFbmCov D H s t`. -/
  covariance_eval : ∀ s t : ℝ, cov[X s, X t; P] = scaledTwoSidedFbmCov D H s t
  /-- Sample paths `t ↦ X t ω` are `P`-almost surely continuous on `ℝ`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (X · ω)

/-- A real-valued stochastic process `X : ℝ≥0 → Ω → ℝ` on `(Ω, P)` is a
**scaled one-sided fractional Brownian motion** with diffusion scale `D : ℝ` and Hurst exponent
`H : ℝ` if it is a centered Gaussian process on `ℝ≥0` with covariance kernel
`scaledOneSidedFbmCov D H` and `P`-almost surely continuous sample paths. -/
structure IsScaledOneSidedFBM (D H : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `X` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess X P
  /-- `X t` has zero expectation under `P` for every `t : ℝ≥0`. -/
  integral_eval : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0
  /-- The covariance of `X s` and `X t` under `P` equals `scaledOneSidedFbmCov D H s t`. -/
  covariance_eval : ∀ s t : ℝ≥0, cov[X s, X t; P] = scaledOneSidedFbmCov D H s t
  /-- Sample paths `t ↦ X t ω` are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (X · ω)

private lemma covariance_eq_of_ae_eq {f₁ f₂ g₁ g₂ : Ω → ℝ} {P : Measure Ω}
    (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  exact integral_congr_ae (hf.mp (hg.mono fun ω hωg hωf ↦ by dsimp only; rw [hωf, hωg]))

/-- Equivalence at `D = 1 / 2` between `IsScaledTwoSidedFBM (1 / 2) H` and standard
`IsTwoSidedFBM H`. -/
theorem isScaledTwoSidedFBM_half_iff (H : ℝ) (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsScaledTwoSidedFBM (1 / 2) H X P ↔ IsTwoSidedFBM H X P := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · exact
      { isGaussianProcess := hX.isGaussianProcess
        integral_eval := hX.integral_eval
        covariance_eval := fun s t ↦ by rw [hX.covariance_eval s t, scaledTwoSidedFbmCov_half_eq]
        ae_continuous := hX.ae_continuous }
  · exact
      { isGaussianProcess := hX.isGaussianProcess
        integral_eval := hX.integral_eval
        covariance_eval := fun s t ↦ by rw [hX.covariance_eval s t, scaledTwoSidedFbmCov_half_eq]
        ae_continuous := hX.ae_continuous }

/-- Equivalence at `D = 1 / 2` between `IsScaledOneSidedFBM (1 / 2) H` and standard
`IsFractionalBrownianMotion H`. -/
theorem isScaledOneSidedFBM_half_iff (H : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsScaledOneSidedFBM (1 / 2) H X P ↔ IsFractionalBrownianMotion H X P := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · exact
      { isGaussianProcess := hX.isGaussianProcess
        integral_eval := hX.integral_eval
        covariance_eval := fun s t ↦ by rw [hX.covariance_eval s t, scaledOneSidedFbmCov_half_eq]
        ae_continuous := hX.ae_continuous }
  · exact
      { isGaussianProcess := hX.isGaussianProcess
        integral_eval := hX.integral_eval
        covariance_eval := fun s t ↦ by rw [hX.covariance_eval s t, scaledOneSidedFbmCov_half_eq]
        ae_continuous := hX.ae_continuous }

namespace IsScaledTwoSidedFBM

variable {D H : ℝ} {X Y : ℝ → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a scaled two-sided fBM is a probability measure. -/
theorem isProbabilityMeasure (hX : IsScaledTwoSidedFBM D H X P) : IsProbabilityMeasure P :=
  hX.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `X t` is `P`-almost surely measurable. -/
theorem aemeasurable (hX : IsScaledTwoSidedFBM D H X P) (t : ℝ) : AEMeasurable (X t) P :=
  hX.isGaussianProcess.aemeasurable t

/-- Each coordinate `X t` is integrable under `P`. -/
theorem integrable_eval (hX : IsScaledTwoSidedFBM D H X P) (t : ℝ) : Integrable (X t) P :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- The variance of `X t` equals `2 * D * |t| ^ (2 * H)` for `H ≠ 0`. -/
theorem variance_eval (hX : IsScaledTwoSidedFBM D H X P) (hH : H ≠ 0) (t : ℝ) :
    Var[X t; P] = 2 * D * |t| ^ (2 * H) := by
  rw [← covariance_self (hX.aemeasurable t), hX.covariance_eval t t,
    scaledTwoSidedFbmCov_self D hH]

/-- Marginal Gaussian law of `X t` for `H ≠ 0`: `X t ∼ N(0, 2 * D * |t| ^ (2 * H))`. -/
theorem hasLaw_eval (hX : IsScaledTwoSidedFBM D H X P) (hH : H ≠ 0) (t : ℝ) :
    HasLaw (X t) (gaussianReal 0 ((2 * D * |t| ^ (2 * H)).toNNReal)) P where
  aemeasurable := hX.aemeasurable t
  map_eq := by
    rw [(hX.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hX.integral_eval t,
      hX.variance_eval hH t]

/-- For `0 < H`, a scaled two-sided fBM satisfies `X 0 = 0` `P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hX : IsScaledTwoSidedFBM D H X P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, X 0 ω = 0 := by
  have hlaw := hX.hasLaw_eval hH.ne' 0
  rw [abs_zero, Real.zero_rpow (by positivity), mul_zero, Real.toNNReal_zero,
    gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

private lemma variance_sub_eq (hX : IsScaledTwoSidedFBM D H X P) (hH : H ≠ 0) (s t : ℝ) :
    Var[X t - X s; P] = 2 * D * |t - s| ^ (2 * H) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [variance_sub (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two, hX.variance_eval hH t,
    hX.variance_eval hH s, hX.covariance_eval t s, scaledTwoSidedFbmCov_symm,
    scaledTwoSidedFbmCov_apply]
  ring

private lemma integral_sub_eq (hX : IsScaledTwoSidedFBM D H X P) (s t : ℝ) :
    ∫ ω, (X t ω - X s ω) ∂P = 0 := by
  rw [integral_sub (hX.integrable_eval t) (hX.integrable_eval s), hX.integral_eval t,
    hX.integral_eval s, sub_self]

/-- Stationary Gaussian increment law for `H ≠ 0`:
`X t - X s ∼ N(0, 2 * D * |t - s| ^ (2 * H))`. -/
theorem hasLaw_sub (hX : IsScaledTwoSidedFBM D H X P) (hH : H ≠ 0) (s t : ℝ) :
    HasLaw (X t - X s) (gaussianReal 0 ((2 * D * |t - s| ^ (2 * H)).toNNReal)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hgauss : HasGaussianLaw (X t - X s) P := hX.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, hX.variance_sub_eq hH s t]
  exact congrArg (gaussianReal · _) (hX.integral_sub_eq s t)

/-- Second increment moment `∫ ω, (X t ω - X s ω) ^ 2 ∂P = 2 * D * |t - s| ^ (2 * H)` (`H ≠ 0`).
-/
theorem integral_sub_sq (hX : IsScaledTwoSidedFBM D H X P) (hH : H ≠ 0) (s t : ℝ) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂P = 2 * D * |t - s| ^ (2 * H) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hvar := variance_eq_sub (hX.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)).memLp_two
  simp only [Pi.pow_apply, Pi.sub_apply] at hvar
  rw [hX.variance_sub_eq hH s t, hX.integral_sub_eq s t] at hvar; linarith

/-- Any `P`-almost-surely continuous modification of a scaled two-sided fBM is again a scaled
two-sided fBM with the same parameters. -/
theorem congr (hX : IsScaledTwoSidedFBM D H X P) (hXY : IsModification P X Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) : IsScaledTwoSidedFBM D H Y P where
  isGaussianProcess := hX.isGaussianProcess.congr hXY
  integral_eval t := by rw [← integral_congr_ae (hXY t), hX.integral_eval t]
  covariance_eval s t := by rw [← covariance_eq_of_ae_eq (hXY s) (hXY t), hX.covariance_eval s t]
  ae_continuous := hY_cont

/-- Time-reversal symmetry: `(t, ω) ↦ X (-t) ω` is also a scaled two-sided fBM. -/
theorem isScaledTwoSidedFBM_neg (hX : IsScaledTwoSidedFBM D H X P) :
    IsScaledTwoSidedFBM D H (fun t ω ↦ X (-t) ω) P where
  isGaussianProcess := hX.isGaussianProcess.comp_right Neg.neg
  integral_eval t := hX.integral_eval (-t)
  covariance_eval s t := by rw [hX.covariance_eval (-s) (-t), scaledTwoSidedFbmCov_neg_neg]
  ae_continuous := hX.ae_continuous.mono fun _ hω ↦ hω.comp continuous_neg

/-- Restricting a scaled two-sided fBM to `ℝ≥0` yields a scaled one-sided fBM. -/
theorem restrict_nnreal (hX : IsScaledTwoSidedFBM D H X P) :
    IsScaledOneSidedFBM D H (fun t : ℝ≥0 ↦ X t) P where
  isGaussianProcess := hX.isGaussianProcess.comp_right NNReal.toReal
  integral_eval t := hX.integral_eval t
  covariance_eval s t := by rw [hX.covariance_eval s t, scaledTwoSidedFbmCov_coe_coe]
  ae_continuous := hX.ae_continuous.mono fun _ hω ↦ hω.comp NNReal.continuous_coe

/-- Restricting a standard (`D = 1 / 2`) two-sided fBM to `ℝ≥0` yields
`IsFractionalBrownianMotion H`. -/
theorem isFractionalBrownianMotion_nnreal (hX : IsScaledTwoSidedFBM (1 / 2) H X P) :
    IsFractionalBrownianMotion H (fun t : ℝ≥0 ↦ X t) P :=
  ((isScaledTwoSidedFBM_half_iff H X P).mp hX).isFractionalBrownianMotion_nnreal

/-- Spatial normalization (`0 < D`): rescaling `X` by `(√(2 * D))⁻¹` yields a standard
`IsTwoSidedFBM H`. -/
theorem toIsTwoSidedFBM (hX : IsScaledTwoSidedFBM D H X P) (hD : 0 < D) :
    IsTwoSidedFBM H (fun t ω ↦ (√(2 * D))⁻¹ * X t ω) P where
  isGaussianProcess := hX.isGaussianProcess.smul (fun _ ↦ (√(2 * D))⁻¹)
  integral_eval t := by rw [integral_const_mul, hX.integral_eval t, mul_zero]
  covariance_eval s t := by
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    change cov[(√(2 * D))⁻¹ • X s, (√(2 * D))⁻¹ • X t; P] = _
    rw [covariance_smul_left, covariance_smul_right, hX.covariance_eval s t,
      scaledTwoSidedFbmCov_eq_two_mul]
    have hsqrt : √(2 * D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt]
    rw [Real.sq_sqrt (by positivity)]
  ae_continuous := hX.ae_continuous.mono fun _ hω ↦ continuous_const.mul hω

end IsScaledTwoSidedFBM

/-- Rescaling any standard two-sided fBM `B` (`IsTwoSidedFBM H`) by `√(2 * D)` (`0 ≤ D`) yields a
scaled two-sided fBM `IsScaledTwoSidedFBM D H`. -/
theorem IsTwoSidedFBM.smul_scaled {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) {D : ℝ} (hD : 0 ≤ D) :
    IsScaledTwoSidedFBM D H (fun t ω ↦ √(2 * D) * B t ω) P where
  isGaussianProcess := hB.isGaussianProcess.smul (fun _ ↦ √(2 * D))
  integral_eval t := by rw [integral_const_mul, hB.integral_eval t, mul_zero]
  covariance_eval s t := by
    have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    change cov[√(2 * D) • B s, √(2 * D) • B t; P] = _
    rw [covariance_smul_left, covariance_smul_right, hB.covariance_eval s t,
      scaledTwoSidedFbmCov_eq_two_mul, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  ae_continuous := hB.ae_continuous.mono fun _ hω ↦ continuous_const.mul hω

/-- Rescaling any standard one-sided fBM `B` (`IsFractionalBrownianMotion H`) by `√(2 * D)`
(`0 ≤ D`) yields a scaled one-sided fBM `IsScaledOneSidedFBM D H`. -/
theorem IsFractionalBrownianMotion.smul_scaled {H : ℝ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) {D : ℝ} (hD : 0 ≤ D) :
    IsScaledOneSidedFBM D H (fun t ω ↦ √(2 * D) * B t ω) P where
  isGaussianProcess := hB.isGaussianProcess.smul (fun _ ↦ √(2 * D))
  integral_eval t := by rw [integral_const_mul, hB.integral_eval t, mul_zero]
  covariance_eval s t := by
    have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    change cov[√(2 * D) • B s, √(2 * D) • B t; P] = _
    rw [covariance_smul_left, covariance_smul_right, hB.covariance_eval s t,
      scaledOneSidedFbmCov_eq_two_mul_fbmCov, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  ae_continuous := hB.ae_continuous.mono fun _ hω ↦ continuous_const.mul hω

/-- **Existence of everywhere-continuous scaled two-sided fractional Brownian motion**: for every
`0 ≤ D` and `0 < H ≤ 1`, there exist a probability measure `P` on `ℝ → ℝ` and an
everywhere-continuous scaled two-sided fBM `X : ℝ → (ℝ → ℝ) → ℝ` under `P`. -/
theorem exists_continuous_isScaledTwoSidedFBM {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H)
    (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ → (ℝ → ℝ) → ℝ),
      IsScaledTwoSidedFBM D H X P ∧ (∀ ω, Continuous (X · ω)) := by
  obtain ⟨B, hB, hB_cont⟩ := exists_continuous_isTwoSidedFBM hH0 hH1
  refine ⟨_, hB.isProbabilityMeasure, fun t ω ↦ √(2 * D) * B t ω, hB.smul_scaled hD,
    fun ω ↦ continuous_const.mul (hB_cont ω)⟩

/-- **Non-tautology witness**: for `0 < D` and `H ≠ 0`, the identically zero process is not a
scaled two-sided fractional Brownian motion. -/
theorem not_isScaledTwoSidedFBM_zero {D H : ℝ} (hD : 0 < D) (hH : H ≠ 0) (P : Measure Ω) :
    ¬ IsScaledTwoSidedFBM D H (fun _ _ ↦ (0 : ℝ)) P := fun hX ↦ by
  have hvar := hX.variance_eval hH 1
  change Var[(0 : Ω → ℝ); P] = 2 * D * |(1 : ℝ)| ^ (2 * H) at hvar
  rw [variance_zero, abs_one, Real.one_rpow, mul_one] at hvar
  linarith

end ScaledFbmProcesses

end ProbabilityTheory
