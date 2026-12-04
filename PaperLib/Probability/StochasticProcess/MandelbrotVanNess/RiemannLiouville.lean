module

public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.Kernel
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.Process
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.TwoSidedWiener

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Riemann–Liouville Fractional Process

This module constructs the everywhere-continuous, strictly measurable Riemann–Liouville fractional
process `riemannLiouvilleFbm hW hH0 hH1 v` vanishing on `(-∞, v]`, and establishes its exact
variance `(r - v)^(2H) / (2H)`, increment variance domination by
`mvnVarianceConst H * |r₂ - r₁|^(2H)`, shift invariance `B̃^v_{v + ·} =^d B̃^0`, self-similar
scaling, all-order $L^p$ Hölder seminorm moments, and uniform unit-interval Fernique
exponential-square increment tails.

## Main declarations

* `ProbabilityTheory.riemannLiouvilleFbm`, `ProbabilityTheory.riemannLiouvilleFbm_ae_eq`,
  `ProbabilityTheory.continuous_riemannLiouvilleFbm`,
  `ProbabilityTheory.measurable_riemannLiouvilleFbm`,
  `ProbabilityTheory.riemannLiouvilleFbm_of_le`,
  `ProbabilityTheory.isGaussianProcess_riemannLiouvilleFbm`,
  `ProbabilityTheory.integral_riemannLiouvilleFbm`,
  `ProbabilityTheory.variance_riemannLiouvilleFbm`,
  `ProbabilityTheory.variance_riemannLiouvilleFbm_sub_le`,
  `ProbabilityTheory.integral_riemannLiouvilleFbm_sub_sq_le`,
  `ProbabilityTheory.map_riemannLiouvilleFbm_shift`,
  `ProbabilityTheory.map_riemannLiouvilleFbm_scale`,
  `ProbabilityTheory.memLp_holderSeminorm_riemannLiouvilleFbm`,
  `ProbabilityTheory.exists_integrable_exp_sq_sup_riemannLiouvilleFbm`,
  `ProbabilityTheory.exists_integrable_exp_sq_sup_riemannLiouvilleFbm_increment`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}


private lemma cov_congr_ae' {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω h1 h2; rw [h1, h2]


end Helpers

/-! ### Riemann–Liouville fractional process -/

section RiemannLiouville

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ → Ω → ℝ}

private lemma exists_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v : ℝ) :
    ∃ B : ℝ → Ω → ℝ, (∀ r, B r =ᵐ[P] hW.wienerIntegralReal (rlKernelLp H hH0 v r)) ∧
      (∀ ω, Continuous (B · ω)) ∧ (∀ r, Measurable (B r)) ∧ (∀ ω, ∀ r ≤ v, B r ω = 0) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
        ∀ a b : ℝ, a ≤ b → MemHolderOn γ (B · ω) (Icc a b)) := by
  have := hW.isProbabilityMeasure
  exact exists_continuous_real_gaussian_modification hW hH0 (mvnVarianceConst_pos hH0 hH1).le
    (fun s t ↦ norm_rlKernelLp_sub_sq_le hH0 hH1 v s t) (Good := fun w ↦ ∀ r ≤ v, w r = 0)
    (fun _ _ ↦ rfl) fun X hmod hcont ↦ by
      have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ≤ v → X q ω = 0 := by
        rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro hqv
        filter_upwards [hmod q, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
        rw [h1, rlKernelLp_of_le hH0 hqv, map_zero]; exact h2
      have hv_ae : ∀ᵐ ω ∂P, X v ω = 0 := by
        filter_upwards [hmod v, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
        rw [h1, rlKernelLp_of_le hH0 le_rfl, map_zero]; exact h2
      filter_upwards [hrat, hv_ae] with ω hωq hωv r hrv
      rcases hrv.eq_or_lt with rfl | hlt
      · exact hωv
      · have hcl : r ∈ closure ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | (q : ℝ) ≤ v}) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨q, hq1, hq2⟩ :=
            exists_rat_btwn (show r - min ε (v - r) < r by linarith [lt_min hε (sub_pos.mpr hlt)])
          refine ⟨(q : ℝ), ⟨q, hq2.le.trans hrv, rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
          linarith [min_le_left ε (v - r)]
        obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hcl
        have hzero : ∀ n, X (u n) ω = 0 := fun n ↦ by
          obtain ⟨q, hqv, hqu⟩ := hu_mem n; rw [← hqu]; exact hωq q hqv
        have htend : Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X r ω)) :=
          ((hcont ω).tendsto r).comp hu_tend
        have hconst : Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 0) := by
          simp_rw [hzero]; exact tendsto_const_nhds
        exact tendsto_nhds_unique htend hconst

/-- **Riemann–Liouville fractional process** `B̃^v_r = ∫_v^r (r - u)^{H - 1/2} dW_u`: canonical
everywhere-continuous, strictly measurable modification vanishing on `(-∞, v]`. -/
def riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (v : ℝ) : ℝ → Ω → ℝ :=
  (exists_riemannLiouvilleFbm hW hH0 hH1 v).choose

/-- Coordinatewise `P`-a.e. identification of `riemannLiouvilleFbm` with the two-sided Wiener
integral of `rlKernelLp`. -/
theorem riemannLiouvilleFbm_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    riemannLiouvilleFbm hW hH0 hH1 v r =ᵐ[P] hW.wienerIntegralReal (rlKernelLp H hH0 v r) :=
  (exists_riemannLiouvilleFbm hW hH0 hH1 v).choose_spec.1 r

/-- Every sample path of `riemannLiouvilleFbm` is continuous on `ℝ`. -/
theorem continuous_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v : ℝ) (ω : Ω) :
    Continuous (riemannLiouvilleFbm hW hH0 hH1 v · ω) :=
  (exists_riemannLiouvilleFbm hW hH0 hH1 v).choose_spec.2.1 ω

/-- Every coordinate `riemannLiouvilleFbm hW hH0 hH1 v r` is measurable. -/
theorem measurable_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    Measurable (riemannLiouvilleFbm hW hH0 hH1 v r) :=
  (exists_riemannLiouvilleFbm hW hH0 hH1 v).choose_spec.2.2.1 r

/-- `riemannLiouvilleFbm hW hH0 hH1 v r ω = 0` for all `r ≤ v`. -/
theorem riemannLiouvilleFbm_of_le (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) {v r : ℝ} (hrv : r ≤ v) (ω : Ω) :
    riemannLiouvilleFbm hW hH0 hH1 v r ω = 0 :=
  (exists_riemannLiouvilleFbm hW hH0 hH1 v).choose_spec.2.2.2.1 ω r hrv

/-- `riemannLiouvilleFbm` is a Gaussian process on `ℝ`. -/
theorem isGaussianProcess_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v : ℝ) :
    IsGaussianProcess (riemannLiouvilleFbm hW hH0 hH1 v) P :=
  (hW.isGaussianProcess_wienerIntegralReal (rlKernelLp H hH0 v)).congr
    fun r ↦ (riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r).symm

/-- Every coordinate of `riemannLiouvilleFbm` has mean zero under `P`. -/
@[simp]
theorem integral_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v r : ℝ) :
    ∫ ω, riemannLiouvilleFbm hW hH0 hH1 v r ω ∂P = 0 := by
  rw [integral_congr_ae (riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r),
    hW.integral_wienerIntegralReal_eq_zero]

/-- Exact marginal variance of `riemannLiouvilleFbm`: for `v ≤ r`,
`Var[B̃^v_r; P] = (r - v) ^ (2 * H) / (2 * H)`. -/
@[simp, grind =]
theorem variance_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) {v r : ℝ} (hvr : v ≤ r) :
    Var[riemannLiouvilleFbm hW hH0 hH1 v r; P] = (r - v) ^ (2 * H) / (2 * H) := by
  rw [variance_congr (riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r),
    hW.variance_wienerIntegralReal, norm_rlKernelLp_sq hH0 hvr]

/-- Increment variance domination for `riemannLiouvilleFbm`: for all `v, r₁, r₂ : ℝ`,
`Var[B̃^v_{r₂} - B̃^v_{r₁}; P] ≤ mvnVarianceConst H * |r₂ - r₁| ^ (2 * H)`. -/
theorem variance_riemannLiouvilleFbm_sub_le (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v r₁ r₂ : ℝ) :
    Var[riemannLiouvilleFbm hW hH0 hH1 v r₂ - riemannLiouvilleFbm hW hH0 hH1 v r₁; P] ≤
      mvnVarianceConst H * |r₂ - r₁| ^ (2 * H) := by
  have hsub : riemannLiouvilleFbm hW hH0 hH1 v r₂ - riemannLiouvilleFbm hW hH0 hH1 v r₁ =ᵐ[P]
      hW.wienerIntegralReal (rlKernelLp H hH0 v r₂ - rlKernelLp H hH0 v r₁) := by
    rw [map_sub]
    filter_upwards [riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r₂,
      riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r₁,
      Lp.coeFn_sub (hW.wienerIntegralReal (rlKernelLp H hH0 v r₂))
        (hW.wienerIntegralReal (rlKernelLp H hH0 v r₁))] with ω h2 h1 hcoe
    simp only [Pi.sub_apply] at hcoe ⊢; rw [h2, h1, ← hcoe]
  rw [variance_congr hsub, hW.variance_wienerIntegralReal]
  exact norm_rlKernelLp_sub_sq_le hH0 hH1 v r₁ r₂

/-- Second increment moment domination:
`∫ ω, (B̃^v_{r₂} ω - B̃^v_{r₁} ω) ^ 2 ∂P ≤ mvnVarianceConst H * |r₂ - r₁| ^ (2 * H)`. -/
theorem integral_riemannLiouvilleFbm_sub_sq_le (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v r₁ r₂ : ℝ) :
    ∫ ω, (riemannLiouvilleFbm hW hH0 hH1 v r₂ ω - riemannLiouvilleFbm hW hH0 hH1 v r₁ ω) ^ 2 ∂P ≤
      mvnVarianceConst H * |r₂ - r₁| ^ (2 * H) := by
  have := hW.isProbabilityMeasure
  have hgp := isGaussianProcess_riemannLiouvilleFbm hW hH0 hH1 v
  have hvar := variance_eq_sub (hgp.hasGaussianLaw_sub (s := r₂) (t := r₁)).memLp_two
  have hmean : ∫ ω, (riemannLiouvilleFbm hW hH0 hH1 v r₂ ω -
      riemannLiouvilleFbm hW hH0 hH1 v r₁ ω) ∂P = 0 := by
    rw [integral_sub (hgp.hasGaussianLaw_eval _).integrable (hgp.hasGaussianLaw_eval _).integrable,
      integral_riemannLiouvilleFbm, integral_riemannLiouvilleFbm, sub_self]
  simp only [Pi.pow_apply, Pi.sub_apply] at hvar
  rw [hmean, zero_pow two_ne_zero, sub_zero] at hvar
  rw [← hvar]
  exact variance_riemannLiouvilleFbm_sub_le hW hH0 hH1 v r₁ r₂

/-- Shift invariance of the Riemann–Liouville process: `t ↦ B̃^v_{v + t}` has the same path law on
`ℝ → ℝ` as `B̃^0`. -/
theorem map_riemannLiouvilleFbm_shift (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (v : ℝ) :
    P.map (fun ω (t : ℝ) ↦ riemannLiouvilleFbm hW hH0 hH1 v (v + t) ω) =
      P.map (fun ω (t : ℝ) ↦ riemannLiouvilleFbm hW hH0 hH1 0 t ω) := by
  have := hW.isProbabilityMeasure
  let Y : ℝ → Ω → ℝ := fun t ω ↦ riemannLiouvilleFbm hW hH0 hH1 v (v + t) ω
  let Z : ℝ → Ω → ℝ := riemannLiouvilleFbm hW hH0 hH1 0
  have hY_gp : IsGaussianProcess Y P :=
    (isGaussianProcess_riemannLiouvilleFbm hW hH0 hH1 v).comp_right (fun t ↦ v + t)
  have hZ_gp : IsGaussianProcess Z P := isGaussianProcess_riemannLiouvilleFbm hW hH0 hH1 0
  have hY_meas (t : ℝ) : Measurable (Y t) := measurable_riemannLiouvilleFbm hW hH0 hH1 v (v + t)
  have hY_mean (t : ℝ) : ∫ ω, Y t ω ∂P = 0 := integral_riemannLiouvilleFbm hW hH0 hH1 v (v + t)
  have hY_cov (s t : ℝ) : cov[Y s, Y t; P] = cov[Z s, Z t; P] := by
    rw [cov_congr_ae' (riemannLiouvilleFbm_ae_eq hW hH0 hH1 v (v + s))
        (riemannLiouvilleFbm_ae_eq hW hH0 hH1 v (v + t)),
      cov_congr_ae' (riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 s)
        (riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 t),
      hW.covariance_wienerIntegralReal, hW.covariance_wienerIntegralReal,
      inner_rlKernelLp_add hH0 v s t]
  obtain ⟨_, h1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  obtain ⟨_, h2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (measurable_riemannLiouvilleFbm hW hH0 hH1 0) hZ_gp
    (integral_riemannLiouvilleFbm hW hH0 hH1 0) (fun _ _ ↦ rfl)
  exact h1.trans h2.symm

/-- Self-similar scaling of the Riemann–Liouville process at `v = 0`: for every `lam > 0`,
`t ↦ B̃^0 (lam ^ (1 / H) * t)` has the same path law as `t ↦ lam * B̃^0 t`. -/
theorem map_riemannLiouvilleFbm_scale (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) {lam : ℝ} (hlam : 0 < lam) :
    P.map (fun ω (t : ℝ) ↦ riemannLiouvilleFbm hW hH0 hH1 0 (lam ^ (1 / H) * t) ω) =
      P.map (fun ω (t : ℝ) ↦ lam * riemannLiouvilleFbm hW hH0 hH1 0 t ω) := by
  have := hW.isProbabilityMeasure
  let c : ℝ := lam ^ (1 / H)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  let Y : ℝ → Ω → ℝ := fun t ω ↦ riemannLiouvilleFbm hW hH0 hH1 0 (c * t) ω
  let Z : ℝ → Ω → ℝ := fun t ω ↦ lam * riemannLiouvilleFbm hW hH0 hH1 0 t ω
  have h0_gp := isGaussianProcess_riemannLiouvilleFbm hW hH0 hH1 0
  have hY_gp : IsGaussianProcess Y P := h0_gp.comp_right (fun t ↦ c * t)
  have hZ_gp : IsGaussianProcess Z P := by simpa [Z] using h0_gp.smul (fun _ : ℝ ↦ lam)
  have hY_meas (t : ℝ) : Measurable (Y t) := measurable_riemannLiouvilleFbm hW hH0 hH1 0 (c * t)
  have hZ_meas (t : ℝ) : Measurable (Z t) :=
    (measurable_riemannLiouvilleFbm hW hH0 hH1 0 t).const_mul lam
  have hY_mean (t : ℝ) : ∫ ω, Y t ω ∂P = 0 := integral_riemannLiouvilleFbm hW hH0 hH1 0 (c * t)
  have hZ_mean (t : ℝ) : ∫ ω, Z t ω ∂P = 0 := by
    rw [integral_const_mul, integral_riemannLiouvilleFbm, mul_zero]
  have hY_cov (s t : ℝ) : cov[Y s, Y t; P] = cov[Z s, Z t; P] := by
    rw [cov_congr_ae' (riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 (c * s))
        (riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 (c * t)),
      hW.covariance_wienerIntegralReal, inner_rlKernelLp_scale hH0 hc_pos s t,
      covariance_const_mul_left, covariance_const_mul_right,
      cov_congr_ae' (riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 s)
        (riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 t),
      hW.covariance_wienerIntegralReal]
    have hpow : c ^ (2 * H) = lam * lam := by
      dsimp only [c]
      rw [← Real.rpow_mul hlam.le, show 1 / H * (2 * H) = 2 by field_simp [hH0.ne'],
        Real.rpow_two, sq]
    rw [hpow, mul_assoc]
  obtain ⟨_, h1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  obtain ⟨_, h2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hZ_meas hZ_gp hZ_mean
    (fun _ _ ↦ rfl)
  exact h1.trans h2.symm

/-- **All-order $L^p$ moments of the $C^\alpha([s, t])$ Hölder seminorm of
`riemannLiouvilleFbm`** for every `0 < α < H`, `s < t`, `v : ℝ`, and `0 < p`. -/
theorem memLp_holderSeminorm_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P)
    {H α s t p : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hα0 : 0 < α) (hαH : α < H)
    (hst : s < t) (hp : 0 < p) (v : ℝ) :
    MemLp (fun ω ↦ holderSeminorm α s t (riemannLiouvilleFbm hW hH0 hH1 v · ω))
      (ENNReal.ofReal p) P := by
  have := hW.isProbabilityMeasure
  exact memLp_holderSeminorm_of_gaussian_increments (mvnVarianceConst_pos hH0 hH1).le hα0 hαH
    hst hp (isGaussianProcess_riemannLiouvilleFbm hW hH0 hH1 v)
    (integral_riemannLiouvilleFbm hW hH0 hH1 v)
    (continuous_riemannLiouvilleFbm hW hH0 hH1 v)
    (measurable_riemannLiouvilleFbm hW hH0 hH1 v)
    fun r₁ _ r₂ _ ↦ variance_riemannLiouvilleFbm_sub_le hW hH0 hH1 v r₁ r₂

/-- **Fernique exponential-square tail of `sup_{r ∈ [0, 1]} |B̃^0_r|`**. -/
theorem exists_integrable_exp_sq_sup_riemannLiouvilleFbm (hW : IsTwoSidedBrownianReal W P)
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ c > 0, Integrable (fun ω ↦ Real.exp (c * (⨆ r ∈ Icc (0 : ℝ) 1,
      |riemannLiouvilleFbm hW hH0 hH1 0 r ω|) ^ 2)) P := by
  have := hW.isProbabilityMeasure
  exact exists_integrable_exp_sq_sup_of_gaussian zero_le_one
    (isGaussianProcess_riemannLiouvilleFbm hW hH0 hH1 0)
    (integral_riemannLiouvilleFbm hW hH0 hH1 0)
    (continuous_riemannLiouvilleFbm hW hH0 hH1 0)
    (measurable_riemannLiouvilleFbm hW hH0 hH1 0)

/-- **Uniform Fernique exponential-square tail for unit-interval increments of `B̃^0`**: there
exist constants `c > 0` and `C > 0` independent of `k ≥ 0` such that
`∫ exp (c * (⨆ r ∈ Icc k (k + 1), |B̃^0_r - B̃^0_k|) ^ 2) ∂P ≤ C` for all `k ≥ 0`. -/
theorem exists_integrable_exp_sq_sup_riemannLiouvilleFbm_increment
    (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ c > 0, ∃ C : ℝ, ∀ k : ℝ, 0 ≤ k →
      Integrable (fun ω ↦ Real.exp (c * (⨆ r ∈ Icc k (k + 1),
        |riemannLiouvilleFbm hW hH0 hH1 0 r ω - riemannLiouvilleFbm hW hH0 hH1 0 k ω|) ^ 2)) P ∧
      ∫ ω, Real.exp (c * (⨆ r ∈ Icc k (k + 1),
        |riemannLiouvilleFbm hW hH0 hH1 0 r ω - riemannLiouvilleFbm hW hH0 hH1 0 k ω|) ^ 2) ∂P ≤
        C := by
  have := hW.isProbabilityMeasure
  obtain ⟨c, hc_pos, hint_B⟩ := exists_integrable_exp_sq_sup_mvnFbm hW hH0 hH1
  let B := mvnFbm hW hH0 hH1
  let Btl := riemannLiouvilleFbm hW hH0 hH1 0
  let C_bound : ℝ := ∫ ω, Real.exp (c * (⨆ r ∈ Icc (0 : ℝ) 1, |B r ω|) ^ 2) ∂P
  refine ⟨c, hc_pos, C_bound, fun k _ ↦ ?_⟩
  let X_k : ℝ → Ω → ℝ := fun u ω ↦ B (k + u) ω - B k ω
  let Y_k : ℝ → Ω → ℝ := fun u ω ↦ Btl (k + u) ω - Btl k ω
  let Z_k : ℝ → Ω → ℝ := fun u ω ↦ X_k u ω - Y_k u ω
  have hsup_shift (f : ℝ → ℝ) (hf : Continuous f) :
      (⨆ r ∈ Icc k (k + 1), |f r - f k|) = ⨆ u ∈ Icc (0 : ℝ) 1, |f (k + u) - f k| := by
    have hbdd1 : BddAbove (range fun r : ℝ ↦ ⨆ (_ : r ∈ Icc k (k + 1)), |f r - f k|) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.image (hf.sub continuous_const).abs).bddAbove
      refine ⟨max M 0, ?_⟩; rintro _ ⟨r, rfl⟩; dsimp only
      by_cases hr : r ∈ Icc k (k + 1)
      · rw [ciSup_pos hr]; exact (hM ⟨r, hr, rfl⟩).trans (le_max_left _ _)
      · rw [ciSup_neg hr]; exact Real.sSup_empty ▸ le_max_right _ _
    have hbdd2 : BddAbove (range fun u : ℝ ↦ ⨆ (_ : u ∈ Icc (0 : ℝ) 1), |f (k + u) - f k|) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hf.comp (continuous_const.add continuous_id)).sub
        continuous_const).abs).bddAbove
      refine ⟨max M 0, ?_⟩; rintro _ ⟨u, rfl⟩; dsimp only
      by_cases hu : u ∈ Icc (0 : ℝ) 1
      · rw [ciSup_pos hu]; exact (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)
      · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ le_max_right _ _
    apply le_antisymm
    · refine ciSup_le fun r ↦ ?_
      by_cases hr : r ∈ Icc k (k + 1)
      · rw [ciSup_pos hr]
        have hu : r - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact le_ciSup_of_le hbdd2 (r - k) (by rw [ciSup_pos hu, add_sub_cancel])
      · rw [ciSup_neg hr, Real.sSup_empty]
        exact le_ciSup_of_le hbdd2 0 (by rw [ciSup_pos ⟨le_rfl, zero_le_one⟩]; exact abs_nonneg _)
    · refine ciSup_le fun u ↦ ?_
      by_cases hu : u ∈ Icc (0 : ℝ) 1
      · rw [ciSup_pos hu]
        have hr : k + u ∈ Icc k (k + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact le_ciSup_of_le hbdd1 (k + u) (by rw [ciSup_pos hr])
      · rw [ciSup_neg hu, Real.sSup_empty]
        exact le_ciSup_of_le hbdd1 k (by rw [ciSup_pos ⟨le_rfl, by linarith⟩]; exact abs_nonneg _)
  let Φ_Y : Ω → C(Icc (0 : ℝ) 1, ℝ) := fun ω ↦
    ⟨fun u ↦ Y_k u.1 ω, ((continuous_riemannLiouvilleFbm hW hH0 hH1 0 ω).comp
      (continuous_const.add continuous_subtype_val)).sub continuous_const⟩
  let Φ_Z : Ω → C(Icc (0 : ℝ) 1, ℝ) := fun ω ↦
    ⟨fun u ↦ Z_k u.1 ω, (((continuous_mvnFbm hW hH0 hH1 ω).comp
      (continuous_const.add continuous_subtype_val)).sub continuous_const).sub
      (((continuous_riemannLiouvilleFbm hW hH0 hH1 0 ω).comp
      (continuous_const.add continuous_subtype_val)).sub continuous_const)⟩
  let Φ_X : Ω → C(Icc (0 : ℝ) 1, ℝ) := fun ω ↦
    ⟨fun u ↦ X_k u.1 ω, ((continuous_mvnFbm hW hH0 hH1 ω).comp
      (continuous_const.add continuous_subtype_val)).sub continuous_const⟩
  let Φ_B : Ω → C(Icc (0 : ℝ) 1, ℝ) := fun ω ↦
    ⟨fun u ↦ B u.1 ω, (continuous_mvnFbm hW hH0 hH1 ω).comp continuous_subtype_val⟩
  have hΦ_Y_meas : Measurable Φ_Y := ContinuousMap.measurable_iff_eval.mpr fun u ↦
    (measurable_riemannLiouvilleFbm hW hH0 hH1 0 (k + u.1)).sub
      (measurable_riemannLiouvilleFbm hW hH0 hH1 0 k)
  have hΦ_Z_meas : Measurable Φ_Z := ContinuousMap.measurable_iff_eval.mpr fun u ↦
    ((measurable_mvnFbm hW hH0 hH1 (k + u.1)).sub (measurable_mvnFbm hW hH0 hH1 k)).sub
      ((measurable_riemannLiouvilleFbm hW hH0 hH1 0 (k + u.1)).sub
        (measurable_riemannLiouvilleFbm hW hH0 hH1 0 k))
  have hΦ_X_meas : Measurable Φ_X := ContinuousMap.measurable_iff_eval.mpr fun u ↦
    (measurable_mvnFbm hW hH0 hH1 (k + u.1)).sub (measurable_mvnFbm hW hH0 hH1 k)
  have hΦ_B_meas : Measurable Φ_B := ContinuousMap.measurable_iff_eval.mpr fun u ↦
    measurable_mvnFbm hW hH0 hH1 u.1
  have hadd_Φ (ω : Ω) : Φ_Y ω + Φ_Z ω = Φ_X ω := by ext u; simp [Φ_Y, Φ_Z, Φ_X, Z_k]
  have hZ_ae (u : ℝ) : Z_k u =ᵐ[P] hW.wienerIntegralReal
      (mvnPastKernelLp H hH0 hH1 0 (k + u) - mvnPastKernelLp H hH0 hH1 0 k) := by
    have h1 := mvnPastKernelLp_add_rlKernelLp hH0 hH1 (u := 0) (r := k + u) le_rfl
    have h2 := mvnPastKernelLp_add_rlKernelLp hH0 hH1 (u := 0) (r := k) le_rfl
    have hsub_k : mvnPastKernelLp H hH0 hH1 0 (k + u) - mvnPastKernelLp H hH0 hH1 0 k =
        (mvnKernelLp H hH0 hH1 (k + u) - mvnKernelLp H hH0 hH1 k) -
          (rlKernelLp H hH0 0 (k + u) - rlKernelLp H hH0 0 k) := by rw [← h1, ← h2]; abel
    rw [hsub_k, map_sub, map_sub, map_sub]
    filter_upwards [mvnFbm_ae_eq hW hH0 hH1 (k + u), mvnFbm_ae_eq hW hH0 hH1 k,
      riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 (k + u), riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 k,
      Lp.coeFn_sub (hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 (k + u)) -
          hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 k))
        (hW.wienerIntegralReal (rlKernelLp H hH0 0 (k + u)) -
          hW.wienerIntegralReal (rlKernelLp H hH0 0 k)),
      Lp.coeFn_sub (hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 (k + u)))
        (hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 k)),
      Lp.coeFn_sub (hW.wienerIntegralReal (rlKernelLp H hH0 0 (k + u)))
        (hW.wienerIntegralReal (rlKernelLp H hH0 0 k))] with ω hB1 hB2 hR1 hR2 hc1 hc2 hc3
    simp only [Z_k, X_k, Y_k, B, Btl]
    rw [hc1, Pi.sub_apply, hc2, hc3, Pi.sub_apply, Pi.sub_apply, hB1, hB2, hR1, hR2]
  have hY_ae (u : ℝ) : Y_k u =ᵐ[P] hW.wienerIntegralReal
      (rlKernelLp H hH0 0 (k + u) - rlKernelLp H hH0 0 k) := by
    rw [map_sub]
    filter_upwards [riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 (k + u),
      riemannLiouvilleFbm_ae_eq hW hH0 hH1 0 k,
      Lp.coeFn_sub (hW.wienerIntegralReal (rlKernelLp H hH0 0 (k + u)))
        (hW.wienerIntegralReal (rlKernelLp H hH0 0 k))] with ω h1 h2 hc
    simp only [Y_k, Btl]; rw [hc, Pi.sub_apply, h1, h2]
  have hind_YZ : IndepFun Φ_Y Φ_Z P := by
    let K : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → Lp ℝ 2 (volume : Measure ℝ) :=
      Sum.elim (fun u ↦ rlKernelLp H hH0 0 (k + u.1) - rlKernelLp H hH0 0 k)
        (fun u ↦ mvnPastKernelLp H hH0 hH1 0 (k + u.1) - mvnPastKernelLp H hH0 hH1 0 k)
    have hgp : IsGaussianProcess
        (Sum.elim (fun (u : Icc (0 : ℝ) 1) ω ↦ Y_k u.1 ω)
          (fun (u : Icc (0 : ℝ) 1) ω ↦ Z_k u.1 ω)) P :=
      (hW.isGaussianProcess_wienerIntegralReal K).congr fun x ↦ by
        rcases x with u | u
        · exact (hY_ae u.1).symm
        · exact (hZ_ae u.1).symm
    have hcov0 (u₁ u₂ : Icc (0 : ℝ) 1) : cov[Y_k u₁.1, Z_k u₂.1; P] = 0 := by
      rw [cov_congr_ae' (hY_ae u₁.1) (hZ_ae u₂.1), hW.covariance_wienerIntegralReal, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_sub (rlKernelLp H hH0 0 (k + u₁.1)) (rlKernelLp H hH0 0 k),
        Lp.coeFn_sub (mvnPastKernelLp H hH0 hH1 0 (k + u₂.1)) (mvnPastKernelLp H hH0 hH1 0 k),
        coeFn_rlKernelLp hH0 0 (k + u₁.1), coeFn_rlKernelLp hH0 0 k,
        coeFn_mvnPastKernelLp hH0 hH1 0 (k + u₂.1), coeFn_mvnPastKernelLp hH0 hH1 0 k]
        with θ hs1 hs2 hr1 hr2 hp1 hp2
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hr1, hr2, hp1, hp2]
      simp only [RCLike.inner_apply, conj_trivial]
      by_cases hθ : θ ≤ 0
      · simp [rlKernel_apply, not_lt.mpr hθ]
      · simp [mvnPastKernel_apply, hθ]
    have hind_eval := hgp.indepFun_of_covariance_eq_zero
      (fun u ↦ ((measurable_riemannLiouvilleFbm hW hH0 hH1 0 _).sub
        (measurable_riemannLiouvilleFbm hW hH0 hH1 0 _)).aemeasurable)
      (fun u ↦ (((measurable_mvnFbm hW hH0 hH1 _).sub (measurable_mvnFbm hW hH0 hH1 _)).sub
        ((measurable_riemannLiouvilleFbm hW hH0 hH1 0 _).sub
          (measurable_riemannLiouvilleFbm hW hH0 hH1 0 _))).aemeasurable)
      hcov0
    have hcomap_Y : MeasurableSpace.comap Φ_Y inferInstance =
        MeasurableSpace.comap (fun ω (u : Icc (0 : ℝ) 1) ↦ Y_k u.1 ω) inferInstance := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
        MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]; rfl
    have hcomap_Z : MeasurableSpace.comap Φ_Z inferInstance =
        MeasurableSpace.comap (fun ω (u : Icc (0 : ℝ) 1) ↦ Z_k u.1 ω) inferInstance := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
        MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]; rfl
    change Indep (MeasurableSpace.comap Φ_Y inferInstance)
      (MeasurableSpace.comap Φ_Z inferInstance) P
    rw [hcomap_Y, hcomap_Z]; exact hind_eval
  have hZ_symm : P.map (fun ω ↦ -Φ_Z ω) = P.map Φ_Z := by
    let ι : C(Icc (0 : ℝ) 1, ℝ) → (Icc (0 : ℝ) 1 → ℝ) := fun f u ↦ f u
    have hι_meas : Measurable ι := measurable_pi_iff.mpr fun u ↦ ContinuousMap.measurable_eval u
    have hι_comap : MeasurableSpace.comap ι inferInstance =
        (inferInstance : MeasurableSpace C(Icc (0 : ℝ) 1, ℝ)) := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
        MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]; rfl
    have hZ_gp : IsGaussianProcess (fun (u : Icc (0 : ℝ) 1) ω ↦ Z_k u.1 ω) P :=
      (hW.isGaussianProcess_wienerIntegralReal
        (fun u : Icc (0 : ℝ) 1 ↦ mvnPastKernelLp H hH0 hH1 0 (k + u.1) -
          mvnPastKernelLp H hH0 hH1 0 k)).congr fun u ↦ (hZ_ae u.1).symm
    have hneg_gp : IsGaussianProcess (fun (u : Icc (0 : ℝ) 1) ω ↦ -Z_k u.1 ω) P := by
      simpa using hZ_gp.smul (fun _ : Icc (0 : ℝ) 1 ↦ (-1 : ℝ))
    have hZ_m (u : Icc (0 : ℝ) 1) : Measurable (fun ω ↦ Z_k u.1 ω) :=
      (ContinuousMap.measurable_eval u).comp hΦ_Z_meas
    have hZ_mean (u : Icc (0 : ℝ) 1) : ∫ ω, Z_k u.1 ω ∂P = 0 := by
      rw [integral_congr_ae (hZ_ae u.1), hW.integral_wienerIntegralReal_eq_zero]
    have hneg_mean (u : Icc (0 : ℝ) 1) : ∫ ω, (-Z_k u.1 ω) ∂P = 0 := by
      rw [integral_neg, hZ_mean, neg_zero]
    have hneg_cov (u₁ u₂ : Icc (0 : ℝ) 1) :
        cov[fun ω ↦ -Z_k u₁.1 ω, fun ω ↦ -Z_k u₂.1 ω; P] = cov[Z_k u₁.1, Z_k u₂.1; P] := by
      change cov[-Z_k u₁.1, -Z_k u₂.1; P] = cov[Z_k u₁.1, Z_k u₂.1; P]
      rw [covariance_neg_left, covariance_neg_right, neg_neg]
    obtain ⟨_, h1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess (fun u ↦ (hZ_m u).neg)
      hneg_gp hneg_mean hneg_cov
    obtain ⟨_, h2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hZ_m hZ_gp hZ_mean
      (fun _ _ ↦ rfl)
    have hmap_eq : (P.map (fun ω ↦ -Φ_Z ω)).map ι = (P.map Φ_Z).map ι := by
      have hneg_m : Measurable (fun ω ↦ -Φ_Z ω) := measurable_neg.comp hΦ_Z_meas
      rw [Measure.map_map hι_meas hneg_m, Measure.map_map hι_meas hΦ_Z_meas]
      exact h1.trans h2.symm
    ext S hS
    have hS' : MeasurableSet[MeasurableSpace.comap ι inferInstance] S := hι_comap ▸ hS
    obtain ⟨T, hT, rfl⟩ := hS'
    have h := congrArg (fun ν : Measure (Icc (0 : ℝ) 1 → ℝ) ↦ ν T) hmap_eq
    rwa [Measure.map_apply hι_meas hT, Measure.map_apply hι_meas hT] at h
  have hX_eq_B : P.map Φ_X = P.map Φ_B := by
    let ι : C(Icc (0 : ℝ) 1, ℝ) → (Icc (0 : ℝ) 1 → ℝ) := fun f u ↦ f u
    have hι_meas : Measurable ι := measurable_pi_iff.mpr fun u ↦ ContinuousMap.measurable_eval u
    have hι_comap : MeasurableSpace.comap ι inferInstance =
        (inferInstance : MeasurableSpace C(Icc (0 : ℝ) 1, ℝ)) := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
        MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]; rfl
    have hshift := map_mvnFbm_shift hW hH0 hH1 k
    have hres_meas : Measurable (fun (f : ℝ → ℝ) (u : Icc (0 : ℝ) 1) ↦ f u.1) :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    have hmap_eq : (P.map Φ_X).map ι = (P.map Φ_B).map ι := by
      rw [Measure.map_map hι_meas hΦ_X_meas, Measure.map_map hι_meas hΦ_B_meas]
      have h1 := congrArg (Measure.map (fun (f : ℝ → ℝ) (u : Icc (0 : ℝ) 1) ↦ f u.1)) hshift
      have hm1 : Measurable (fun ω (t : ℝ) ↦ mvnFbm hW hH0 hH1 (k + t) ω - mvnFbm hW hH0 hH1 k ω) :=
        measurable_pi_iff.mpr fun t ↦
          (measurable_mvnFbm hW hH0 hH1 (k + t)).sub (measurable_mvnFbm hW hH0 hH1 k)
      have hm2 : Measurable (fun ω (t : ℝ) ↦ mvnFbm hW hH0 hH1 t ω) :=
        measurable_pi_iff.mpr (measurable_mvnFbm hW hH0 hH1)
      rw [Measure.map_map hres_meas hm1, Measure.map_map hres_meas hm2] at h1
      exact h1
    ext S hS
    have hS' : MeasurableSet[MeasurableSpace.comap ι inferInstance] S := hι_comap ▸ hS
    obtain ⟨T, hT, rfl⟩ := hS'
    have h := congrArg (fun ν : Measure (Icc (0 : ℝ) 1 → ℝ) ↦ ν T) hmap_eq
    rwa [Measure.map_apply hι_meas hT, Measure.map_apply hι_meas hT] at h
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hnorm_eq (f : ℝ → ℝ) (hf : Continuous f) :
      ‖(⟨fun u : Icc (0 : ℝ) 1 ↦ f u.1, hf.comp continuous_subtype_val⟩ :
          C(Icc (0 : ℝ) 1, ℝ))‖ = ⨆ u ∈ Icc (0 : ℝ) 1, |f u| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    have hbdd_sub : BddAbove (range fun u : Icc (0 : ℝ) 1 ↦ |f u.1|) := by
      have hc : IsCompact ((fun u : Icc (0 : ℝ) 1 ↦ |f u.1|) '' univ) :=
        isCompact_univ.image (hf.comp continuous_subtype_val).abs
      simpa only [image_univ] using hc.bddAbove
    have hbdd_real : BddAbove (range fun u : ℝ ↦ ⨆ (_ : u ∈ Icc (0 : ℝ) 1), |f u|) := by
      obtain ⟨M, hM⟩ := hbdd_sub
      refine ⟨max M 0, ?_⟩; rintro _ ⟨u, rfl⟩; dsimp only
      by_cases hu : u ∈ Icc (0 : ℝ) 1
      · rw [ciSup_pos hu]; exact (hM ⟨⟨u, hu⟩, rfl⟩).trans (le_max_left _ _)
      · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ le_max_right _ _
    apply le_antisymm
    · refine ciSup_le fun u ↦ ?_
      rw [Real.norm_eq_abs]; exact le_ciSup_of_le hbdd_real u.1 (by rw [ciSup_pos u.2]; rfl)
    · refine ciSup_le fun u ↦ ?_
      by_cases hu : u ∈ Icc (0 : ℝ) 1
      · rw [ciSup_pos hu]; exact le_ciSup_of_le hbdd_sub ⟨u, hu⟩ (by simp [Real.norm_eq_abs])
      · rw [ciSup_neg hu, Real.sSup_empty]
        exact (abs_nonneg (f 0)).trans
          (le_ciSup_of_le hbdd_sub ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (by simp [Real.norm_eq_abs]))
  have hnorm_B (ω : Ω) : ‖Φ_B ω‖ = ⨆ r ∈ Icc (0 : ℝ) 1, |B r ω| :=
    hnorm_eq (B · ω) (continuous_mvnFbm hW hH0 hH1 ω)
  have hnorm_Y (ω : Ω) : ‖Φ_Y ω‖ = ⨆ r ∈ Icc k (k + 1), |Btl r ω - Btl k ω| := by
    rw [hsup_shift (Btl · ω) (continuous_riemannLiouvilleFbm hW hH0 hH1 0 ω)]
    exact hnorm_eq (fun u ↦ Btl (k + u) ω - Btl k ω)
      (((continuous_riemannLiouvilleFbm hW hH0 hH1 0 ω).comp
        (continuous_const.add continuous_id)).sub continuous_const)
  have hY_lint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω‖ ^ 2)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_B ω‖ ^ 2)) ∂P := by
    have hprod_eq : P.map (fun ω ↦ (Φ_Y ω, Φ_Z ω)) = (P.map Φ_Y).prod (P.map Φ_Z) :=
      hind_YZ.map_prod_eq_prod_map_map hΦ_Y_meas.aemeasurable hΦ_Z_meas.aemeasurable
    have hprod_neg : P.map (fun ω ↦ (Φ_Y ω, -Φ_Z ω)) = P.map (fun ω ↦ (Φ_Y ω, Φ_Z ω)) := by
      have h1 : (fun ω ↦ (Φ_Y ω, -Φ_Z ω)) = (Prod.map id Neg.neg) ∘ (fun ω ↦ (Φ_Y ω, Φ_Z ω)) := rfl
      rw [h1, ← Measure.map_map (measurable_id.prodMap measurable_neg) (hΦ_Y_meas.prodMk hΦ_Z_meas),
        hprod_eq, ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
        Measure.map_map measurable_neg hΦ_Z_meas]
      change (P.map Φ_Y).prod (P.map (fun ω ↦ -Φ_Z ω)) = (P.map Φ_Y).prod (P.map Φ_Z)
      rw [hZ_symm]
    have hsame_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2)) ∂P := by
      let f : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) → ℝ≥0∞ :=
        fun p ↦ ENNReal.ofReal (Real.exp (c * ‖p.1 + p.2‖ ^ 2))
      have hf_m : Measurable f := by fun_prop
      have h1 := lintegral_map (μ := P) hf_m (hΦ_Y_meas.prodMk (measurable_neg.comp hΦ_Z_meas))
      have h2 := lintegral_map (μ := P) hf_m (hΦ_Y_meas.prodMk hΦ_Z_meas)
      have h1' : ∫⁻ a, f a ∂P.map (fun ω ↦ (Φ_Y ω, -Φ_Z ω)) =
          ∫⁻ ω, f (Φ_Y ω, -Φ_Z ω) ∂P := h1
      rw [hprod_neg] at h1'
      have hsub : ∀ ω, f (Φ_Y ω, -Φ_Z ω) = ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) :=
        fun ω ↦ by simp [f, sub_eq_add_neg]
      simp_rw [← hsub]
      exact h1'.symm.trans h2
    have hpt_le (ω : Ω) : Real.exp (c * ‖Φ_Y ω‖ ^ 2) ≤
        (Real.exp (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2) + Real.exp (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) / 2 := by
      have htri : ‖Φ_Y ω‖ ≤ (‖Φ_Y ω + Φ_Z ω‖ + ‖Φ_Y ω - Φ_Z ω‖) / 2 := by
        have h2 : (2 : ℝ) • Φ_Y ω = (Φ_Y ω + Φ_Z ω) + (Φ_Y ω - Φ_Z ω) := by
          rw [two_smul]; abel
        have h3 := norm_add_le (Φ_Y ω + Φ_Z ω) (Φ_Y ω - Φ_Z ω)
        rw [← h2, norm_smul, Real.norm_ofNat] at h3; linarith
      have hsq : ‖Φ_Y ω‖ ^ 2 ≤ (‖Φ_Y ω + Φ_Z ω‖ ^ 2 + ‖Φ_Y ω - Φ_Z ω‖ ^ 2) / 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖Φ_Y ω + Φ_Z ω‖ - ‖Φ_Y ω - Φ_Z ω‖)]
      have hconv : Real.exp (c * ‖Φ_Y ω‖ ^ 2) ≤
          Real.exp ((1 / 2 : ℝ) * (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2) +
            (1 / 2 : ℝ) * (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [hc_pos])
      exact hconv.trans (by
        have h := convexOn_exp.2 (mem_univ (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2))
          (mem_univ (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h; linarith)
    have h2le : 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω‖ ^ 2)) ∂P ≤
        2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2)) ∂P := by
      calc 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω‖ ^ 2)) ∂P
          = ∫⁻ ω, ENNReal.ofReal (2 * Real.exp (c * ‖Φ_Y ω‖ ^ 2)) ∂P := by
            rw [← lintegral_const_mul 2 (by fun_prop)]
            refine lintegral_congr fun ω ↦ ?_
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2) +
              Real.exp (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) ∂P :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (by linarith [hpt_le ω])
        _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2)) ∂P) +
            ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω - Φ_Z ω‖ ^ 2)) ∂P := by
            simp_rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
            exact lintegral_add_left (by fun_prop) _
        _ = 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω + Φ_Z ω‖ ^ 2)) ∂P := by
            rw [hsame_lint, two_mul]
    have hle_sum : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_Y ω‖ ^ 2)) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖Φ_X ω‖ ^ 2)) ∂P := by
      have h1 := (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp h2le
      simpa only [hadd_Φ] using h1
    refine hle_sum.trans_eq ?_
    have hm : Measurable (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ ENNReal.ofReal (Real.exp (c * ‖g‖ ^ 2))) :=
      by fun_prop
    rw [← lintegral_map hm hΦ_X_meas, hX_eq_B, lintegral_map hm hΦ_B_meas]
  have hint_B_norm : Integrable (fun ω ↦ Real.exp (c * ‖Φ_B ω‖ ^ 2)) P :=
    hint_B.congr (.of_forall fun ω ↦ by dsimp only; rw [hnorm_B])
  have hint_Y_norm : Integrable (fun ω ↦ Real.exp (c * ‖Φ_Y ω‖ ^ 2)) P := by
    refine ⟨(by fun_prop : Measurable fun ω ↦ Real.exp (c * ‖Φ_Y ω‖ ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hY_lint_le.trans_lt
      ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
        hint_B_norm.hasFiniteIntegral)
  have hint_eq : Integrable (fun ω ↦ Real.exp (c * (⨆ r ∈ Icc k (k + 1),
      |Btl r ω - Btl k ω|) ^ 2)) P :=
    hint_Y_norm.congr (.of_forall fun ω ↦ by dsimp only; rw [hnorm_Y])
  refine ⟨hint_eq, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_Y_norm
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  have h2 := ofReal_integral_eq_lintegral_ofReal hint_B_norm
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hle_int : ∫ ω, Real.exp (c * ‖Φ_Y ω‖ ^ 2) ∂P ≤ ∫ ω, Real.exp (c * ‖Φ_B ω‖ ^ 2) ∂P := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le), h1, h2]
    exact hY_lint_le
  simpa only [hnorm_Y, hnorm_B, C_bound] using hle_int

end RiemannLiouville

end ProbabilityTheory
