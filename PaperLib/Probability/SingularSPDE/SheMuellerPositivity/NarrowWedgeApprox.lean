/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildUniqueness
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.NarrowWedgeMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardNarrowWedge
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.BarrierGeometry
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Bdg
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Narrow-Wedge Heat-Kernel Approximation and Small-Time `L^4` Fluctuation Bounds

Under standard Lean axioms, stochastic-analytic infrastructure approximating the narrow-wedge
($\delta_0$) mild
solution $\mathcal{Z}$ of the 1D whole-line multiplicative stochastic heat equation
$\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z + \lambda Z\,\xi$ by heat-kernel-initialized
mild solutions $Z^{(\eta)}$ with initial data $G_\alpha(\eta, \cdot)$ as $\eta \downarrow 0^+$,
together with all-$L^{2p}$ Gaussian envelopes and parabolic-rescaled small-time $L^4$ fluctuation
bounds for $\mathcal{Z}$:

1. **Continuous heat-kernel initial datum `heatKernelInit`**: continuous map
   $x \mapsto G_\alpha(\eta, x)$ with nonnegativity and sub-exponential growth.
2. **Uniform-in-$\eta$ Gaussian second-moment envelope
   `exists_uniform_gaussian_envelope_heatKernelInit`**: exact Volterra–Gamma iteration showing
   $\mathbb{E}[Z^{(\eta)}(t, x)^2] \le M_0 G_\alpha(t + \eta, x)^2$ with $M_0$ depending only
   on $(\alpha, \lambda, T)$, uniformly in $\eta > 0$ and the underlying probability space.
3. **$L^2(\mu)$ heat-kernel approximation `tendsto_integral_sq_heatKernelInit_sub_narrowWedge`**:
   convergence $\mathbb{E}[(Z^{(\eta)}(t, x) - \mathcal{Z}(t, x))^2] \to 0$ as $\eta \downarrow 0^+$
   for every $(t, x) \in (0, T] \times \mathbb{R}$, proved via a 3-term Volterra–Gamma iteration.
4. **All-$L^{2p}$ envelopes and small-time $L^4$ narrow-wedge fluctuation bounds**:
   `exists_narrowWedge_lp_moments` transfers all-$L^{2p}$ Gaussian envelopes to any narrow-wedge
   mild solution via pathwise uniqueness, and `exists_narrowWedge_small_time_L4_bounds` proves
   the parabolic-rescaled pointwise and spatial-increment $L^4$ bounds for
   $\mathcal{Z}(t_1, x) - G_\alpha(t_1, x)$ on $|x|, |x'| \le \sqrt{\alpha t_1}$.

## Main declarations

* `ProbabilityTheory.SheCore.heatKernelInit`, `ProbabilityTheory.SheCore.heatKernelInit_def`,
  `ProbabilityTheory.SheCore.heatKernelInit_apply`,
  `ProbabilityTheory.SheCore.heatKernelInit_nonneg`,
  `ProbabilityTheory.SheCore.hasSubexpGrowth_heatKernelInit`.
* `ProbabilityTheory.SheCore.exists_uniform_gaussian_envelope_heatKernelInit`.
* `ProbabilityTheory.SheCore.tendsto_integral_sq_heatKernelInit_sub_narrowWedge`.
* `ProbabilityTheory.SheCore.exists_narrowWedge_lp_moments`.
* `ProbabilityTheory.SheCore.exists_narrowWedge_small_time_L4_bounds`.
* `ProbabilityTheory.SheCore.exists_narrowWedge_approx_nontrivial`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Continuous Heat-Kernel Initial Datum -/

section HeatKernelInit

/-- Continuous heat-kernel initial datum $x \mapsto G_\alpha(\eta, x)$ in $C(\mathbb{R})$
(identically zero unless $\alpha > 0$ and $\eta > 0$). -/
noncomputable def heatKernelInit (α η : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ lineHeatKernel α η x, by
    by_cases h : 0 < α ∧ 0 < η
    · have hcongr : lineHeatKernel α η = fun x ↦
          (2 * Real.pi * α * η) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * η)) :=
        funext (lineHeatKernel_of_pos h.1 h.2)
      rw [show (fun x ↦ lineHeatKernel α η x) = lineHeatKernel α η from rfl, hcongr]
      fun_prop
    · have hcongr : (fun x ↦ lineHeatKernel α η x) = fun _ ↦ (0 : ℝ) :=
        funext fun x ↦ by simp [lineHeatKernel_def, h]
      rw [hcongr]
      exact continuous_const⟩

/-- Definitional formula for `heatKernelInit`. -/
lemma heatKernelInit_def (α η : ℝ) :
    heatKernelInit α η = ⟨fun x ↦ lineHeatKernel α η x, (heatKernelInit α η).continuous⟩ := rfl

/-- Pointwise evaluation of `heatKernelInit`. -/
@[simp, grind =] lemma heatKernelInit_apply (α η x : ℝ) :
    heatKernelInit α η x = lineHeatKernel α η x := rfl

/-- Nonnegativity $0 \le \mathrm{heatKernelInit}(\alpha, \eta)(x)$. -/
theorem heatKernelInit_nonneg (α η x : ℝ) : 0 ≤ heatKernelInit α η x :=
  lineHeatKernel_nonneg α η x

/-- Every heat-kernel initial datum `heatKernelInit α η` has sub-exponential growth (in fact, is
globally bounded). -/
theorem hasSubexpGrowth_heatKernelInit (α η : ℝ) : HasSubexpGrowth (heatKernelInit α η) := by
  by_cases h : 0 < α ∧ 0 < η
  · rcases h with ⟨hα, hη⟩
    refine ⟨(2 * Real.pi * α * η) ^ (-(1 / 2 : ℝ)), by positivity, 0, le_rfl, fun x ↦ ?_⟩
    rw [heatKernelInit_apply, abs_of_nonneg (lineHeatKernel_nonneg α η x),
      lineHeatKernel_of_pos hα hη, zero_mul, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by positivity)))
  · refine ⟨0, le_rfl, 0, le_rfl, fun x ↦ ?_⟩
    simp [heatKernelInit_apply, lineHeatKernel_def, h]

end HeatKernelInit

/-! ### Private Volterra–Gamma and Walsh Second-Moment Helpers -/

section VolterraHelpers

private lemma integral_const_add_walsh_sq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {f : Ω → ℝ} (c : ℝ)
    (hf : f =ᵐ[μ] fun ω ↦ c + J H ω) :
    ∫ ω, f ω ^ 2 ∂μ = c ^ 2 + ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, ∫ ω, (H (s, y) ω) ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨hJ_lp, hJ_mean, _⟩ := hJ.isometry H hH
  have hJ_int : Integrable (fun ω ↦ 2 * c * J H ω) μ := (hJ_lp.integrable one_le_two).const_mul _
  have hJ_sq : Integrable (fun ω ↦ (J H ω) ^ 2) μ := hJ_lp.integrable_sq
  have h1 : Integrable (fun ω ↦ c ^ 2 + 2 * c * J H ω) μ := (integrable_const _).add hJ_int
  rw [integral_congr_ae (hf.mono fun ω hω ↦ show
      f ω ^ 2 = (c ^ 2 + 2 * c * J H ω) + (J H ω) ^ 2 by rw [hω]; ring),
    integral_add h1 hJ_sq, integral_add (integrable_const _) hJ_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    MeasureTheory.integral_const_mul, hJ_mean, mul_zero, add_zero,
    IsLineWalshIntegralFor.isometry_iterated hJ hH]

private lemma lineHeatKernel_sq_le_inv {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (x : ℝ) :
    lineHeatKernel α u x ^ 2 ≤ (2 * Real.pi * α * u)⁻¹ := by
  rw [lineHeatKernel_of_pos hα hu, mul_pow]
  have hexp : Real.exp (-(x ^ 2) / (2 * α * u)) ^ 2 ≤ 1 := by
    have h1 : Real.exp (-(x ^ 2) / (2 * α * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by positivity))
    nlinarith [Real.exp_pos (-(x ^ 2) / (2 * α * u))]
  have hpre : ((2 * Real.pi * α * u) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * Real.pi * α * u)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpre]
  exact mul_le_of_le_one_right (by positivity) hexp

private lemma integral_lineHeatKernel_sq_conv_shift_le {α s t η : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hst : s < t) (hη : 0 < η) (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α (s + η) y ^ 2 ≤
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt (t / ((t - s) * s)) *
        lineHeatKernel α (t + η) x ^ 2 := by
  have hconv : ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α (s + η) y ^ 2 =
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt ((t + η) / ((t - s) * (s + η))) *
        lineHeatKernel α (t + η) x ^ 2 := by
    simpa only [add_sub_add_right_eq_sub] using
      integral_lineHeatKernel_sq_conv hα (s := s + η) (t := t + η) (by linarith) (by linarith) x
  rw [hconv]
  have hts : 0 < t - s := sub_pos.mpr hst
  have hsq : Real.sqrt ((t + η) / ((t - s) * (s + η))) ≤ Real.sqrt (t / ((t - s) * s)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : t * ((t - s) * (s + η)) - (t + η) * ((t - s) * s) = (t - s) ^ 2 * η := by ring
    linarith [mul_nonneg (sq_nonneg (t - s)) hη.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg _)

private lemma sqrt_div_sub_mul_eq {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo 0 t) :
    Real.sqrt (t / ((t - s) * s)) =
      Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [Real.sqrt_div ht.le, Real.sqrt_mul hts.le, Real.rpow_neg hts.le, Real.rpow_neg hs.1.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv]

/-- Unified Beta–Volterra sequence
`Γ(c) * (C * √π)^k * t^(k/2 + c - 1/2) / Γ(k/2 + c)` covering both the regular narrow-wedge
sequence (`c = 1/2`) and the `t^(-1/4)` singular sequence (`c = 1/4`). -/
private noncomputable def betaVolterraSeq (c C : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.Gamma c * (C * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2 + c - 1 / 2) /
    Real.Gamma ((k : ℝ) / 2 + c)

private lemma betaVolterraSeq_zero {c : ℝ} (hc : 0 < c) (C t : ℝ) :
    betaVolterraSeq c C 0 t = t ^ (c - 1 / 2) := by
  dsimp only [betaVolterraSeq]
  rw [Nat.cast_zero, pow_zero, zero_div, zero_add, mul_one,
    mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hc).ne']

private lemma betaVolterraSeq_nonneg {c C t : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ betaVolterraSeq c C k t := by
  dsimp only [betaVolterraSeq]
  have hG1 : 0 < Real.Gamma c := Real.Gamma_pos_of_pos hc
  have hG2 : 0 < Real.Gamma ((k : ℝ) / 2 + c) := Real.Gamma_pos_of_pos (by positivity)
  have hrp : 0 ≤ t ^ ((k : ℝ) / 2 + c - 1 / 2) := Real.rpow_nonneg ht _
  positivity

private lemma integrableOn_sqrt_volterra_betaSeq {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)) * betaVolterraSeq c C k s)
      (Ioc 0 t) := by
  let a : ℝ := Real.Gamma c * (C * Real.sqrt Real.pi) ^ k / Real.Gamma ((k : ℝ) / 2 + c)
  have hβ : -(1 / 2 : ℝ) < (k : ℝ) / 2 + c - 1 / 2 := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
  have hcongr : EqOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)) * betaVolterraSeq c C k s)
      (fun s ↦ (a * Real.sqrt t) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (((k : ℝ) / 2 + c - 1 / 2) - 1 / 2))) (Ioo 0 t) :=
    fun s hs ↦ by
      dsimp only
      rw [sqrt_div_sub_mul_eq ht hs]
      have hpow : s ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2 + c - 1 / 2) =
          s ^ (((k : ℝ) / 2 + c - 1 / 2) - 1 / 2) := by
        rw [← Real.rpow_add hs.1]; ring_nf
      dsimp only [betaVolterraSeq, a]
      rw [← hpow]; ring
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hi : IntegrableOn (fun s ↦ (a * Real.sqrt t) *
      ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (((k : ℝ) / 2 + c - 1 / 2) - 1 / 2))) (Ioo 0 t) :=
    ((integrableOn_beta_volterra ht hβ).mono_set Ioo_subset_Ioc_self).const_mul _
  exact hi.congr_fun hcongr.symm measurableSet_Ioo

private lemma integral_sqrt_volterra_betaSeq {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    C * ∫ s in Ioc (0 : ℝ) t, Real.sqrt (t / ((t - s) * s)) * betaVolterraSeq c C k s =
      betaVolterraSeq c C (k + 1) t := by
  let a : ℝ := Real.Gamma c * (C * Real.sqrt Real.pi) ^ k / Real.Gamma ((k : ℝ) / 2 + c)
  have hβ : -(1 / 2 : ℝ) < (k : ℝ) / 2 + c - 1 / 2 := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
  have hGne : Real.Gamma ((k : ℝ) / 2 + c) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcongr : EqOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)) * betaVolterraSeq c C k s)
      (fun s ↦ (a * Real.sqrt t) *
        ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (((k : ℝ) / 2 + c - 1 / 2) - 1 / 2))) (Ioo 0 t) :=
    fun s hs ↦ by
      dsimp only
      rw [sqrt_div_sub_mul_eq ht hs]
      have hpow : s ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2 + c - 1 / 2) =
          s ^ (((k : ℝ) / 2 + c - 1 / 2) - 1 / 2) := by
        rw [← Real.rpow_add hs.1]; ring_nf
      dsimp only [betaVolterraSeq, a]
      rw [← hpow]; ring
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_const_mul, mul_assoc a (Real.sqrt t),
    beta_volterra_integral ht hβ, Real.Gamma_one_half_eq]
  dsimp only [betaVolterraSeq, a]
  rw [show ((k : ℝ) / 2 + c - 1 / 2) + 1 / 2 = (k : ℝ) / 2 + c by ring,
    show (k : ℝ) / 2 + c - 1 / 2 + 1 = ((k + 1 : ℕ) : ℝ) / 2 + c by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) / 2 + c - 1 / 2 = (k : ℝ) / 2 + c by push_cast; ring, pow_succ]
  field_simp [hGne]

private noncomputable def subexpVolterraSeq (C : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (C * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) / Real.Gamma (1 + (k : ℝ) / 2)

private lemma subexpVolterraSeq_zero (C t : ℝ) : subexpVolterraSeq C 0 t = 1 := by
  simp [subexpVolterraSeq, Real.Gamma_one]

private lemma subexpVolterraSeq_nonneg {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ subexpVolterraSeq C k t := by
  dsimp only [subexpVolterraSeq]
  have hG : 0 < Real.Gamma (1 + (k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma integrableOn_rpow_subexpVolterraSeq (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C k s) (Ioc 0 t) := by
  let a : ℝ := (C * Real.sqrt Real.pi) ^ k / Real.Gamma (1 + (k : ℝ) / 2)
  have heq : (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C k s) =
      fun s ↦ a * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (((k : ℝ) / 2 + 1 / 2) - 1 / 2)) := by
    ext s; dsimp only [subexpVolterraSeq, a]; ring_nf
  rw [heq]
  exact (integrableOn_beta_volterra ht (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity])
    ).const_mul a

private lemma integral_rpow_subexpVolterraSeq (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    C * ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C k s =
      subexpVolterraSeq C (k + 1) t := by
  let a : ℝ := (C * Real.sqrt Real.pi) ^ k / Real.Gamma (1 + (k : ℝ) / 2)
  have hγ : -1 < (k : ℝ) / 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
  have hGne : Real.Gamma (1 + (k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have heq : (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C k s) =
      fun s ↦ a * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2)) := by
    ext s; dsimp only [subexpVolterraSeq, a]; ring
  rw [heq, MeasureTheory.integral_const_mul, integral_Ioc_rpow_half_sub ht hγ,
    Real.Gamma_one_half_eq]
  dsimp only [subexpVolterraSeq, a]
  rw [show (k : ℝ) / 2 + 1 = 1 + (k : ℝ) / 2 by ring,
    show (k : ℝ) / 2 + 3 / 2 = 1 + ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (k : ℝ) / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring, pow_succ]
  field_simp [hGne]

end VolterraHelpers

/-! ### Uniform-in-`η` Gaussian Second-Moment Envelope for `Z^{(η)}` -/

section UniformGaussianEnvelope

private lemma heatKernelInit_volterra_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam η : ℝ} (hα : 0 < α) (hη : 0 < η)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) Z)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : ℝ) :
    ∫ ω, Z ω ⟨t, ⟨ht.1.le, ht.2⟩⟩ x ^ 2 ∂μ =
      lineHeatKernel α (t + η) x ^ 2 +
        ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ,
          ∫ ω, (lineSheMildIntegrand α lam Z ⟨t, ⟨ht.1.le, ht.2⟩⟩ x (s, y) ω) ^ 2 ∂μ := by
  let t' : Icc (0 : ℝ) T := ⟨t, ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨hP, hmild⟩ := hZ.mild_eq t' ht.1 x
  have hprop : lineHeatPropagator α t'.1 (heatKernelInit α η) x = lineHeatKernel α (t + η) x :=
    lineHeatPropagator_lineHeatKernel hα ht.1 hη x
  rw [integral_const_add_walsh_sq hJ hP _ (by simpa only [hprop] using hmild)]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1; ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) t
  · simp only [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]; rfl
  · by_cases hs0 : s ∈ Ioi (0 : ℝ)
    · have hnot : ¬ (0 < s ∧ s ≤ t'.1) := fun h ↦ hs ⟨h.1, h.2⟩
      have h0 : ∀ y ω, lineSheMildIntegrand α lam Z t' x (s, y) ω = 0 := fun y ω ↦ by
        simp [lineSheMildIntegrand_def, hnot]
      simp [hs, hs0, h0]
    · simp [hs, hs0]

private lemma heatKernelInit_volterra_iter {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam η B a : ℝ} (hα : 0 < α) (hη : 0 < η) (hB : 0 ≤ B)
    (ha : 0 ≤ a) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) Z)
    (hgrow : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∫ ω, Z ω t x ^ 2 ∂μ ≤ B * Real.exp (a * |x|)) :
    let C₁ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
    let C₂ : ℝ := lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * T / 4)
    ∀ (N : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : ℝ),
      ∫ ω, Z ω ⟨t, ⟨ht.1.le, ht.2⟩⟩ x ^ 2 ∂μ ≤
        (∑ k ∈ Finset.range N, betaVolterraSeq (1 / 2) C₁ k t) * lineHeatKernel α (t + η) x ^ 2 +
          B * subexpVolterraSeq C₂ N t * Real.exp (a * |x|) := by
  intro C₁ C₂ N
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  induction N with
  | zero =>
    intro t ht x
    simpa [subexpVolterraSeq_zero] using hgrow ⟨t, ⟨ht.1.le, ht.2⟩⟩ x
  | succ N ih =>
    intro t ht x
    let t' : Icc (0 : ℝ) T := ⟨t, ⟨ht.1.le, ht.2⟩⟩
    rw [heatKernelInit_volterra_eq hα hη hJ hZ ht x]
    let g₁ : ℝ → ℝ := fun s ↦ (C₁ * lineHeatKernel α (t + η) x ^ 2) *
      ∑ k ∈ Finset.range N, Real.sqrt (t / ((t - s) * s)) * betaVolterraSeq (1 / 2) C₁ k s
    let g₂ : ℝ → ℝ := fun s ↦ (C₂ * B * Real.exp (a * |x|)) *
      ((t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C₂ N s)
    have hg₁_int : IntegrableOn g₁ (Ioc 0 t) :=
      (integrable_finsetSum _ fun k _ ↦
        integrableOn_sqrt_volterra_betaSeq hh C₁ k ht.1).const_mul _
    have hg₂_int : IntegrableOn g₂ (Ioc 0 t) :=
      (integrableOn_rpow_subexpVolterraSeq C₂ N ht.1).const_mul _
    have houter : ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ,
        ∫ ω, (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2 ∂μ ≤
        ∫ s in Ioc (0 : ℝ) t, (g₁ s + g₂ s) := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (hg₁_int.add hg₂_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs hne
      have hst : s < t := lt_of_le_of_ne hs.2 hne
      have hts : 0 < t - s := sub_pos.mpr hst
      have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      set S_N : ℝ := ∑ k ∈ Finset.range N, betaVolterraSeq (1 / 2) C₁ k s
      have hS_N : 0 ≤ S_N := Finset.sum_nonneg fun k _ ↦ betaVolterraSeq_nonneg hh hC₁ hs.1.le k
      have hV_N : 0 ≤ B * subexpVolterraSeq C₂ N s :=
        mul_nonneg hB (subexpVolterraSeq_nonneg hC₂ hs.1.le N)
      have hinner_eq : ∀ y : ℝ,
          ∫ ω, (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2 ∂μ =
            lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2 *
              ∫ ω, Z ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y ^ 2 ∂μ := fun y ↦ by
        have hfn : (fun ω ↦ (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2) =
            fun ω ↦ (lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2) *
              Z ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y ^ 2 := funext fun ω ↦ by
          rw [lineSheMildIntegrand_of_mem α lam Z t' x (sz := (s, y)) ⟨hs.1, hs.2⟩]; ring
        rw [hfn, MeasureTheory.integral_const_mul]
      have hi1 : Integrable (fun y : ℝ ↦ (lam ^ 2 * S_N) *
          (lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α (s + η) y ^ 2)) := by
        simpa only [add_sub_add_right_eq_sub] using
          (integrable_lineHeatKernel_sq_mul_sq hα (s := s + η) (t := t + η)
            (by linarith [hs.1]) (by linarith [hst]) x).const_mul (lam ^ 2 * S_N)
      have hi2 : Integrable (fun y : ℝ ↦ (lam ^ 2 * (B * subexpVolterraSeq C₂ N s)) *
          (lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|))) :=
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul _
      have hy_le : ∫ y : ℝ, ∫ ω, (lineSheMildIntegrand α lam Z t' x (s, y) ω) ^ 2 ∂μ ≤
          (lam ^ 2 * S_N) * (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 *
              lineHeatKernel α (s + η) y ^ 2) +
            (lam ^ 2 * (B * subexpVolterraSeq C₂ N s)) *
              (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← integral_add hi1 hi2]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (hi1.add hi2) (ae_of_all _ fun y ↦ ?_)
        dsimp only [Pi.add_apply]; rw [hinner_eq y]
        exact (mul_le_mul_of_nonneg_left (ih hsT y) (by positivity)).trans_eq
          (by dsimp only [S_N]; ring)
      have hterm1 : (lam ^ 2 * S_N) * (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 *
            lineHeatKernel α (s + η) y ^ 2) ≤ g₁ s := by
        refine (mul_le_mul_of_nonneg_left
          (integral_lineHeatKernel_sq_conv_shift_le hα hs.1 hst hη x) (by positivity)).trans_eq ?_
        dsimp only [g₁, S_N, C₁]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm2 : (lam ^ 2 * (B * subexpVolterraSeq C₂ N s)) *
            (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|)) ≤ g₂ s := by
        have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha x
        have hexp : Real.exp (a * |x| + α * a ^ 2 * (t - s) / 4) ≤
            Real.exp (a * |x| + α * a ^ 2 * T / 4) :=
          Real.exp_le_exp.mpr (add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (by positivity)) (by norm_num)))
        calc (lam ^ 2 * (B * subexpVolterraSeq C₂ N s)) *
              (∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (a * |y|))
            ≤ (lam ^ 2 * (B * subexpVolterraSeq C₂ N s)) *
                (2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))) *
                  Real.exp (a * |x| + α * a ^ 2 * T / 4)) := by
              rw [← Real.mul_rpow (by positivity) hts.le]
              exact mul_le_mul_of_nonneg_left
                (hk.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity)
          _ = g₂ s := by rw [Real.exp_add]; dsimp only [g₂, C₂]; ring
      exact hy_le.trans (add_le_add hterm1 hterm2)
    have hg₁_eval : ∫ s in Ioc (0 : ℝ) t, g₁ s =
        (∑ k ∈ Finset.range N, betaVolterraSeq (1 / 2) C₁ (k + 1) t) *
          lineHeatKernel α (t + η) x ^ 2 := by
      dsimp only [g₁]
      rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun k _ ↦
        integrableOn_sqrt_volterra_betaSeq hh C₁ k ht.1,
        mul_comm C₁ (lineHeatKernel α (t + η) x ^ 2), mul_assoc, Finset.mul_sum,
        mul_comm (lineHeatKernel α (t + η) x ^ 2)]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ integral_sqrt_volterra_betaSeq hh C₁ k ht.1
    have hg₂_eval : ∫ s in Ioc (0 : ℝ) t, g₂ s =
        B * subexpVolterraSeq C₂ (N + 1) t * Real.exp (a * |x|) := by
      dsimp only [g₂]
      rw [MeasureTheory.integral_const_mul,
        show C₂ * B * Real.exp (a * |x|) *
            ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C₂ N s =
          B * (C₂ * ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C₂ N s) *
            Real.exp (a * |x|) by ring,
        integral_rpow_subexpVolterraSeq C₂ N ht.1]
    rw [integral_add hg₁_int hg₂_int, hg₁_eval, hg₂_eval] at houter
    have hsum : (1 : ℝ) + ∑ k ∈ Finset.range N, betaVolterraSeq (1 / 2) C₁ (k + 1) t =
        ∑ k ∈ Finset.range (N + 1), betaVolterraSeq (1 / 2) C₁ k t := by
      rw [Finset.sum_range_succ', betaVolterraSeq_zero hh, sub_self, Real.rpow_zero, add_comm]
    refine (add_le_add le_rfl houter).trans_eq ?_
    rw [← hsum]; ring

/-- **Uniform-in-$\eta$ Gaussian second-moment envelope for heat-kernel-initialized mild SHE
solutions**: for any $\alpha > 0$, $T > 0$, and $\lambda \in \mathbb{R}$, there exists a constant
$M_0 \ge 0$ depending only on $(\alpha, \lambda, T)$ (independent of $\eta > 0$ and of the
probability space) such that every mild solution $Z^{(\eta)}$ with initial datum
`heatKernelInit α η` satisfies
$\mathbb{E}[Z^{(\eta)}(t, x)^2] \le M_0 G_\alpha(t + \eta, x)^2$ for all
$(t, x) \in [0, T] \times \mathbb{R}$. -/
theorem exists_uniform_gaussian_envelope_heatKernelInit.{u} {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (lam : ℝ) :
    ∃ M₀ ≥ (0 : ℝ), ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      {ℱ : Filtration ℝ mΩ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ T W J →
      ∀ {η : ℝ}, 0 < η →
      ∀ {Z_η : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) Z_η →
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
          ∫ ω, Z_η ω t x ^ 2 ∂μ ≤ M₀ * lineHeatKernel α (t.1 + η) x ^ 2 := by
  let C₁ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : Summable (fun k : ℕ ↦ betaVolterraSeq (1 / 2) C₁ k T) := by
    have h1 := (summable_pow_div_gamma_half (C₁ * Real.sqrt Real.pi * Real.sqrt T)
      (by positivity)).mul_left (Real.sqrt Real.pi)
    refine h1.congr fun k ↦ ?_
    have hsqT : Real.sqrt T ^ k = T ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; congr 1; ring
    dsimp only [betaVolterraSeq]
    rw [Real.Gamma_one_half_eq, add_sub_cancel_right, show (k : ℝ) / 2 + 1 / 2 = ((k : ℝ) + 1) / 2
      by ring, mul_pow, hsqT]
    ring
  let M₀ : ℝ := ∑' k : ℕ, betaVolterraSeq (1 / 2) C₁ k T
  have hM₀_ge_one : 1 ≤ M₀ := by
    have h0 := hsum.le_tsum (0 : ℕ) fun k _ ↦ betaVolterraSeq_nonneg hh hC₁ hT.le k
    rwa [betaVolterraSeq_zero hh, sub_self, Real.rpow_zero] at h0
  refine ⟨M₀, by linarith, fun {Ω} _ {μ} {ℱ} {W} {J} hJ {η} hη {Z_η} hZ_η t x ↦ ?_⟩
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    rw [show t = ⟨0, h0⟩ from Subtype.ext ht0.symm]
    simp only [hZ_η.init h0, heatKernelInit_apply, integral_const, probReal_univ, smul_eq_mul,
      one_mul, zero_add]
    exact le_mul_of_one_le_left (sq_nonneg _) hM₀_ge_one
  · obtain ⟨B, hB, a, ha, hgrow⟩ := hZ_η.growth
    let C₂ : ℝ := lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * a ^ 2 * T / 4)
    have hiter := heatKernelInit_volterra_iter hα hη hB ha hJ hZ_η (fun s y ↦ (hgrow s y).2)
    have hle_seq : ∀ N : ℕ, ∫ ω, Z_η ω t x ^ 2 ∂μ ≤
        M₀ * lineHeatKernel α (t.1 + η) x ^ 2 +
          B * Real.exp (a * |x|) *
            ((C₂ * Real.sqrt Real.pi * Real.sqrt T) ^ N / Real.Gamma (1 + (N : ℝ) / 2)) := by
      intro N
      have hN := hiter N (t := t.1) ⟨htpos, t.2.2⟩ x
      have hsum_le : ∑ k ∈ Finset.range N, betaVolterraSeq (1 / 2) C₁ k t.1 ≤ M₀ := by
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
          (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ betaVolterraSeq_nonneg hh hC₁ hT.le k)
        dsimp only [betaVolterraSeq]
        rw [add_sub_cancel_right]
        have hG : 0 < Real.Gamma ((k : ℝ) / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hG1 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos hh
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htpos.le t.2.2 (by positivity))
            (by positivity)) hG.le
      have hrem_le : B * subexpVolterraSeq C₂ N t.1 * Real.exp (a * |x|) ≤
          B * Real.exp (a * |x|) *
            ((C₂ * Real.sqrt Real.pi * Real.sqrt T) ^ N / Real.Gamma (1 + (N : ℝ) / 2)) := by
        dsimp only [subexpVolterraSeq]
        have hG : 0 < Real.Gamma (1 + (N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hpow : t.1 ^ ((N : ℝ) / 2) ≤ (Real.sqrt T) ^ N := by
          refine (Real.rpow_le_rpow htpos.le t.2.2 (by positivity)).trans_eq ?_
          rw [Real.sqrt_eq_rpow T, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; congr 1; ring
        have h1 : (C₂ * Real.sqrt Real.pi) ^ N * t.1 ^ ((N : ℝ) / 2) /
              Real.Gamma (1 + (N : ℝ) / 2) ≤
            (C₂ * Real.sqrt Real.pi * Real.sqrt T) ^ N / Real.Gamma (1 + (N : ℝ) / 2) := by
          rw [mul_pow (C₂ * Real.sqrt Real.pi) (Real.sqrt T)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg (by positivity) N)) hG.le
        exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B * Real.exp (a * |x|))).trans_eq'
          (by ring)
      exact hN.trans (add_le_add (mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)) hrem_le)
    have htend : Tendsto (fun N : ℕ ↦
        M₀ * lineHeatKernel α (t.1 + η) x ^ 2 +
          B * Real.exp (a * |x|) *
            ((C₂ * Real.sqrt Real.pi * Real.sqrt T) ^ N / Real.Gamma (1 + (N : ℝ) / 2)))
        atTop (𝓝 (M₀ * lineHeatKernel α (t.1 + η) x ^ 2)) := by
      have h0 : Tendsto (fun N : ℕ ↦ B * Real.exp (a * |x|) *
          ((C₂ * Real.sqrt Real.pi * Real.sqrt T) ^ N / Real.Gamma (1 + (N : ℝ) / 2)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_div_gamma_one_add_half_zero (C₂ * Real.sqrt Real.pi * Real.sqrt T)
            (by positivity)).const_mul (B * Real.exp (a * |x|))
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_seq

end UniformGaussianEnvelope

/-! ### `L²(μ)` Convergence `Z^{(η)}(t, x) → Z_nw(t, x)` as `η ↓ 0⁺` -/

section NarrowWedgeL2Convergence

private lemma diff_volterra_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam η : ℝ} (hα : 0 < α) (hη : 0 < η)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw)
    {Z_η : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_η : IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) Z_η)
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    ∫ ω, (Z_η ω ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x - Z_nw ω t x) ^ 2 ∂μ =
      (lineHeatKernel α (t.1 + η) x - lineHeatKernel α t.1 x) ^ 2 +
        ∫ s in Ioc (0 : ℝ) t.1, ∫ y : ℝ, ∫ ω,
          ((lineSheMildIntegrand α lam Z_η ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x -
            lineNarrowWedgeMildIntegrand α lam Z_nw t x) (s, y) ω) ^ 2 ∂μ := by
  let t' : Icc (0 : ℝ) T := ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩
  obtain ⟨hP_η, hmild_η⟩ := hZ_η.mild_eq t' t.2.1 x
  obtain ⟨hP_nw, hmild_nw⟩ := hZ_nw.mild_eq t x
  let H_η := lineSheMildIntegrand α lam Z_η t' x
  let H_nw := lineNarrowWedgeMildIntegrand α lam Z_nw t x
  have hΔH : IsLinePredictableWalshIntegrand μ ℱ T (H_η - H_nw) :=
    isLinePredictableWalshIntegrand_sub hP_η hP_nw
  have hprop : lineHeatPropagator α t'.1 (heatKernelInit α η) x = lineHeatKernel α (t.1 + η) x :=
    lineHeatPropagator_lineHeatKernel hα t.2.1 hη x
  have hae : (fun ω ↦ Z_η ω t' x - Z_nw ω t x) =ᵐ[μ]
      fun ω ↦ (lineHeatKernel α (t.1 + η) x - lineHeatKernel α t.1 x) + J (H_η - H_nw) ω := by
    filter_upwards [hmild_η, hmild_nw, IsLineWalshIntegralFor.map_sub hJ hP_η hP_nw]
      with ω h1 h2 hsub
    have hj : J (H_η - H_nw) ω = J H_η ω - J H_nw ω := hsub
    rw [h1, h2, hprop, hj]; ring
  rw [integral_const_add_walsh_sq hJ hΔH _ hae]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1; ext s
  by_cases hs : s ∈ Ioc (0 : ℝ) t.1
  · simp only [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1), H_η, H_nw]
    rfl
  · by_cases hs0 : s ∈ Ioi (0 : ℝ)
    · have hnot1 : ¬ (0 < s ∧ s ≤ t'.1) := fun h ↦ hs ⟨h.1, h.2⟩
      have hnot2 : ¬ (0 < s ∧ s < t.1) := fun h ↦ hs ⟨h.1, h.2.le⟩
      have h0 : ∀ y ω, (H_η - H_nw) (s, y) ω = 0 := fun y ω ↦ by
        change H_η (s, y) ω - H_nw (s, y) ω = 0
        simp [H_η, H_nw, lineSheMildIntegrand_def, hnot1, hnot2]
      simp only [indicator_of_notMem hs, indicator_of_mem hs0, h0, zero_pow two_ne_zero,
        integral_zero]
    · simp only [indicator_of_notMem hs, indicator_of_notMem hs0]

private lemma heatKernel_diff_sq_bound {α r L η s : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hs : 0 < s) (hLip : ∀ u ≥ r, ∀ v ≥ r, ∀ y : ℝ,
      |lineHeatKernel α u y - lineHeatKernel α v y| ≤ L * |u - v|) (y : ℝ) :
    (lineHeatKernel α (s + η) y - lineHeatKernel α s y) ^ 2 ≤
      L ^ 2 * η ^ 2 +
        2 * r ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) *
          (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) := by
  by_cases hrs : r ≤ s
  · have h1 := hLip (s + η) (by linarith) s hrs y
    rw [add_sub_cancel_left, abs_of_pos hη] at h1
    have hsq : (lineHeatKernel α (s + η) y - lineHeatKernel α s y) ^ 2 ≤ L ^ 2 * η ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith [show 0 ≤ 2 * r ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) *
      (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) by positivity]
  · have hsr : s ≤ r := le_of_not_ge hrs
    have hratio : (1 : ℝ) ≤ r ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hs _)]
      exact Real.rpow_le_rpow hs.le hsr (by norm_num)
    have hsq : (lineHeatKernel α (s + η) y - lineHeatKernel α s y) ^ 2 ≤
        2 * (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) := by
      nlinarith [sq_nonneg (lineHeatKernel α (s + η) y + lineHeatKernel α s y)]
    have h2 : 2 * (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) ≤
        2 * r ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) *
          (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) := by
      calc 2 * (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2)
          = 2 * 1 * (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) := by ring
        _ ≤ 2 * (r ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ))) *
              (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio zero_le_two) (by positivity)
        _ = 2 * r ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) *
              (lineHeatKernel α (s + η) y ^ 2 + lineHeatKernel α s y ^ 2) := by ring
    linarith [show 0 ≤ L ^ 2 * η ^ 2 by positivity]

private lemma diff_volterra_iter {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam η M r L : ℝ} (hα : 0 < α) (hη : 0 < η) (hM : 0 ≤ M)
    (hr : 0 < r) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw)
    {Z_η : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_η : IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) Z_η)
    (hD_le : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      ∫ ω, (Z_η ω ⟨s.1, ⟨s.2.1.le, s.2.2⟩⟩ y - Z_nw ω s y) ^ 2 ∂μ ≤
        M * (lineHeatKernel α (s.1 + η) y ^ 2 + lineHeatKernel α s.1 y ^ 2))
    (hLip : ∀ u ≥ r, ∀ v ≥ r, ∀ y : ℝ,
      |lineHeatKernel α u y - lineHeatKernel α v y| ≤ L * |u - v|) :
    let C₀ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
    ∀ (N : ℕ) (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∫ ω, (Z_η ω ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x - Z_nw ω t x) ^ 2 ∂μ ≤
        L ^ 2 * η ^ 2 * (∑ k ∈ Finset.range N, subexpVolterraSeq C₀ k t.1) +
          (2 * r ^ (1 / 4 : ℝ) * (∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ k t.1) +
            M * betaVolterraSeq (1 / 2) C₀ N t.1) *
            (lineHeatKernel α (t.1 + η) x ^ 2 + lineHeatKernel α t.1 x ^ 2) := by
  intro C₀ N
  have hC₀ : 0 ≤ C₀ := by positivity
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  induction N with
  | zero =>
    intro t x
    rw [betaVolterraSeq_zero hh, sub_self, Real.rpow_zero]
    simpa using hD_le t x
  | succ N ih =>
    intro t x
    let t' : Icc (0 : ℝ) T := ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩
    rw [diff_volterra_eq hα hη hJ hZ_nw hZ_η t x]
    let K_tx : ℝ := lineHeatKernel α (t.1 + η) x ^ 2 + lineHeatKernel α t.1 x ^ 2
    have hK_tx : 0 ≤ K_tx := by positivity
    let g₁ : ℝ → ℝ := fun s ↦ (C₀ * (L ^ 2 * η ^ 2)) *
      ∑ k ∈ Finset.range N, (t.1 - s) ^ (-(1 / 2 : ℝ)) * subexpVolterraSeq C₀ k s
    let g₂ : ℝ → ℝ := fun s ↦ (C₀ * (2 * r ^ (1 / 4 : ℝ)) * K_tx) *
      ∑ k ∈ Finset.range N, Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 4) C₀ k s
    let g₃ : ℝ → ℝ := fun s ↦ (C₀ * M * K_tx) *
      (Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 2) C₀ N s)
    have hg₁_int : IntegrableOn g₁ (Ioc 0 t.1) :=
      (integrable_finsetSum _ fun k _ ↦
        integrableOn_rpow_subexpVolterraSeq C₀ k t.2.1).const_mul _
    have hg₂_int : IntegrableOn g₂ (Ioc 0 t.1) :=
      (integrable_finsetSum _ fun k _ ↦
        integrableOn_sqrt_volterra_betaSeq hq C₀ k t.2.1).const_mul _
    have hg₃_int : IntegrableOn g₃ (Ioc 0 t.1) :=
      (integrableOn_sqrt_volterra_betaSeq hh C₀ N t.2.1).const_mul _
    have hg₂₃_int : IntegrableOn (fun s ↦ g₂ s + g₃ s) (Ioc 0 t.1) := hg₂_int.add hg₃_int
    have houter : ∫ s in Ioc (0 : ℝ) t.1, ∫ y : ℝ, ∫ ω,
        ((lineSheMildIntegrand α lam Z_η t' x -
          lineNarrowWedgeMildIntegrand α lam Z_nw t x) (s, y) ω) ^ 2 ∂μ ≤
        ∫ s in Ioc (0 : ℝ) t.1, (g₁ s + (g₂ s + g₃ s)) := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (hg₁_int.add hg₂₃_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t.1))] with s hs hne
      have hst : s < t.1 := lt_of_le_of_ne hs.2 hne
      have hts : 0 < t.1 - s := sub_pos.mpr hst
      have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
      set A_s : ℝ := L ^ 2 * η ^ 2 * ∑ k ∈ Finset.range N, subexpVolterraSeq C₀ k s
      set B_s : ℝ := 2 * r ^ (1 / 4 : ℝ) * (∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ k s) +
        M * betaVolterraSeq (1 / 2) C₀ N s
      have hA_nn : 0 ≤ A_s := mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ subexpVolterraSeq_nonneg hC₀ hs.1.le k)
      have hB_nn : 0 ≤ B_s := add_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ betaVolterraSeq_nonneg hq hC₀ hs.1.le k))
        (mul_nonneg hM (betaVolterraSeq_nonneg hh hC₀ hs.1.le N))
      have hinner_eq : ∀ y : ℝ,
          ∫ ω, ((lineSheMildIntegrand α lam Z_η t' x -
            lineNarrowWedgeMildIntegrand α lam Z_nw t x) (s, y) ω) ^ 2 ∂μ =
          lam ^ 2 * lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
            ∫ ω, (Z_η ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y - Z_nw ω ⟨s, hsT⟩ y) ^ 2 ∂μ := fun y ↦ by
        have hfn : (fun ω ↦ ((lineSheMildIntegrand α lam Z_η t' x -
              lineNarrowWedgeMildIntegrand α lam Z_nw t x) (s, y) ω) ^ 2) =
            fun ω ↦ (lam ^ 2 * lineHeatKernel α (t.1 - s) (x - y) ^ 2) *
              (Z_η ω ⟨s, ⟨hsT.1.le, hsT.2⟩⟩ y - Z_nw ω ⟨s, hsT⟩ y) ^ 2 := funext fun ω ↦ by
          change (lineSheMildIntegrand α lam Z_η t' x (s, y) ω -
            lineNarrowWedgeMildIntegrand α lam Z_nw t x (s, y) ω) ^ 2 = _
          rw [lineSheMildIntegrand_of_mem α lam Z_η t' x (sz := (s, y)) ⟨hs.1, hs.2⟩,
            lineNarrowWedgeMildIntegrand_of_mem α lam Z_nw t x (sz := (s, y)) ⟨hs.1, hst⟩]
          ring
        rw [hfn, MeasureTheory.integral_const_mul]
      have hi_k : Integrable (fun y : ℝ ↦ lineHeatKernel α (t.1 - s) (x - y) ^ 2) := by
        simpa using integrable_lineHeatKernel_sq_mul_exp_abs hα hts 0 x
      have hi_shift : Integrable (fun y : ℝ ↦ lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
          lineHeatKernel α (s + η) y ^ 2) := by
        simpa only [add_sub_add_right_eq_sub] using
          integrable_lineHeatKernel_sq_mul_sq hα (s := s + η) (t := t.1 + η)
            (by linarith [hs.1]) (by linarith [hst]) x
      have hi_nw : Integrable (fun y : ℝ ↦ lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
          lineHeatKernel α s y ^ 2) := integrable_lineHeatKernel_sq_mul_sq hα hs.1 hst x
      have hi1 := hi_k.const_mul (lam ^ 2 * A_s)
      have hi2 := (hi_shift.add hi_nw).const_mul (lam ^ 2 * B_s)
      have hy_le : ∫ y : ℝ, ∫ ω, ((lineSheMildIntegrand α lam Z_η t' x -
              lineNarrowWedgeMildIntegrand α lam Z_nw t x) (s, y) ω) ^ 2 ∂μ ≤
          (lam ^ 2 * A_s) * (∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2) +
            (lam ^ 2 * B_s) * ((∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
                lineHeatKernel α (s + η) y ^ 2) +
              ∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by
        have hadd2 : Integrable (fun y : ℝ ↦ lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
            lineHeatKernel α (s + η) y ^ 2 +
            lineHeatKernel α (t.1 - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) :=
          hi_shift.add hi_nw
        rw [← integral_add hi_shift hi_nw, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_const_mul, ← integral_add hi1 (hadd2.const_mul _)]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (hi1.add (hadd2.const_mul _)) (ae_of_all _ fun y ↦ ?_)
        dsimp only [Pi.add_apply]; rw [hinner_eq y]
        exact (mul_le_mul_of_nonneg_left (ih ⟨s, hsT⟩ y) (by positivity)).trans_eq
          (by dsimp only [A_s, B_s]; ring)
      have hterm1 : (lam ^ 2 * A_s) * (∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2) =
          g₁ s := by
        rw [integral_lineHeatKernel_sq hα hts x, Real.mul_rpow (by positivity) hts.le]
        dsimp only [g₁, A_s, C₀]
        rw [show lam ^ 2 * (L ^ 2 * η ^ 2 * ∑ k ∈ Finset.range N, subexpVolterraSeq C₀ k s) *
              ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t.1 - s) ^ (-(1 / 2 : ℝ))) =
            (lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (L ^ 2 * η ^ 2)) *
              ((t.1 - s) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range N, subexpVolterraSeq C₀ k s) by ring,
          Finset.mul_sum]
      have hterm2 : (lam ^ 2 * B_s) * ((∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
              lineHeatKernel α (s + η) y ^ 2) +
            ∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) ≤
          g₂ s + g₃ s := by
        have hpair : (∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 *
              lineHeatKernel α (s + η) y ^ 2) +
            ∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2 ≤
            (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt (t.1 / ((t.1 - s) * s)) * K_tx := by
          have h1 := integral_lineHeatKernel_sq_conv_shift_le hα hs.1 hst hη x
          have h2 := integral_lineHeatKernel_sq_conv hα hs.1 hst x
          dsimp only [K_tx]; linarith
        refine (mul_le_mul_of_nonneg_left hpair (by positivity)).trans_eq ?_
        dsimp only [g₂, g₃, B_s, C₀]
        rw [show lam ^ 2 * (2 * r ^ (1 / 4 : ℝ) *
              (∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ k s) +
              M * betaVolterraSeq (1 / 2) C₀ N s) *
              ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt (t.1 / ((t.1 - s) * s)) * K_tx) =
            (lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (2 * r ^ (1 / 4 : ℝ)) * K_tx) *
              (Real.sqrt (t.1 / ((t.1 - s) * s)) *
                ∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ k s) +
            (lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * M * K_tx) *
              (Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 2) C₀ N s) by ring,
          Finset.mul_sum]
      exact hy_le.trans (add_le_add hterm1.le hterm2)
    have hg₁_eval : ∫ s in Ioc (0 : ℝ) t.1, g₁ s =
        L ^ 2 * η ^ 2 * ∑ k ∈ Finset.range N, subexpVolterraSeq C₀ (k + 1) t.1 := by
      dsimp only [g₁]
      rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun k _ ↦
        integrableOn_rpow_subexpVolterraSeq C₀ k t.2.1, mul_comm C₀ (L ^ 2 * η ^ 2),
        mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_rpow_subexpVolterraSeq C₀ k t.2.1
    have hg₂_eval : ∫ s in Ioc (0 : ℝ) t.1, g₂ s =
        2 * r ^ (1 / 4 : ℝ) *
          (∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ (k + 1) t.1) * K_tx := by
      dsimp only [g₂]
      rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun k _ ↦
        integrableOn_sqrt_volterra_betaSeq hq C₀ k t.2.1,
        show C₀ * (2 * r ^ (1 / 4 : ℝ)) * K_tx *
            ∑ k ∈ Finset.range N, ∫ s in Ioc (0 : ℝ) t.1,
              Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 4) C₀ k s =
          2 * r ^ (1 / 4 : ℝ) *
            (∑ k ∈ Finset.range N, C₀ * ∫ s in Ioc (0 : ℝ) t.1,
              Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 4) C₀ k s) * K_tx by
          rw [← Finset.mul_sum]; ring]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ integral_sqrt_volterra_betaSeq hq C₀ k t.2.1
    have hg₃_eval : ∫ s in Ioc (0 : ℝ) t.1, g₃ s =
        M * betaVolterraSeq (1 / 2) C₀ (N + 1) t.1 * K_tx := by
      dsimp only [g₃]
      rw [MeasureTheory.integral_const_mul,
        show C₀ * M * K_tx * ∫ s in Ioc (0 : ℝ) t.1,
            Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 2) C₀ N s =
          M * (C₀ * ∫ s in Ioc (0 : ℝ) t.1,
            Real.sqrt (t.1 / ((t.1 - s) * s)) * betaVolterraSeq (1 / 2) C₀ N s) * K_tx by ring,
        integral_sqrt_volterra_betaSeq hh C₀ N t.2.1]
    rw [integral_add hg₁_int hg₂₃_int, integral_add hg₂_int hg₃_int,
      hg₁_eval, hg₂_eval, hg₃_eval] at houter
    have hsum1 : (1 : ℝ) + ∑ k ∈ Finset.range N, subexpVolterraSeq C₀ (k + 1) t.1 =
        ∑ k ∈ Finset.range (N + 1), subexpVolterraSeq C₀ k t.1 := by
      rw [Finset.sum_range_succ', subexpVolterraSeq_zero, add_comm]
    have hsum2 : t.1 ^ (-(1 / 4 : ℝ)) +
          ∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ (k + 1) t.1 =
        ∑ k ∈ Finset.range (N + 1), betaVolterraSeq (1 / 4) C₀ k t.1 := by
      rw [Finset.sum_range_succ', betaVolterraSeq_zero hq,
        show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num, add_comm]
    refine (add_le_add (heatKernel_diff_sq_bound hr hη t.2.1 hLip x) houter).trans_eq ?_
    dsimp only [K_tx]; rw [← hsum1, ← hsum2]; ring

/-- **$L^2(\mu)$ heat-kernel approximation of the narrow-wedge mild SHE solution**: given any
narrow-wedge mild solution `Z_nw` and any family `Z_η` of whole-line mild solutions with initial
data `heatKernelInit α η` ($\eta > 0$), for every $(t, x) \in (0, T] \times \mathbb{R}$,
$\mathbb{E}[(Z^{(\eta)}(t, x) - \mathcal{Z}(t, x))^2] \to 0$ as $\eta \downarrow 0^+$. -/
theorem tendsto_integral_sq_heatKernelInit_sub_narrowWedge
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw)
    {Z_η : ℝ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_η : ∀ η > 0, IsWholeLineMildSheSolution μ ℱ T J α lam (heatKernelInit α η) (Z_η η))
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    Tendsto (fun η ↦ ∫ ω, (Z_η η ω ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x - Z_nw ω t x) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₀, hM₀, hEnv_η⟩ := exists_uniform_gaussian_envelope_heatKernelInit hα hT lam
  obtain ⟨M_nw, hM_nw, hEnv_nw⟩ := hZ_nw.growth
  let M : ℝ := 2 * (M₀ + M_nw)
  have hM : 0 ≤ M := by positivity
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hD_le : ∀ {η : ℝ}, 0 < η → ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      ∫ ω, (Z_η η ω ⟨s.1, ⟨s.2.1.le, s.2.2⟩⟩ y - Z_nw ω s y) ^ 2 ∂μ ≤
        M * (lineHeatKernel α (s.1 + η) y ^ 2 + lineHeatKernel α s.1 y ^ 2) := by
    intro η hη s y
    let s' : Icc (0 : ℝ) T := ⟨s.1, ⟨s.2.1.le, s.2.2⟩⟩
    obtain ⟨_, _, _, _, hgrow_η⟩ := (hZ_η η hη).growth
    have hi1 : Integrable (fun ω ↦ Z_η η ω s' y ^ 2) μ := (hgrow_η s' y).1.integrable_sq
    have hi2 : Integrable (fun ω ↦ Z_nw ω s y ^ 2) μ := (hEnv_nw s y).1.integrable_sq
    have hsub_int : Integrable (fun ω ↦ (Z_η η ω s' y - Z_nw ω s y) ^ 2) μ :=
      ((hgrow_η s' y).1.sub (hEnv_nw s y).1).integrable_sq
    have hmono : ∫ ω, (Z_η η ω s' y - Z_nw ω s y) ^ 2 ∂μ ≤
        ∫ ω, 2 * (Z_η η ω s' y ^ 2 + Z_nw ω s y ^ 2) ∂μ :=
      integral_mono hsub_int ((hi1.add hi2).const_mul 2) fun ω ↦ by
        nlinarith [sq_nonneg (Z_η η ω s' y + Z_nw ω s y)]
    rw [MeasureTheory.integral_const_mul, integral_add hi1 hi2] at hmono
    have h1 := hEnv_η hJ hη (hZ_η η hη) s' y
    have h2 := (hEnv_nw s y).2
    have h1' : M₀ * lineHeatKernel α (s.1 + η) y ^ 2 ≤
        (M₀ + M_nw) * lineHeatKernel α (s.1 + η) y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2' : M_nw * lineHeatKernel α s.1 y ^ 2 ≤
        (M₀ + M_nw) * lineHeatKernel α s.1 y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    dsimp only [M]; linarith
  let C₀ : ℝ := lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))
  have hC₀ : 0 ≤ C₀ := by positivity
  let K_t : ℝ := 2 * (2 * Real.pi * α * t.1)⁻¹
  have hK_t : 0 < K_t := by have := t.2.1; positivity
  have hK_bound : ∀ {η : ℝ}, 0 < η →
      lineHeatKernel α (t.1 + η) x ^ 2 + lineHeatKernel α t.1 x ^ 2 ≤ K_t := fun {η} hη ↦ by
    have h1 := (lineHeatKernel_sq_le_inv hα (by linarith [t.2.1]) x).trans
      (inv_anti₀ (by have := t.2.1; positivity)
        (mul_le_mul_of_nonneg_left (by linarith : t.1 ≤ t.1 + η) (by positivity)))
    have h2 := lineHeatKernel_sq_le_inv hα t.2.1 x
    dsimp only [K_t]; linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hrem_tend : Tendsto (fun N : ℕ ↦ M * betaVolterraSeq (1 / 2) C₀ N t.1 * K_t)
      atTop (𝓝 0) := by
    have ht0 := (tendsto_pow_div_gamma_half_zero (C₀ * Real.sqrt Real.pi * Real.sqrt t.1)
      (by positivity)).const_mul (M * K_t * Real.sqrt Real.pi)
    rw [mul_zero] at ht0
    refine ht0.congr fun N ↦ ?_
    have hsqt : Real.sqrt t.1 ^ N = t.1 ^ ((N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul t.2.1.le]; congr 1; ring
    dsimp only [betaVolterraSeq]
    rw [Real.Gamma_one_half_eq, add_sub_cancel_right, show (N : ℝ) / 2 + 1 / 2 = ((N : ℝ) + 1) / 2
      by ring, mul_pow, hsqt]
    ring
  obtain ⟨N, hN⟩ := (hrem_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  let S_sing : ℝ := ∑ k ∈ Finset.range N, betaVolterraSeq (1 / 4) C₀ k t.1
  have hS_sing : 0 ≤ S_sing :=
    Finset.sum_nonneg fun k _ ↦ betaVolterraSeq_nonneg hq hC₀ t.2.1.le k
  let r : ℝ := (ε / (6 * (S_sing * K_t + 1))) ^ (4 : ℕ)
  have hr : 0 < r := by positivity
  have hr_term : 2 * r ^ (1 / 4 : ℝ) * S_sing * K_t < ε / 3 := by
    have hrpow : r ^ (1 / 4 : ℝ) = ε / (6 * (S_sing * K_t + 1)) := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hrpow]
    have hden : 0 < S_sing * K_t + 1 := by positivity
    calc 2 * (ε / (6 * (S_sing * K_t + 1))) * S_sing * K_t
        = (ε / 3) * (S_sing * K_t / (S_sing * K_t + 1)) := by field_simp; ring
      _ < (ε / 3) * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) (by positivity)
      _ = ε / 3 := mul_one _
  obtain ⟨L, _, hLip⟩ := exists_lineHeatKernel_time_lip hα hr
  let S_const : ℝ := ∑ k ∈ Finset.range N, subexpVolterraSeq C₀ k t.1
  have hS_const : 0 ≤ S_const :=
    Finset.sum_nonneg fun k _ ↦ subexpVolterraSeq_nonneg hC₀ t.2.1.le k
  let δ : ℝ := Real.sqrt (ε / (3 * (L ^ 2 * S_const + 1)))
  refine ⟨δ, Real.sqrt_pos.mpr (by positivity), fun η hη_mem hη_dist ↦ ?_⟩
  have hη : 0 < η := hη_mem
  have hη_sq : η ^ 2 < ε / (3 * (L ^ 2 * S_const + 1)) := by
    have hη_lt : η < δ := by simpa [Real.dist_eq, abs_of_pos hη] using hη_dist
    calc η ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hη_lt hη.le two_ne_zero
      _ = ε / (3 * (L ^ 2 * S_const + 1)) := Real.sq_sqrt (by positivity)
  have hconst_term : L ^ 2 * η ^ 2 * S_const < ε / 3 := by
    have hden : 0 < L ^ 2 * S_const + 1 := by positivity
    calc L ^ 2 * η ^ 2 * S_const ≤ η ^ 2 * (L ^ 2 * S_const + 1) := by
          rw [mul_comm (L ^ 2), mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η)
      _ < (ε / (3 * (L ^ 2 * S_const + 1))) * (L ^ 2 * S_const + 1) :=
          mul_lt_mul_of_pos_right hη_sq hden
      _ = ε / 3 := by field_simp
  have hbound := diff_volterra_iter hα hη hM hr hJ hZ_nw (hZ_η η hη) (hD_le hη) hLip N t x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hK_nn : 0 ≤ 2 * r ^ (1 / 4 : ℝ) * S_sing + M * betaVolterraSeq (1 / 2) C₀ N t.1 :=
    add_nonneg (by positivity) (mul_nonneg hM (betaVolterraSeq_nonneg hh hC₀ t.2.1.le N))
  calc ∫ ω, (Z_η η ω ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x - Z_nw ω t x) ^ 2 ∂μ
      ≤ L ^ 2 * η ^ 2 * S_const +
          (2 * r ^ (1 / 4 : ℝ) * S_sing + M * betaVolterraSeq (1 / 2) C₀ N t.1) * K_t :=
        hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hK_bound hη) hK_nn))
    _ = L ^ 2 * η ^ 2 * S_const + 2 * r ^ (1 / 4 : ℝ) * S_sing * K_t +
          M * betaVolterraSeq (1 / 2) C₀ N t.1 * K_t := by ring
    _ < ε := by linarith

end NarrowWedgeL2Convergence

/-! ### All-`L^{2p}` Gaussian Envelopes and Small-Time `L^4` Narrow-Wedge Fluctuation Bounds -/

section NarrowWedgeSmallTimeL4

/-- **All-$L^{2p}$ Gaussian moment envelopes for any narrow-wedge mild SHE solution**: every
narrow-wedge mild solution `Z_nw` satisfies $\mathbb{E}[|\mathcal{Z}(t, x)|^{2p}] \le
C_p G_\alpha(t, x)^{2p}$ for every integer $p \ge 1$, $t \in (0, T]$, and $x \in \mathbb{R}$. -/
theorem exists_narrowWedge_lp_moments
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) {lam : ℝ}
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_p ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z_nw ω t x) (2 * p) μ ∧
      ∫ ω, |Z_nw ω t x| ^ (2 * p) ∂μ ≤ C_p * lineHeatKernel α t.1 x ^ (2 * p) := by
  obtain ⟨Z', hZ', hEnv⟩ := exists_isNarrowWedgeMildSheSolution hα hT hJ lam
  have hae : Z_nw =ᵐ[μ] Z' := narrowWedge_ae_eq_of_isNarrowWedgeMildSheSolution hα hJ hZ_nw hZ'
  obtain ⟨C_p, hC_p, hbound⟩ := hEnv p hp
  refine ⟨C_p, hC_p, fun t x ↦ ?_⟩
  have hpt : (fun ω ↦ Z_nw ω t x) =ᵐ[μ] fun ω ↦ Z' ω t x :=
    hae.mono fun ω hω ↦ by dsimp only; rw [hω]
  refine ⟨(hbound t x).1.ae_eq hpt.symm, ?_⟩
  have hcongr : ∫ ω, |Z_nw ω t x| ^ (2 * p) ∂μ = ∫ ω, |Z' ω t x| ^ (2 * p) ∂μ :=
    integral_congr_ae (hpt.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  rw [hcongr]
  exact (hbound t x).2

private lemma measurable_lineHeatKernel_pair {α : ℝ} (hα : 0 < α) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  exact Measurable.ite (by simpa [hα] using measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

private lemma integrable_nw_space_inc_slice {α s t₁ : ℝ} (hα : 0 < α) (hs : 0 < s) (hst : s < t₁)
    (x x' : ℝ) :
    Integrable (fun y : ℝ ↦
      (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 *
        lineHeatKernel α s y ^ 2) := by
  have hm_k := measurable_lineHeatKernel_pair hα
  have hm_y : Measurable (fun y : ℝ ↦
      (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 *
        lineHeatKernel α s y ^ 2) :=
    (((hm_k.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
      (hm_k.comp (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2).mul
      ((hm_k.comp (measurable_const.prodMk measurable_id)).pow_const 2)
  refine (((integrable_lineHeatKernel_sq_mul_sq hα hs hst x).const_mul 2).add
    ((integrable_lineHeatKernel_sq_mul_sq hα hs hst x').const_mul 2)).mono'
      hm_y.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
  have hsq : (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 ≤
      2 * lineHeatKernel α (t₁ - s) (x - y) ^ 2 + 2 * lineHeatKernel α (t₁ - s) (x' - y) ^ 2 := by
    nlinarith [sq_nonneg (lineHeatKernel α (t₁ - s) (x - y) + lineHeatKernel α (t₁ - s) (x' - y))]
  nlinarith [sq_nonneg (lineHeatKernel α s y)]

private lemma integrableOn_nw_space_inc_sq {α t₁ : ℝ} (hα : 0 < α) (ht₁ : 0 < t₁) (x x' : ℝ) :
    IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 *
        lineHeatKernel α s y ^ 2) (Ioc 0 t₁) := by
  have hm_k := measurable_lineHeatKernel_pair hα
  have hm_sub : Measurable (fun p : ℝ × ℝ ↦
      (lineHeatKernel α (t₁ - p.1) (x - p.2) - lineHeatKernel α (t₁ - p.1) (x' - p.2)) ^ 2 *
        lineHeatKernel α p.1 p.2 ^ 2) :=
    (((hm_k.comp ((measurable_const.sub measurable_fst).prodMk
        (measurable_const.sub measurable_snd))).sub
      (hm_k.comp ((measurable_const.sub measurable_fst).prodMk
        (measurable_const.sub measurable_snd)))).pow_const 2).mul (hm_k.pow_const 2)
  have hi_single : ∀ z : ℝ, IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t₁ - s) (z - y) ^ 2 * lineHeatKernel α s y ^ 2) (Ioo 0 t₁) := fun z ↦ by
    have hi : IntegrableOn (fun s : ℝ ↦ (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        lineHeatKernel α t₁ z ^ 2 * (Real.sqrt (t₁ / ((t₁ - s) * s)) * 1)) (Ioo 0 t₁) :=
      ((integrableOn_sqrt_volterra_const ht₁ 1).mono_set Ioo_subset_Ioc_self).const_mul _
    exact hi.congr_fun (fun s hs ↦ by rw [integral_lineHeatKernel_sq_conv hα hs.1 hs.2 z]; ring)
      measurableSet_Ioo
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (((hi_single x).const_mul 2).add ((hi_single x').const_mul 2)).mono'
    hm_sub.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hi1 := (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul 2
  have hi2 := (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x').const_mul 2
  calc ∫ y : ℝ, (lineHeatKernel α (t₁ - s) (x - y) - lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 *
        lineHeatKernel α s y ^ 2
      ≤ ∫ y : ℝ, (2 * (lineHeatKernel α (t₁ - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) +
          2 * (lineHeatKernel α (t₁ - s) (x' - y) ^ 2 * lineHeatKernel α s y ^ 2)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (hi1.add hi2) (ae_of_all _ fun y ↦ by
            have hsq : (lineHeatKernel α (t₁ - s) (x - y) -
                  lineHeatKernel α (t₁ - s) (x' - y)) ^ 2 ≤
                2 * lineHeatKernel α (t₁ - s) (x - y) ^ 2 +
                  2 * lineHeatKernel α (t₁ - s) (x' - y) ^ 2 := by
              nlinarith [sq_nonneg (lineHeatKernel α (t₁ - s) (x - y) +
                lineHeatKernel α (t₁ - s) (x' - y))]
            nlinarith [sq_nonneg (lineHeatKernel α s y)])
    _ = 2 * (∫ y : ℝ, lineHeatKernel α (t₁ - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) +
          2 * (∫ y : ℝ, lineHeatKernel α (t₁ - s) (x' - y) ^ 2 * lineHeatKernel α s y ^ 2) := by
        rw [integral_add hi1 hi2, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]

/-- **Small-time $L^4$ narrow-wedge fluctuation and spatial-increment bounds**: for any
narrow-wedge mild solution `Z_nw`, there exists $C > 0$ such that for every $t_1 \in (0, T]$ and
all $x, x' \in [-\sqrt{\alpha t_1}, \sqrt{\alpha t_1}]$, the centered fluctuation
$N(t_1, x) := \mathcal{Z}(t_1, x) - G_\alpha(t_1, x)$ satisfies
$\mathbb{E}[|N(t_1, x)|^4] \le C t_1^{-1}$ and
$\mathbb{E}[|N(t_1, x) - N(t_1, x')|^4] \le C t_1^{-1} (|x - x'| / \sqrt{\alpha t_1})^2$. -/
theorem exists_narrowWedge_small_time_L4_bounds
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J) {lam : ℝ}
    {Z_nw : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_nw : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z_nw) :
    ∃ C > (0 : ℝ), ∀ (t₁ : Ioc (0 : ℝ) T),
      ∀ x ∈ Icc (-Real.sqrt (α * t₁.1)) (Real.sqrt (α * t₁.1)),
      ∀ x' ∈ Icc (-Real.sqrt (α * t₁.1)) (Real.sqrt (α * t₁.1)),
        (MemLp (fun ω ↦ Z_nw ω t₁ x - lineHeatKernel α t₁.1 x) 4 μ ∧
          ∫ ω, |Z_nw ω t₁ x - lineHeatKernel α t₁.1 x| ^ 4 ∂μ ≤ C * t₁.1 ^ (-1 : ℝ)) ∧
        (MemLp (fun ω ↦ (Z_nw ω t₁ x - lineHeatKernel α t₁.1 x) -
            (Z_nw ω t₁ x' - lineHeatKernel α t₁.1 x')) 4 μ ∧
          ∫ ω, |(Z_nw ω t₁ x - lineHeatKernel α t₁.1 x) -
            (Z_nw ω t₁ x' - lineHeatKernel α t₁.1 x')| ^ 4 ∂μ ≤
            C * t₁.1 ^ (-1 : ℝ) * (|x - x'| / Real.sqrt (α * t₁.1)) ^ 2) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨C₂, hC₂, hL4⟩ := exists_narrowWedge_lp_moments hα hT hJ hZ_nw (p := 2) (by norm_num)
  obtain ⟨C₀, hC₀_pos, hEnergy⟩ := exists_narrowWedge_spatial_increment_energy_bound
  let M₂ : ℝ := Real.sqrt C₂
  have hM₂ : 0 ≤ M₂ := Real.sqrt_nonneg C₂
  have hZ_mom : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ Z_nw ω s y) ((2 * 2 : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ 2 (fun ω ↦ Z_nw ω s y) ≤ M₂ * lineHeatKernel α s.1 y ^ 2 := fun s y ↦ by
    refine ⟨by convert (hL4 s y).1 using 1; norm_num, ?_⟩
    have hsq_le : lpSqNorm μ 2 (fun ω ↦ Z_nw ω s y) ^ 2 ≤
        (M₂ * lineHeatKernel α s.1 y ^ 2) ^ 2 := by
      rw [← integral_abs_pow_eq_lpSqNorm_pow (p := 2) (by norm_num), mul_pow,
        Real.sq_sqrt hC₂, ← pow_mul]
      exact (hL4 s y).2
    nlinarith [lpSqNorm_nonneg μ 2 (fun ω ↦ Z_nw ω s y),
      mul_nonneg hM₂ (sq_nonneg (lineHeatKernel α s.1 y))]
  let C_a : ℝ := (nwKernelConst α lam 2 * M₂ * Real.pi * (2 * Real.pi * α)⁻¹) ^ 2
  let C_b : ℝ := walshBdgConst 2 * (lam ^ 2 * M₂ * C₀ * α ^ (-(3 / 2 : ℝ))) ^ 2
  have hC_a : 0 ≤ C_a := sq_nonneg _
  have hC_b : 0 ≤ C_b := mul_nonneg (walshBdgConst_pos 2).le (sq_nonneg _)
  let C : ℝ := max C_a C_b + 1
  have hCa_le : C_a ≤ C := (le_max_left C_a C_b).trans (by linarith)
  have hCb_le : C_b ≤ C := (le_max_right C_a C_b).trans (by linarith)
  refine ⟨C, by positivity, fun t₁ x hx x' hx' ↦ ?_⟩
  have hpt_fluct : ∀ z : ℝ,
      MemLp (fun ω ↦ Z_nw ω t₁ z - lineHeatKernel α t₁.1 z) 4 μ ∧
      ∫ ω, |Z_nw ω t₁ z - lineHeatKernel α t₁.1 z| ^ 4 ∂μ ≤ C * t₁.1 ^ (-1 : ℝ) := fun z ↦ by
    obtain ⟨hP, hmild⟩ := hZ_nw.mild_eq t₁ z
    obtain ⟨hJ_lp, hJ_norm⟩ := memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ
      hZ_nw.measurable (p := 2) (by norm_num) (fun _ _ ↦ hM₂)
      (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 M₂) hZ_mom hP
    have hae : (fun ω ↦ Z_nw ω t₁ z - lineHeatKernel α t₁.1 z) =ᵐ[μ]
        J (lineNarrowWedgeMildIntegrand α lam Z_nw t₁ z) :=
      hmild.mono fun ω hω ↦ by dsimp only at hω ⊢; linarith
    have hJ_lp4 : MemLp (J (lineNarrowWedgeMildIntegrand α lam Z_nw t₁ z)) 4 μ := by
      simpa using hJ_lp
    refine ⟨hJ_lp4.ae_eq hae.symm, ?_⟩
    have hvol_eq : ∫ s in Ioc (0 : ℝ) t₁.1, Real.sqrt (t₁.1 / ((t₁.1 - s) * s)) * M₂ =
        M₂ * Real.pi * Real.sqrt t₁.1 := by
      rw [integral_mul_const, integral_sqrt_volterra_one t₁.2.1]; ring
    have hK_le : lineHeatKernel α t₁.1 z ^ 2 ≤ (2 * Real.pi * α)⁻¹ * t₁.1⁻¹ := by
      simpa only [mul_inv] using lineHeatKernel_sq_le_inv hα t₁.2.1 z
    have hnorm_le : lpSqNorm μ 2 (fun ω ↦ Z_nw ω t₁ z - lineHeatKernel α t₁.1 z) ≤
        (nwKernelConst α lam 2 * M₂ * Real.pi * (2 * Real.pi * α)⁻¹) *
          (Real.sqrt t₁.1 * t₁.1⁻¹) := by
      rw [hvol_eq] at hJ_norm
      rw [lpSqNorm_congr_ae 2 hae]
      have hnn : 0 ≤ nwKernelConst α lam 2 * (M₂ * Real.pi * Real.sqrt t₁.1) :=
        mul_nonneg (nwKernelConst_nonneg hα lam 2) (by positivity)
      exact hJ_norm.trans ((mul_le_mul_of_nonneg_left hK_le hnn).trans_eq (by ring))
    have hsq := pow_le_pow_left₀ (lpSqNorm_nonneg μ 2 _) hnorm_le 2
    rw [← integral_abs_pow_eq_lpSqNorm_pow (p := 2) (by norm_num)] at hsq
    have ht_pow : (Real.sqrt t₁.1 * t₁.1⁻¹) ^ 2 = t₁.1 ^ (-1 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt t₁.2.1.le, Real.rpow_neg_one]
      have htne : t₁.1 ≠ 0 := t₁.2.1.ne'; field_simp
    calc ∫ ω, |Z_nw ω t₁ z - lineHeatKernel α t₁.1 z| ^ 4 ∂μ
        ≤ C_a * t₁.1 ^ (-1 : ℝ) := hsq.trans_eq (by rw [mul_pow, ht_pow])
      _ ≤ C * t₁.1 ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right hCa_le (Real.rpow_nonneg t₁.2.1.le _)
  refine ⟨hpt_fluct x, (hpt_fluct x).1.sub (hpt_fluct x').1, ?_⟩
  obtain ⟨hPx, hmildx⟩ := hZ_nw.mild_eq t₁ x
  obtain ⟨hPx', hmildx'⟩ := hZ_nw.mild_eq t₁ x'
  let Hx := lineNarrowWedgeMildIntegrand α lam Z_nw t₁ x
  let Hx' := lineNarrowWedgeMildIntegrand α lam Z_nw t₁ x'
  let ΔH := Hx - Hx'
  have hΔH_pred : IsLinePredictableWalshIntegrand μ ℱ T ΔH :=
    isLinePredictableWalshIntegrand_sub hPx hPx'
  obtain ⟨hHx_lp, hHx_int, _⟩ := integrable_minkowski_lineNarrowWedgeMildIntegrand hα
    hZ_nw.measurable (p := 2) (by norm_num) (fun _ _ ↦ hM₂)
    (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 M₂) hZ_mom t₁ x
  obtain ⟨hHx'_lp, hHx'_int, _⟩ := integrable_minkowski_lineNarrowWedgeMildIntegrand hα
    hZ_nw.measurable (p := 2) (by norm_num) (fun _ _ ↦ hM₂)
    (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 M₂) hZ_mom t₁ x'
  have hΔH_lp : ∀ z, MemLp (ΔH z) ((2 * 2 : ℕ) : ℝ≥0∞) μ := fun z ↦ (hHx_lp z).sub (hHx'_lp z)
  let g : ℝ × ℝ → ℝ := fun z ↦ lpSqNorm μ 2 (ΔH z)
  have hΔH_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ |ΔH p.1 p.2| ^ (2 * 2)) :=
    (continuous_abs.measurable.comp
      ((measurable_uncurry_lineNarrowWedgeMildIntegrand α lam hZ_nw.measurable t₁ x).sub
        (measurable_uncurry_lineNarrowWedgeMildIntegrand α lam hZ_nw.measurable t₁ x'))).pow_const 4
  have hg_meas : Measurable g := (hΔH_m.stronglyMeasurable.integral_prod_right
    (f := fun z ω ↦ |ΔH z ω| ^ (2 * 2))).measurable.pow_const (1 / (2 : ℝ))
  have hg_int : Integrable g posHalfLineSpaceTimeMeasure := by
    refine ((hHx_int.const_mul 2).add (hHx'_int.const_mul 2)).mono'
      hg_meas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 2 _)]
    exact lpSqNorm_sub_le (by norm_num) (hHx_lp z) (hHx'_lp z)
  have hbdg : lpSqNorm μ 2 (J ΔH) ≤
      walshBdgConst 2 ^ (1 / (2 : ℝ)) * ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, g (s, y) :=
    IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated hJ hΔH_pred (p := 2) (by norm_num)
      hΔH_lp hg_int
  have hae_diff : (fun ω ↦ (Z_nw ω t₁ x - lineHeatKernel α t₁.1 x) -
      (Z_nw ω t₁ x' - lineHeatKernel α t₁.1 x')) =ᵐ[μ] J ΔH := by
    filter_upwards [hmildx, hmildx', IsLineWalshIntegralFor.map_sub hJ hPx hPx']
      with ω h1 h2 hsub
    have hj : J ΔH ω = J Hx ω - J Hx' ω := hsub
    rw [h1, h2, hj]; ring
  have hg_split : ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, g (s, y) =
      ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ, g (s, y) := by
    rw [posHalfLineSpaceTimeMeasure_def] at hg_int
    have houter_int : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, g (s, y)) (Ioi 0) :=
      hg_int.integral_prod_left
    rw [← Ioc_union_Ioi_eq_Ioi t₁.2.1.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (houter_int.mono_set Ioc_subset_Ioi_self)
        (houter_int.mono_set (Ioi_subset_Ioi t₁.2.1.le))]
    have hhi0 : ∫ s in Ioi t₁.1, ∫ y : ℝ, g (s, y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hnot : ¬ (0 < s ∧ s < t₁.1) := fun h ↦ not_lt.mpr (le_of_lt hs) h.2
        have hg0 : ∀ y, g (s, y) = 0 := fun y ↦ by
          have h0 : ΔH (s, y) = 0 := funext fun ω ↦ by
            change Hx (s, y) ω - Hx' (s, y) ω = 0
            dsimp only [Hx, Hx']
            rw [lineNarrowWedgeMildIntegrand_of_not_mem α lam Z_nw (sz := (s, y)) hnot,
              lineNarrowWedgeMildIntegrand_of_not_mem α lam Z_nw (sz := (s, y)) hnot, sub_self]
          dsimp only [g]; rw [h0, lpSqNorm_zero μ (by norm_num)]
        simp [hg0]
    rw [hhi0, add_zero]
  have hg_le_energy : ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ, g (s, y) ≤
      lam ^ 2 * M₂ * ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ,
        (lineHeatKernel α (t₁.1 - s) (x - y) - lineHeatKernel α (t₁.1 - s) (x' - y)) ^ 2 *
          lineHeatKernel α s y ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ lpSqNorm_nonneg μ 2 _)
      ((integrableOn_nw_space_inc_sq hα t₁.2.1 x x').const_mul (lam ^ 2 * M₂)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t₁.1))] with s hs hne
    have hst : s < t₁.1 := lt_of_le_of_ne hs.2 hne
    have hsT : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.trans t₁.2.2⟩
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ lpSqNorm_nonneg μ 2 _)
      ((integrable_nw_space_inc_slice hα hs.1 hst x x').const_mul (lam ^ 2 * M₂))
      (ae_of_all _ fun y ↦ ?_)
    have hΔeq : ΔH (s, y) = fun ω ↦
        (lam * (lineHeatKernel α (t₁.1 - s) (x - y) - lineHeatKernel α (t₁.1 - s) (x' - y))) *
          Z_nw ω ⟨s, hsT⟩ y := funext fun ω ↦ by
      change Hx (s, y) ω - Hx' (s, y) ω = _
      dsimp only [Hx, Hx']
      rw [lineNarrowWedgeMildIntegrand_of_mem α lam Z_nw t₁ x (sz := (s, y)) ⟨hs.1, hst⟩,
        lineNarrowWedgeMildIntegrand_of_mem α lam Z_nw t₁ x' (sz := (s, y)) ⟨hs.1, hst⟩]
      ring
    dsimp only [g]; rw [hΔeq, lpSqNorm_smul μ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (hZ_mom ⟨s, hsT⟩ y).2 (sq_nonneg _)).trans_eq (by ring)
  have hE := hEnergy hα t₁.2.1 (abs_le.mpr hx) (abs_le.mpr hx')
  have hnorm_le : lpSqNorm μ 2 (fun ω ↦ (Z_nw ω t₁ x - lineHeatKernel α t₁.1 x) -
      (Z_nw ω t₁ x' - lineHeatKernel α t₁.1 x')) ≤
      walshBdgConst 2 ^ (1 / (2 : ℝ)) *
        (lam ^ 2 * M₂ * (C₀ * α ^ (-(3 / 2 : ℝ)) * t₁.1 ^ (-(1 / 2 : ℝ)) *
          (|x - x'| / Real.sqrt (α * t₁.1)))) := by
    rw [lpSqNorm_congr_ae 2 hae_diff]; rw [hg_split] at hbdg
    exact hbdg.trans (mul_le_mul_of_nonneg_left
      (hg_le_energy.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
      (Real.rpow_nonneg (walshBdgConst_pos 2).le _))
  have hsq := pow_le_pow_left₀ (lpSqNorm_nonneg μ 2 _) hnorm_le 2
  rw [← integral_abs_pow_eq_lpSqNorm_pow (p := 2) (by norm_num)] at hsq
  have hbdg_sq : (walshBdgConst 2 ^ (1 / (2 : ℝ))) ^ 2 = walshBdgConst 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (walshBdgConst_pos 2).le]; norm_num
  have ht_sq : (t₁.1 ^ (-(1 / 2 : ℝ))) ^ 2 = t₁.1 ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul t₁.2.1.le]; norm_num
  calc ∫ ω, |(Z_nw ω t₁ x - lineHeatKernel α t₁.1 x) -
        (Z_nw ω t₁ x' - lineHeatKernel α t₁.1 x')| ^ 4 ∂μ
      ≤ C_b * t₁.1 ^ (-1 : ℝ) * (|x - x'| / Real.sqrt (α * t₁.1)) ^ 2 := by
        refine hsq.trans_eq ?_
        dsimp only [C_b]
        rw [show walshBdgConst 2 ^ (1 / (2 : ℝ)) *
            (lam ^ 2 * M₂ * (C₀ * α ^ (-(3 / 2 : ℝ)) * t₁.1 ^ (-(1 / 2 : ℝ)) *
              (|x - x'| / Real.sqrt (α * t₁.1)))) =
          walshBdgConst 2 ^ (1 / (2 : ℝ)) * (lam ^ 2 * M₂ * C₀ * α ^ (-(3 / 2 : ℝ))) *
            t₁.1 ^ (-(1 / 2 : ℝ)) * (|x - x'| / Real.sqrt (α * t₁.1)) by ring,
          mul_pow, mul_pow, mul_pow, hbdg_sq, ht_sq]
    _ ≤ C * t₁.1 ^ (-1 : ℝ) * (|x - x'| / Real.sqrt (α * t₁.1)) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCb_le (Real.rpow_nonneg t₁.2.1.le _)) (sq_nonneg _)

end NarrowWedgeSmallTimeL4

/-! ### standard Lean axioms Non-Vacuity Witness -/

section StandardAxiomsWitness

/-- **Under standard Lean axioms, non-vacuity witness**: on a canonical `[Nontrivial]` probability
space at
$\alpha = \lambda = T = 1$, there exist a narrow-wedge mild solution `Z_nw` and a family `Z_η`
($\eta > 0$) of heat-kernel-initialized mild solutions satisfying $L^2(\mu)$ convergence
$Z^{(\eta)} \to \mathcal{Z}$ as $\eta \downarrow 0^+$. -/
theorem exists_narrowWedge_approx_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z_nw : Ω → C(Ioc (0 : ℝ) 1, C(ℝ, ℝ)))
      (Z_η : ℝ → Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsNarrowWedgeMildSheSolution μ ℱ 1 J 1 1 Z_nw ∧
      (∀ η > 0, IsWholeLineMildSheSolution μ ℱ 1 J 1 1 (heatKernelInit 1 η) (Z_η η)) ∧
      (∀ (t : Ioc (0 : ℝ) 1) (x : ℝ),
        Tendsto (fun η ↦ ∫ ω, (Z_η η ω ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ x - Z_nw ω t x) ^ 2 ∂μ)
          (𝓝[>] 0) (𝓝 0)) := by
  classical
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  obtain ⟨Z_nw, hZ_nw, _⟩ := exists_isNarrowWedgeMildSheSolution zero_lt_one zero_lt_one hJ 1
  have hsol : ∀ η : ℝ, ∃ Z : Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ)),
      IsWholeLineMildSheSolution μ ℱ 1 J 1 1 (heatKernelInit 1 η) Z := fun η ↦
    let ⟨Z, hZ, _⟩ := exists_isWholeLineMildSheSolution zero_le_one hJ zero_lt_one 1
      (hasSubexpGrowth_heatKernelInit 1 η)
    ⟨Z, hZ⟩
  choose Z_η hZ_η using hsol
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, Z_nw, Z_η, hJ, hZ_nw, fun η _ ↦ hZ_η η,
    fun t x ↦ tendsto_integral_sq_heatKernelInit_sub_narrowWedge zero_lt_one zero_lt_one hJ 1
      hZ_nw (fun η _ ↦ hZ_η η) t x⟩

end StandardAxiomsWitness

end ProbabilityTheory.SheCore
