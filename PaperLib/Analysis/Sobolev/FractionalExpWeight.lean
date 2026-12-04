module

public import PaperLib.Analysis.Sobolev.ZeroTraceBessel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Exponential-Weight Commutation for Left-Sided Riemann–Liouville Fractional Integrals

Develops the exponential-weight commutation identity for the left-sided Riemann–Liouville
fractional integral $I_{0^+}^\gamma$ ($0 < \gamma < 1$) on $L^1((0, T); X)$ and $L^p((0, T); X)$,
under standard Lean axioms. For $a \in \mathbb{R}$, multiplying $I_{0^+}^\gamma g$ by the
exponential weight $e^{at}$ equals $I_{0^+}^\gamma(\mathcal{T}_{a,\gamma} g)$ almost everywhere
on $(0, T)$, where the bounded Volterra perturbation $\mathcal{T}_{a,\gamma}$ preserves
$L^p((0, T); X)$ for every $1 \le p \le \infty$.

## Main definitions

- `PaperLib.MeasureTheory.riemannLiouvilleExpAux`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpAux_def`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpAux_apply`:
  normalized Beta-exponential auxiliary function.
- `PaperLib.MeasureTheory.riemannLiouvilleExpKernel`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpKernel_def`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpKernel_apply`:
  continuous Volterra kernel.
- `PaperLib.MeasureTheory.riemannLiouvilleExpTransform`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpTransform_def`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpTransform_apply`:
  exponential-weight Volterra transform.

## Main results

- `PaperLib.MeasureTheory.riemannLiouvilleExpAux_zero`,
  `PaperLib.MeasureTheory.continuous_riemannLiouvilleExpKernel`,
  `PaperLib.MeasureTheory.abs_riemannLiouvilleExpKernel_le`,
  `PaperLib.MeasureTheory.riemannLiouvilleExpAux_eq_one_add_integral`:
  normalization, continuity, compact-interval uniform bound, and primitive identity.
- `PaperLib.MeasureTheory.memLp_riemannLiouvilleExpTransform`,
  `PaperLib.MeasureTheory.integrableOn_riemannLiouvilleExpTransform`:
  $L^p((0, T); X)$ and $L^1((0, T); X)$ preservation under the Volterra transform.
- `PaperLib.MeasureTheory.riemannLiouvilleIntegral_one_sub_exp_smul_riemannLiouvilleIntegral`,
  `PaperLib.MeasureTheory.exp_smul_riemannLiouvilleIntegral_ae_eq`:
  complementary semigroup identity for the exponentially weighted Riemann–Liouville integral and
  almost-everywhere commutation.

## References

- R. Zacher, *Maximal regularity of type $L_p$ for abstract parabolic Volterra equations*,
  J. Evol. Equ. 5 (2005), no. 1, 79–103, Section 2.
- J. Prüss, *Evolutionary Integral Equations and Applications*, Monographs in Mathematics,
  vol. 87, Birkhäuser, Basel, 1993, Chapter I.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Scalar Kernel and Auxiliary Beta-Exponential Function -/

section ScalarKernels

private lemma integrableOn_beta_weight {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (-γ) * y ^ (γ - 1)) (Ioo 0 1) volume := by
  have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
    ⟨hγ0, sub_pos.mpr hγ1⟩
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [show (1 - γ) - 1 = -γ by ring, mul_comm]

private lemma integrableOn_beta_weight_kernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (-γ) * y ^ γ) (Ioo 0 1) volume := by
  have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
    ⟨(by linarith : 0 < γ + 1), sub_pos.mpr hγ1⟩
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [show (γ + 1) - 1 = γ by ring, show (1 - γ) - 1 = -γ by ring, mul_comm]

/-- Normalized Beta-exponential auxiliary scalar function appearing in the exponential-weight
commutation formula for left-sided Riemann–Liouville integrals of order $\gamma \in (0, 1)$. -/
def riemannLiouvilleExpAux (a γ r : ℝ) : ℝ :=
  (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
    ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y)

/-- Function-level unfolding of `PaperLib.MeasureTheory.riemannLiouvilleExpAux`. -/
theorem riemannLiouvilleExpAux_def (a γ : ℝ) :
    riemannLiouvilleExpAux a γ = fun r ↦
      (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
        ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y) := by
  rfl

/-- Applied unfolding of `PaperLib.MeasureTheory.riemannLiouvilleExpAux`. -/
theorem riemannLiouvilleExpAux_apply (a γ r : ℝ) :
    riemannLiouvilleExpAux a γ r =
      (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
        ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y) := by
  rfl

/-- Normalization of `riemannLiouvilleExpAux` at `r = 0` via Euler's Beta integral. -/
@[simp]
theorem riemannLiouvilleExpAux_zero {a γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    riemannLiouvilleExpAux a γ 0 = 1 := by
  rw [riemannLiouvilleExpAux_apply]
  have hint_eq : (∫ y in Ioo (0 : ℝ) 1, (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * 0 * y)) =
      ∫ y in (0 : ℝ)..1, y ^ (γ - 1) * (1 - y) ^ ((1 - γ) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    simp [show (1 - γ) - 1 = -γ by ring, mul_comm]
  rw [hint_eq, TauCeti.integral_rpow_mul_one_sub_rpow hγ0 (sub_pos.mpr hγ1),
    ProbabilityTheory.beta, show γ + (1 - γ) = 1 by ring, Real.Gamma_one, div_one]
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have hG1γ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
  field_simp [hGγ.ne', hG1γ.ne']

/-- Continuous scalar Volterra kernel defining the exponential-weight Riemann–Liouville
perturbation transform. -/
def riemannLiouvilleExpKernel (a γ v : ℝ) : ℝ :=
  (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
    ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ γ * Real.exp (a * v * y)

/-- Function-level unfolding of `PaperLib.MeasureTheory.riemannLiouvilleExpKernel`. -/
theorem riemannLiouvilleExpKernel_def (a γ : ℝ) :
    riemannLiouvilleExpKernel a γ = fun v ↦
      (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
        ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ γ * Real.exp (a * v * y) := by
  rfl

/-- Applied unfolding of `PaperLib.MeasureTheory.riemannLiouvilleExpKernel`. -/
theorem riemannLiouvilleExpKernel_apply (a γ v : ℝ) :
    riemannLiouvilleExpKernel a γ v =
      (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
        ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ γ * Real.exp (a * v * y) := by
  rfl

/-- The Volterra kernel `riemannLiouvilleExpKernel a γ` is continuous on $\mathbb{R}$ whenever
$0 < \gamma < 1$. -/
@[fun_prop]
theorem continuous_riemannLiouvilleExpKernel {a γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Continuous (riemannLiouvilleExpKernel a γ) := by
  rw [riemannLiouvilleExpKernel_def, continuous_iff_continuousAt]
  intro v₀
  refine continuousAt_const.mul ?_
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F : ℝ → ℝ → ℝ := fun v y ↦ (1 - y) ^ (-γ) * y ^ γ * Real.exp (a * v * y)
  have hmeas : ∀ᶠ v in 𝓝 v₀, AEStronglyMeasurable (F v) μ :=
    Eventually.of_forall fun v ↦
      ((((measurable_const.sub measurable_id).pow_const _).mul
        (measurable_id.pow_const _)).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul continuous_id)).measurable
        ).aestronglyMeasurable
  let C : ℝ := Real.exp (|a| * (|v₀| + 1))
  have hdom_int : Integrable (fun y : ℝ ↦ C * ((1 - y) ^ (-γ) * y ^ γ)) μ :=
    (integrableOn_beta_weight_kernel hγ0 hγ1).const_mul C
  have hbound : ∀ᶠ v in 𝓝 v₀, ∀ᵐ y ∂μ, ‖F v y‖ ≤ C * ((1 - y) ^ (-γ) * y ^ γ) := by
    filter_upwards [Metric.ball_mem_nhds v₀ zero_lt_one] with v hv
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hv_abs : |v| ≤ |v₀| + 1 := by
      have hdist : |v - v₀| < 1 := by simpa [Real.dist_eq] using hv
      calc |v| = |(v - v₀) + v₀| := by ring_nf
        _ ≤ |v - v₀| + |v₀| := abs_add_le _ _
        _ ≤ 1 + |v₀| := by linarith
        _ = |v₀| + 1 := by ring
    have hwy : 0 < (1 - y) ^ (-γ) * y ^ γ :=
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _) (Real.rpow_pos_of_pos hy.1 _)
    have hexp : Real.exp (a * v * y) ≤ C := by
      refine Real.exp_le_exp.mpr ?_
      calc a * v * y ≤ |a * v * y| := le_abs_self _
        _ = |a| * |v| * |y| := by simp [abs_mul]
        _ = |a| * |v| * y := by rw [abs_of_pos hy.1]
        _ ≤ |a| * (|v₀| + 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_abs (abs_nonneg a)) hy.2.le
            hy.1.le (mul_nonneg (abs_nonneg a) (by positivity))
        _ = |a| * (|v₀| + 1) := mul_one _
    have hFnn : 0 ≤ F v y := mul_nonneg hwy.le (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hFnn]
    calc (1 - y) ^ (-γ) * y ^ γ * Real.exp (a * v * y)
        ≤ (1 - y) ^ (-γ) * y ^ γ * C := mul_le_mul_of_nonneg_left hexp hwy.le
      _ = C * ((1 - y) ^ (-γ) * y ^ γ) := mul_comm _ _
  have hcont : ∀ᵐ y ∂μ, ContinuousAt (fun v ↦ F v y) v₀ := by
    filter_upwards with y
    exact (continuous_const.mul
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).continuousAt
  exact continuousAt_of_dominated hmeas hbound hdom_int hcont

/-- Uniform bound on `[0, T]` for `|riemannLiouvilleExpKernel a γ v|` when $0 < \gamma < 1$ and
$0 \le T$. -/
theorem abs_riemannLiouvilleExpKernel_le {a γ T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ v ∈ Icc 0 T, |riemannLiouvilleExpKernel a γ v| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_riemannLiouvilleExpKernel hγ0 hγ1 (a := a)).continuousOn
  refine ⟨C, ?_, fun v hv ↦ by simpa [Real.norm_eq_abs] using hC v hv⟩
  exact (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)

/-- Integral primitive relation `riemannLiouvilleExpAux a γ r = 1 + ∫ v in Ioo 0 r,
a * riemannLiouvilleExpKernel a γ v` for $0 < \gamma < 1$ and $r \ge 0$, proved via the
fundamental theorem of calculus and Fubini's theorem. -/
theorem riemannLiouvilleExpAux_eq_one_add_integral {a γ r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 0 ≤ r) :
    riemannLiouvilleExpAux a γ r = 1 + ∫ v in Ioo 0 r, a * riemannLiouvilleExpKernel a γ v := by
  let c : ℝ := (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹
  let μ₁ : Measure ℝ := volume.restrict (Ioo 0 r)
  let μ₂ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F : ℝ × ℝ → ℝ := fun p ↦
    c * ((1 - p.2) ^ (-γ) * p.2 ^ (γ - 1) * (a * p.2 * Real.exp (a * p.1 * p.2)))
  have hF_meas : AEStronglyMeasurable F (μ₁.prod μ₂) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (1 - p.2) ^ (-γ) * p.2 ^ (γ - 1) :=
      ((measurable_const.sub measurable_snd).pow_const _).mul (measurable_snd.pow_const _)
    have hm2 : Measurable fun p : ℝ × ℝ ↦ a * p.2 * Real.exp (a * p.1 * p.2) :=
      (measurable_const.mul measurable_snd).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).mul continuous_snd)).measurable
    exact (measurable_const.mul (hm1.mul hm2)).aestronglyMeasurable
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    rw [integrable_prod_iff hF_meas]
    let M : ℝ := |c| * |a| * Real.exp (|a| * r)
    have : 0 ≤ M := by positivity
    have hdom_y : Integrable (fun y : ℝ ↦ M * ((1 - y) ^ (-γ) * y ^ γ)) μ₂ :=
      (integrableOn_beta_weight_kernel hγ0 hγ1).const_mul M
    have hslice_le : ∀ v ∈ Ioo 0 r, ∀ y ∈ Ioo 0 1,
        ‖F (v, y)‖ ≤ M * ((1 - y) ^ (-γ) * y ^ γ) := by
      intro v hv y hy
      have hwy : 0 < (1 - y) ^ (-γ) * y ^ γ :=
        mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _) (Real.rpow_pos_of_pos hy.1 _)
      have heq_pow : y ^ (γ - 1) * y = y ^ γ := by
        rw [← Real.rpow_add_one hy.1.ne', sub_add_cancel]
      have hF_eq : F (v, y) = c * a * Real.exp (a * v * y) * ((1 - y) ^ (-γ) * y ^ γ) := by
        dsimp only [F]
        rw [← heq_pow]
        ring
      have hexp : Real.exp (a * v * y) ≤ Real.exp (|a| * r) := by
        refine Real.exp_le_exp.mpr ?_
        calc a * v * y ≤ |a * v * y| := le_abs_self _
          _ = |a| * |v| * |y| := by simp [abs_mul]
          _ = |a| * v * y := by rw [abs_of_pos hv.1, abs_of_pos hy.1]
          _ ≤ |a| * r * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv.2.le (abs_nonneg a)) hy.2.le
              hy.1.le (mul_nonneg (abs_nonneg a) hr)
          _ = |a| * r := mul_one _
      rw [hF_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos hwy]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hwy.le
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hv_meas : AEStronglyMeasurable (fun y : ℝ ↦ F (v, y)) μ₂ := by
        have hm1 : Measurable fun y : ℝ ↦ (1 - y) ^ (-γ) * y ^ (γ - 1) :=
          ((measurable_const.sub measurable_id).pow_const _).mul (measurable_id.pow_const _)
        have hm2 : Measurable fun y : ℝ ↦ a * y * Real.exp (a * v * y) :=
          (measurable_const.mul measurable_id).mul
            (Real.continuous_exp.comp
              ((continuous_const.mul continuous_const).mul continuous_id)).measurable
        exact (measurable_const.mul (hm1.mul hm2)).aestronglyMeasurable
      refine hdom_y.mono' hv_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hslice_le v hv y hy
    · have : μ₁ Set.univ < ⊤ := by simp [μ₁]
      have hconst_int : Integrable (fun _ : ℝ ↦ ∫ y, M * ((1 - y) ^ (-γ) * y ^ γ) ∂μ₂) μ₁ :=
        integrable_const _
      refine hconst_int.mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hnn : 0 ≤ ∫ y, ‖F (v, y)‖ ∂μ₂ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_y ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hslice_le v hv y hy
  have hlhs : (∫ v, (∫ y, F (v, y) ∂μ₂) ∂μ₁) =
      ∫ v in Ioo 0 r, a * riemannLiouvilleExpKernel a γ v := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [riemannLiouvilleExpKernel_apply]
    have hcongr : (∫ y in Ioo 0 1, F (v, y)) =
        (a * c) * ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ γ * Real.exp (a * v * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have heq_pow : y ^ (γ - 1) * y = y ^ γ := by
        rw [← Real.rpow_add_one hy.1.ne', sub_add_cancel]
      dsimp only [F]
      rw [← heq_pow]
      ring
    rw [hcongr]
    dsimp only [c]
    ring
  have hrhs : (∫ y, (∫ v, F (v, y) ∂μ₁) ∂μ₂) = riemannLiouvilleExpAux a γ r - 1 := by
    have hftc : ∀ y : ℝ, (∫ v in Ioo 0 r, a * y * Real.exp (a * v * y)) =
        Real.exp (a * r * y) - 1 := by
      intro y
      have hderiv : ∀ v ∈ uIcc 0 r,
          HasDerivAt (fun v : ℝ ↦ Real.exp (a * v * y)) (a * y * Real.exp (a * v * y)) v := by
        intro v _
        have hlin : HasDerivAt (fun v : ℝ ↦ a * v * y) (a * y) v := by
          simpa [mul_assoc] using ((hasDerivAt_id' v).const_mul a).mul_const y
        simpa [mul_comm (Real.exp _)] using hlin.exp
      have hint : IntervalIntegrable (fun v : ℝ ↦ a * y * Real.exp (a * v * y)) volume 0 r :=
        (continuous_const.mul
          (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable 0 r
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    have hcongr : (∫ y, (∫ v, F (v, y) ∂μ₁) ∂μ₂) =
        c * ∫ y in Ioo 0 1,
          (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y) -
          (1 - y) ^ (-γ) * y ^ (γ - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      have hpull : (∫ v in Ioo 0 r, F (v, y)) =
          c * ((1 - y) ^ (-γ) * y ^ (γ - 1)) *
            ∫ v in Ioo 0 r, a * y * Real.exp (a * v * y) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
        dsimp only [F]
        ring
      rw [hpull, hftc y]
      ring
    have hint1 : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y))
        (Ioo 0 1) volume := by
      refine ((integrableOn_beta_weight hγ0 hγ1).const_mul (Real.exp (|a| * r))).mono' ?_ ?_
      · exact ((((measurable_const.sub measurable_id).pow_const _).mul
          (measurable_id.pow_const _)).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul continuous_const).mul continuous_id)).measurable
          ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hwy : 0 < (1 - y) ^ (-γ) * y ^ (γ - 1) :=
          mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _) (Real.rpow_pos_of_pos hy.1 _)
        have hexp : Real.exp (a * r * y) ≤ Real.exp (|a| * r) := by
          refine Real.exp_le_exp.mpr ?_
          calc a * r * y ≤ |a * r * y| := le_abs_self _
            _ = |a| * |r| * |y| := by simp [abs_mul]
            _ = |a| * r * y := by rw [abs_of_nonneg hr, abs_of_pos hy.1]
            _ ≤ |a| * r * 1 := by
              gcongr
              exact hy.2.le
            _ = |a| * r := mul_one _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwy.le (Real.exp_pos _).le)]
        calc (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y)
            ≤ (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (|a| * r) :=
              mul_le_mul_of_nonneg_left hexp hwy.le
          _ = Real.exp (|a| * r) * ((1 - y) ^ (-γ) * y ^ (γ - 1)) := mul_comm _ _
    have hint2 : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (-γ) * y ^ (γ - 1)) (Ioo 0 1) volume :=
      integrableOn_beta_weight hγ0 hγ1
    rw [hcongr, integral_sub hint1 hint2, mul_sub]
    have h0 : c * ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ (γ - 1) = 1 := by
      have hz := riemannLiouvilleExpAux_zero (a := a) hγ0 hγ1
      simpa [riemannLiouvilleExpAux_apply, c] using hz
    rw [h0, riemannLiouvilleExpAux_apply]
  have hfubini : (∫ v, (∫ y, F (v, y) ∂μ₂) ∂μ₁) = ∫ y, (∫ v, F (v, y) ∂μ₁) ∂μ₂ := by
    rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  linarith [hlhs, hrhs, hfubini]

end ScalarKernels

/-! ### 2. Exponential-Weight Transform and $L^p$ Preservation -/

section ExpTransform

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential-weight Volterra transform
$(\mathcal{T}_{a,\gamma} g)(s) = e^{as} g(s) + a \int_0^s K_{a,\gamma}(s - \tau) e^{a\tau}
g(\tau)\,\mathrm{d}\tau$ intertwining exponential weights with the left-sided Riemann–Liouville
integral $I_{0^+}^\gamma$. -/
def riemannLiouvilleExpTransform (a γ : ℝ) (g : ℝ → X) (s : ℝ) : X :=
  Real.exp (a * s) • g s +
    a • ∫ τ in Ioo 0 s, riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ)

/-- Function-level unfolding of `PaperLib.MeasureTheory.riemannLiouvilleExpTransform`. -/
theorem riemannLiouvilleExpTransform_def (a γ : ℝ) (g : ℝ → X) :
    riemannLiouvilleExpTransform a γ g = fun s ↦
      Real.exp (a * s) • g s +
        a • ∫ τ in Ioo 0 s, riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ) := by
  rfl

/-- Applied unfolding of `PaperLib.MeasureTheory.riemannLiouvilleExpTransform`. -/
theorem riemannLiouvilleExpTransform_apply (a γ : ℝ) (g : ℝ → X) (s : ℝ) :
    riemannLiouvilleExpTransform a γ g s =
      Real.exp (a * s) • g s +
        a • ∫ τ in Ioo 0 s, riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ) := by
  rfl

private lemma memLp_exp_smul_Ioo {a T : ℝ} {p : ℝ≥0∞} {g : ℝ → X}
    (hg : MemLp g p (volume.restrict (Ioo 0 T))) :
    MemLp (fun s ↦ Real.exp (a * s) • g s) p (volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hmeas : AEStronglyMeasurable (fun s ↦ Real.exp (a * s) • g s) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  have hbound : ∀ᵐ s ∂μ, ‖Real.exp (a * s) • g s‖ ≤ ‖Real.exp (|a| * T) • g s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hexp : Real.exp (a * s) ≤ Real.exp (|a| * T) := by
      refine Real.exp_le_exp.mpr ?_
      calc a * s ≤ |a * s| := le_abs_self _
        _ = |a| * |s| := abs_mul a s
        _ ≤ |a| * T := by
          rw [abs_of_pos hs.1]
          exact mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg a)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  exact (hg.const_smul (Real.exp (|a| * T))).mono hmeas hbound

private lemma integrableOn_exp_smul_Ioo {a T : ℝ} {g : ℝ → X}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ Real.exp (a * s) • g s) (Ioo 0 T) volume :=
  memLp_one_iff_integrable.mp (memLp_exp_smul_Ioo (memLp_one_iff_integrable.mpr hg))

/-- For $0 < \gamma < 1$, $1 \le p \le \infty$, and $T > 0$, the transform
`riemannLiouvilleExpTransform a γ` preserves $L^p((0, T); X)$. -/
theorem memLp_riemannLiouvilleExpTransform {a γ T : ℝ} {p : ℝ≥0∞}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 ≤ p) (hT : 0 < T) {g : ℝ → X}
    (hg : MemLp g p (volume.restrict (Ioo 0 T))) :
    MemLp (riemannLiouvilleExpTransform a γ g) p (volume.restrict (Ioo 0 T)) := by
  rw [riemannLiouvilleExpTransform_def]
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hterm1 : MemLp (fun s ↦ Real.exp (a * s) • g s) p μ :=
    memLp_exp_smul_Ioo hg
  have hg_int : IntegrableOn g (Ioo 0 T) volume := (hg.mono_exponent hp).integrable le_rfl
  let g₀ : ℝ → X := hg.aestronglyMeasurable.mk g
  have hg₀_meas : StronglyMeasurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → X := S.indicator fun p ↦
    riemannLiouvilleExpKernel a γ (p.1 - p.2) • (Real.exp (a * p.2) • g₀ p.2)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm_ker : Measurable fun p : ℝ × ℝ ↦ riemannLiouvilleExpKernel a γ (p.1 - p.2) :=
      ((continuous_riemannLiouvilleExpKernel hγ0 hγ1).comp
        (continuous_fst.sub continuous_snd)).measurable
    have hm_exp : Measurable fun p : ℝ × ℝ ↦ Real.exp (a * p.2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable
    exact hm_ker.aestronglyMeasurable.smul
      (hm_exp.aestronglyMeasurable.smul
        (hg₀_meas.comp_measurable measurable_snd).aestronglyMeasurable)
  have hprod_meas : AEStronglyMeasurable (fun s ↦ a • ∫ τ, K (s, τ) ∂μ) μ :=
    hK_meas.integral_prod_right'.const_smul a
  have hae_eq : (fun s ↦ a • ∫ τ, K (s, τ) ∂μ) =ᵐ[μ]
      fun s ↦ a • ∫ τ in Ioo 0 s,
        riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    congr 1
    have hsub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hs.2.le
    have hg_sub : g =ᵐ[volume.restrict (Ioo 0 s)] g₀ :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hg₀_ae
    have hslice : (∫ τ, K (s, τ) ∂μ) =
        ∫ τ, (Ioo 0 s).indicator
          (fun τ ↦ riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g₀ τ)) τ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      by_cases hτs : τ < s
      · have hmem : τ ∈ Ioo 0 s := ⟨hτ.1, hτs⟩
        simp [K, S, hτs, indicator_of_mem hmem]
      · simp [K, S, hτs]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    refine integral_congr_ae ?_
    filter_upwards [hg_sub] with τ hτ
    rw [hτ]
  have hterm2_meas : AEStronglyMeasurable
      (fun s ↦ a • ∫ τ in Ioo 0 s,
        riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ)) μ :=
    hprod_meas.congr hae_eq
  obtain ⟨C, hC_nn, hC_bd⟩ := abs_riemannLiouvilleExpKernel_le hγ0 hγ1 hT.le (a := a)
  let M : ℝ := |a| * (C * Real.exp (|a| * T) * ∫ τ in Ioo 0 T, ‖g τ‖)
  have hterm2_bd : ∀ᵐ s ∂μ,
      ‖a • ∫ τ in Ioo 0 s,
        riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ)‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hs.2.le
    have hdom_s : IntegrableOn (fun τ ↦ (C * Real.exp (|a| * T)) * ‖g τ‖) (Ioo 0 s) volume :=
      ((hg_int.mono_set hsub).norm).const_mul _
    have hnorm_le : ‖∫ τ in Ioo 0 s,
        riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ)‖ ≤
        ∫ τ in Ioo 0 s, (C * Real.exp (|a| * T)) * ‖g τ‖ := by
      refine norm_integral_le_of_norm_le hdom_s ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hsτ_mem : s - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hs.2, hτ.1]⟩
      have hexp : Real.exp (a * τ) ≤ Real.exp (|a| * T) := by
        refine Real.exp_le_exp.mpr ?_
        calc a * τ ≤ |a * τ| := le_abs_self _
          _ = |a| * |τ| := abs_mul a τ
          _ ≤ |a| * T := by
            rw [abs_of_pos hτ.1]
            exact mul_le_mul_of_nonneg_left (hτ.2.le.trans hs.2.le) (abs_nonneg a)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc |riemannLiouvilleExpKernel a γ (s - τ)| * (Real.exp (a * τ) * ‖g τ‖)
          ≤ C * (Real.exp (|a| * T) * ‖g τ‖) :=
            mul_le_mul (hC_bd _ hsτ_mem)
              (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hC_nn
        _ = (C * Real.exp (|a| * T)) * ‖g τ‖ := by ring
    have hmono : (∫ τ in Ioo 0 s, (C * Real.exp (|a| * T)) * ‖g τ‖) ≤
        (C * Real.exp (|a| * T)) * ∫ τ in Ioo 0 T, ‖g τ‖ := by
      simp_rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_nn (Real.exp_pos _).le)
      exact setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ hsub h)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hnorm_le.trans hmono) (abs_nonneg a)
  have hterm2 : MemLp
      (fun s ↦ a • ∫ τ in Ioo 0 s,
        riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g τ)) p μ :=
    (memLp_top_of_bound hterm2_meas M hterm2_bd).mono_exponent le_top
  exact hterm1.add hterm2

/-- For $0 < \gamma < 1$ and $T > 0$, `riemannLiouvilleExpTransform a γ` preserves
$L^1((0, T); X)$. -/
theorem integrableOn_riemannLiouvilleExpTransform {a γ T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) {g : ℝ → X}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (riemannLiouvilleExpTransform a γ g) (Ioo 0 T) volume :=
  memLp_one_iff_integrable.mp
    (memLp_riemannLiouvilleExpTransform hγ0 hγ1 le_rfl hT (memLp_one_iff_integrable.mpr hg))

end ExpTransform

/-! ### 3. Complementary Semigroup and Exponential Commutation -/

section Commutation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma integrableOn_exp_beta_kernel_slice {a γ τ t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτt : τ < t) :
    IntegrableOn
      (fun s : ℝ ↦
        ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
          ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s))
      (Ioo τ t) volume ∧
    (∫ s in Ioo τ t,
      ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s)) =
      Real.exp (a * τ) * riemannLiouvilleExpAux a γ (t - τ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
  let L : ℝ := t - τ
  have hL : 0 < L := sub_pos.mpr hτt
  have hbeta_int : IntegrableOn
      (fun s : ℝ ↦
        ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
          ((s - τ) ^ (γ - 1) / Real.Gamma γ))
      (Ioo τ t) volume := by
    have hIabs : IntervalIntegrable (fun s : ℝ ↦ |s - t| ^ (-γ) * |s - τ| ^ (γ - 1))
        volume τ t :=
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := t) (q := τ) (α := -γ) (β := γ - 1) (by linarith) (by linarith)).symm
    have hcongr : IntegrableOn (fun s : ℝ ↦ |s - t| ^ (-γ) * |s - τ| ^ (γ - 1))
        (Ioo τ t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτt.le).mp hIabs
    refine (hcongr.const_mul (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hst : |s - t| = t - s := by rw [abs_of_neg (sub_neg.mpr hs.2), neg_sub]
    have hsτ : |s - τ| = s - τ := abs_of_pos (sub_pos.mpr hs.1)
    rw [hst, hsτ, show (1 - γ) - 1 = -γ by ring]
    ring
  have hint_slice : IntegrableOn
      (fun s : ℝ ↦
        ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
          ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s))
      (Ioo τ t) volume := by
    let B : ℝ := Real.exp (|a| * max |τ| |t|)
    refine (hbeta_int.const_mul B).mono' ?_ ?_
    · have hm1 : Measurable fun s : ℝ ↦ (t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ) :=
        ((measurable_const.sub measurable_id).pow_const _).div_const _
      have hm2 : Measurable fun s : ℝ ↦ (s - τ) ^ (γ - 1) / Real.Gamma γ :=
        ((measurable_id.sub measurable_const).pow_const _).div_const _
      have hm3 : Measurable fun s : ℝ ↦ Real.exp (a * s) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hsτ : 0 < s - τ := sub_pos.mpr hs.1
      have hk_nn : 0 ≤ ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
          ((s - τ) ^ (γ - 1) / Real.Gamma γ) := by positivity
      have hs_abs : |s| ≤ max |τ| |t| := by
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le τ).trans hs.1.le),
          le_trans hs.2.le ((le_abs_self t).trans (le_max_right _ _))⟩
      have hexp : Real.exp (a * s) ≤ B := by
        refine Real.exp_le_exp.mpr ?_
        calc a * s ≤ |a * s| := le_abs_self _
          _ = |a| * |s| := abs_mul a s
          _ ≤ |a| * max |τ| |t| := mul_le_mul_of_nonneg_left hs_abs (abs_nonneg a)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk_nn (Real.exp_pos _).le)]
      calc ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
            ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s)
          ≤ ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
              ((s - τ) ^ (γ - 1) / Real.Gamma γ) * B := mul_le_mul_of_nonneg_left hexp hk_nn
        _ = B * (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
              ((s - τ) ^ (γ - 1) / Real.Gamma γ)) := mul_comm _ _
  refine ⟨hint_slice, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτt.le]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦
      ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s))
    τ (a := (0 : ℝ)) (b := L)
  simp only [zero_add, L, sub_add_cancel] at hshift
  rw [← hshift]
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦
      ((t - (u + τ)) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        (((u + τ) - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * (u + τ)))
    (a := (0 : ℝ)) (b := 1) hL.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  have hscale' : (∫ u in (0 : ℝ)..L,
      ((t - (u + τ)) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        (((u + τ) - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * (u + τ))) =
      L * ∫ y in (0 : ℝ)..1,
        ((t - (L * y + τ)) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
          (((L * y + τ) - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * (L * y + τ)) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  rw [hscale', intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, riemannLiouvilleExpAux_apply, ← mul_assoc, mul_comm (Real.exp (a * τ)),
    mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have h1 : t - (L * y + τ) = L * (1 - y) := by dsimp only [L]; ring
  have h2 : L * y + τ - τ = L * y := by ring
  have h3 : Real.exp (a * (L * y + τ)) = Real.exp (a * τ) * Real.exp (a * L * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hL_pow : L * (L ^ (-γ) * L ^ (γ - 1)) = 1 := by
    calc L * (L ^ (-γ) * L ^ (γ - 1)) = L ^ (1 : ℝ) * L ^ (-γ) * L ^ (γ - 1) := by
          rw [Real.rpow_one, mul_assoc]
      _ = L ^ (1 + -γ + (γ - 1)) := by
          rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      _ = 1 := by simp [show 1 + -γ + (γ - 1) = (0 : ℝ) by ring]
  rw [h1, h2, h3, show (1 - γ) - 1 = -γ by ring,
    Real.mul_rpow hL.le hy1.le, Real.mul_rpow hL.le hy0.le]
  calc L * (((L ^ (-γ) * (1 - y) ^ (-γ)) / Real.Gamma (1 - γ)) *
        ((L ^ (γ - 1) * y ^ (γ - 1)) / Real.Gamma γ) *
        (Real.exp (a * τ) * Real.exp (a * L * y)))
      = (L * (L ^ (-γ) * L ^ (γ - 1))) *
          (Real.exp (a * τ) * ((Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
            ((1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * L * y)))) := by ring
    _ = Real.exp (a * τ) * ((Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
          ((1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * L * y))) := by rw [hL_pow, one_mul]
    _ = (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ *
          (Real.exp (a * τ) * ((1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * (t - τ) * y))) := by
        dsimp only [L]
        ring

private lemma abs_riemannLiouvilleExpAux_le {a γ r T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    |riemannLiouvilleExpAux a γ r| ≤ Real.exp (|a| * T) := by
  have : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
  let c : ℝ := (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have haux_nn : 0 ≤ riemannLiouvilleExpAux a γ r := by
    rw [riemannLiouvilleExpAux_apply]
    refine mul_nonneg hc_nn (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_)
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos h1y _).le
      (Real.rpow_pos_of_pos hy.1 _).le) (Real.exp_pos _).le
  rw [abs_of_nonneg haux_nn, riemannLiouvilleExpAux_apply]
  have hint1 : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y))
      (Ioo 0 1) volume := by
    refine ((integrableOn_beta_weight hγ0 hγ1).const_mul (Real.exp (|a| * T))).mono' ?_ ?_
    · exact ((((measurable_const.sub measurable_id).pow_const _).mul
        (measurable_id.pow_const _)).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul continuous_id)).measurable
        ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hwy : 0 < (1 - y) ^ (-γ) * y ^ (γ - 1) :=
        mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _) (Real.rpow_pos_of_pos hy.1 _)
      have hexp : Real.exp (a * r * y) ≤ Real.exp (|a| * T) := by
        refine Real.exp_le_exp.mpr ?_
        calc a * r * y ≤ |a * r * y| := le_abs_self _
          _ = |a| * |r| * |y| := by simp [abs_mul]
          _ = |a| * r * y := by rw [abs_of_nonneg hr0, abs_of_pos hy.1]
          _ ≤ |a| * T * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrT (abs_nonneg a)) hy.2.le
              hy.1.le (mul_nonneg (abs_nonneg a) (hr0.trans hrT))
          _ = |a| * T := mul_one _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwy.le (Real.exp_pos _).le)]
      calc (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y)
          ≤ (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (|a| * T) :=
            mul_le_mul_of_nonneg_left hexp hwy.le
        _ = Real.exp (|a| * T) * ((1 - y) ^ (-γ) * y ^ (γ - 1)) := mul_comm _ _
  have hmono : (∫ y in Ioo (0 : ℝ) 1, (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y)) ≤
      ∫ y in Ioo (0 : ℝ) 1, Real.exp (|a| * T) * ((1 - y) ^ (-γ) * y ^ (γ - 1)) := by
    refine setIntegral_mono_on hint1
      ((integrableOn_beta_weight hγ0 hγ1).const_mul _) measurableSet_Ioo fun y hy ↦ ?_
    have hwy : 0 < (1 - y) ^ (-γ) * y ^ (γ - 1) :=
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _) (Real.rpow_pos_of_pos hy.1 _)
    have hexp : Real.exp (a * r * y) ≤ Real.exp (|a| * T) := by
      refine Real.exp_le_exp.mpr ?_
      calc a * r * y ≤ |a * r * y| := le_abs_self _
        _ = |a| * |r| * |y| := by simp [abs_mul]
        _ = |a| * r * y := by rw [abs_of_nonneg hr0, abs_of_pos hy.1]
        _ ≤ |a| * T * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrT (abs_nonneg a)) hy.2.le
            hy.1.le (mul_nonneg (abs_nonneg a) (hr0.trans hrT))
        _ = |a| * T := mul_one _
    calc (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y)
        ≤ (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (|a| * T) :=
          mul_le_mul_of_nonneg_left hexp hwy.le
      _ = Real.exp (|a| * T) * ((1 - y) ^ (-γ) * y ^ (γ - 1)) := mul_comm _ _
  have h0 : c * ∫ y in Ioo (0 : ℝ) 1, (1 - y) ^ (-γ) * y ^ (γ - 1) = 1 := by
    have hz := riemannLiouvilleExpAux_zero (a := a) hγ0 hγ1
    simpa [riemannLiouvilleExpAux_apply, c] using hz
  calc c * ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ (γ - 1) * Real.exp (a * r * y)
      ≤ c * ∫ y in Ioo 0 1, Real.exp (|a| * T) * ((1 - y) ^ (-γ) * y ^ (γ - 1)) :=
        mul_le_mul_of_nonneg_left hmono hc_nn
    _ = Real.exp (|a| * T) * (c * ∫ y in Ioo 0 1, (1 - y) ^ (-γ) * y ^ (γ - 1)) := by
        rw [integral_const_mul]; ring
    _ = Real.exp (|a| * T) := by rw [h0, mul_one]

private lemma integrableOn_rlIntegral_Ioo {γ T : ℝ}
    (hγ0 : 0 < γ) {g : ℝ → X} (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (riemannLiouvilleIntegral γ 0 g) (Ioo 0 T) volume := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let g₀ : ℝ → X := hg.aestronglyMeasurable.mk g
  have hg₀_meas : StronglyMeasurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ μ := hg.congr hg₀_ae
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → X := S.indicator fun p ↦
    ((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ) • g₀ p.2
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (γ - 1) / Real.Gamma γ :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact hm.aestronglyMeasurable.smul
      (hg₀_meas.comp_measurable measurable_snd).aestronglyMeasurable
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
      have hker : IntegrableOn (fun s : ℝ ↦ (s - τ) ^ (γ - 1) / Real.Gamma γ) (Ioo τ T) volume := by
        have hI : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 (T - τ) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hI' : IntervalIntegrable (fun s : ℝ ↦ (s - τ) ^ (γ - 1)) volume τ T := by
          simpa [sub_self] using hI.comp_sub_right τ
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.2.le).mp hI').div_const _
      have hint : Integrable
          ((Ioo τ T).indicator fun s ↦ ((s - τ) ^ (γ - 1) / Real.Gamma γ) • g₀ τ) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact hker.smul_const (g₀ τ)
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hτs : τ < s
      · have hmem : s ∈ Ioo τ T := ⟨hτs, hs.2⟩
        simp [K, S, hτs, indicator_of_mem hmem]
      · simp [K, S, hτs]
    · have hdom : Integrable (fun τ : ℝ ↦ (T ^ γ / Real.Gamma (γ + 1)) * ‖g₀ τ‖) μ :=
        hg₀_int.norm.const_mul _
      refine hdom.mono' hK_meas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
      have hnn : 0 ≤ ∫ s, ‖K (s, τ)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have heq_norm : (∫ s, ‖K (s, τ)‖ ∂μ) =
          ∫ s in Ioo τ T, ((s - τ) ^ (γ - 1) / Real.Gamma γ) * ‖g₀ τ‖ := by
        have h1 : (∫ s, ‖K (s, τ)‖ ∂μ) = ∫ s, (Ioo τ T).indicator
            (fun s ↦ ((s - τ) ^ (γ - 1) / Real.Gamma γ) * ‖g₀ τ‖) s ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hτs : τ < s
          · have hmem : s ∈ Ioo τ T := ⟨hτs, hs.2⟩
            have hsτ : 0 < s - τ := sub_pos.mpr hτs
            simp [K, S, hτs, indicator_of_mem hmem, norm_smul,
              abs_of_pos (Real.rpow_pos_of_pos hsτ _), abs_of_pos hGγ]
          · simp [K, S, hτs]
        rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      rw [heq_norm, integral_mul_const]
      have hint_val : (∫ s in Ioo τ T, (s - τ) ^ (γ - 1) / Real.Gamma γ) =
          (T - τ) ^ γ / Real.Gamma (γ + 1) := by
        have hI : (∫ s in Ioo τ T, (s - τ) ^ (γ - 1)) = (T - τ) ^ γ / γ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le,
            intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (γ - 1)) τ, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hγ0.ne', sub_zero]
        rw [integral_div, hI, Real.Gamma_add_one hγ0.ne']
        field_simp [hγ0.ne', hGγ.ne']
      rw [hint_val]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hTτ_nn : 0 ≤ T - τ := sub_nonneg.mpr hτ.2.le
      gcongr
      linarith [hτ.1]
  have hint_left : Integrable (fun s ↦ ∫ τ, K (s, τ) ∂μ) μ := hK_int.integral_prod_left
  refine hint_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hs.2.le
  have hslice : (∫ τ, K (s, τ) ∂μ) =
      ∫ τ, (Ioo 0 s).indicator (fun τ ↦ ((s - τ) ^ (γ - 1) / Real.Gamma γ) • g₀ τ) τ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτs : τ < s
    · have hmem : τ ∈ Ioo 0 s := ⟨hτ.1, hτs⟩
      simp [K, S, hτs, indicator_of_mem hmem]
    · simp [K, S, hτs]
  rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    ← riemannLiouvilleIntegral_def]
  exact (riemannLiouvilleIntegral_congr_ae_Ioo_of_le hg₀_ae hs.2.le).symm

/-- **Complementary semigroup identity for exponentially weighted Riemann–Liouville integrals**:
for $0 < \gamma < 1$, $T > 0$, $g \in L^1((0, T); X)$, and $t \in [0, T]$,
$I_{0^+}^{1 - \gamma}(s \mapsto e^{as} I_{0^+}^\gamma g(s))(t) =
\int_{(0, t)} (\mathcal{T}_{a,\gamma} g)(s)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_one_sub_exp_smul_riemannLiouvilleIntegral
    [CompleteSpace X] {a γ T t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T)
    {g : ℝ → X} (hg : IntegrableOn g (Ioo 0 T) volume) (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral (1 - γ) 0
      (fun s ↦ Real.exp (a * s) • riemannLiouvilleIntegral γ 0 g s) t =
      ∫ s in Ioo 0 t, riemannLiouvilleExpTransform a γ g s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hgt : IntegrableOn g (Ioo 0 t) volume := hg.mono_set (Ioo_subset_Ioo_right ht.2)
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let g₀ : ℝ → X := hgt.aestronglyMeasurable.mk g
    have hg₀_meas : StronglyMeasurable g₀ := hgt.aestronglyMeasurable.stronglyMeasurable_mk
    have hg₀_ae : g =ᵐ[μ] g₀ := hgt.aestronglyMeasurable.ae_eq_mk
    have hg₀_int : Integrable g₀ μ := hgt.congr hg₀_ae
    have hcongr_lhs :
        riemannLiouvilleIntegral (1 - γ) 0
          (fun s ↦ Real.exp (a * s) • riemannLiouvilleIntegral γ 0 g s) t =
        riemannLiouvilleIntegral (1 - γ) 0
          (fun s ↦ Real.exp (a * s) • riemannLiouvilleIntegral γ 0 g₀ s) t := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      rw [riemannLiouvilleIntegral_congr_ae_Ioo_of_le hg₀_ae hs.2.le]
    have hcongr_rhs : (∫ s in Ioo 0 t, riemannLiouvilleExpTransform a γ g s) =
        ∫ s in Ioo 0 t, riemannLiouvilleExpTransform a γ g₀ s := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg₀_ae] with s hs hgs
      have hg_sub : g =ᵐ[volume.restrict (Ioo 0 s)] g₀ :=
        ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2.le) le_rfl) hg₀_ae
      simp only [riemannLiouvilleExpTransform_apply, hgs]
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [hg_sub] with τ hτ
      rw [hτ]
    rw [hcongr_lhs, hcongr_rhs]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
    have hG1γ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K₁ : ℝ × ℝ → X := S.indicator fun p ↦
      (((t - p.1) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        ((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * p.1)) • g₀ p.2
    have hK₁_meas : AEStronglyMeasurable K₁ (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ) :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (γ - 1) / Real.Gamma γ :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      have hm3 : Measurable fun p : ℝ × ℝ ↦ Real.exp (a * p.1) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable.smul
        (hg₀_meas.comp_measurable measurable_snd).aestronglyMeasurable
    have hK₁_int : Integrable K₁ (μ.prod μ) := by
      rw [integrable_prod_iff' hK₁_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        obtain ⟨hslice_int, -⟩ := integrableOn_exp_beta_kernel_slice (a := a) hγ0 hγ1 hτ.2
        have hint : Integrable
            ((Ioo τ t).indicator fun s ↦
              (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
                ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s)) • g₀ τ) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact hslice_int.smul_const (g₀ τ)
        refine hint.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hτs : τ < s
        · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
          simp [K₁, S, hτs, indicator_of_mem hmem]
        · simp [K₁, S, hτs]
      · have hdom : Integrable
            (fun τ : ℝ ↦ (Real.exp (|a| * t) * Real.exp (|a| * t)) * ‖g₀ τ‖) μ :=
          hg₀_int.norm.const_mul _
        refine hdom.mono' hK₁_meas.norm.prod_swap.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        obtain ⟨-, hslice_val⟩ := integrableOn_exp_beta_kernel_slice (a := a) hγ0 hγ1 hτ.2
        have hnn : 0 ≤ ∫ s, ‖K₁ (s, τ)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have heq_norm : (∫ s, ‖K₁ (s, τ)‖ ∂μ) =
            (Real.exp (a * τ) * riemannLiouvilleExpAux a γ (t - τ)) * ‖g₀ τ‖ := by
          have h1 : (∫ s, ‖K₁ (s, τ)‖ ∂μ) = ∫ s, (Ioo τ t).indicator
              (fun s ↦ (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
                ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s)) * ‖g₀ τ‖) s ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            by_cases hτs : τ < s
            · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
              have hts : 0 < t - s := sub_pos.mpr hs.2
              have hsτ : 0 < s - τ := sub_pos.mpr hτs
              simp [K₁, S, hτs, indicator_of_mem hmem, norm_smul,
                abs_of_pos (Real.rpow_pos_of_pos hts _),
                abs_of_pos (Real.rpow_pos_of_pos hsτ _),
                abs_of_pos hG1γ, abs_of_pos hGγ, abs_of_pos (Real.exp_pos _)]
            · simp [K₁, S, hτs]
          rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
            integral_mul_const, hslice_val]
        rw [heq_norm]
        have hexp : Real.exp (a * τ) ≤ Real.exp (|a| * t) := by
          refine Real.exp_le_exp.mpr ?_
          calc a * τ ≤ |a * τ| := le_abs_self _
            _ = |a| * |τ| := abs_mul a τ
            _ ≤ |a| * t := by
              rw [abs_of_pos hτ.1]
              exact mul_le_mul_of_nonneg_left hτ.2.le (abs_nonneg a)
        have haux_le : riemannLiouvilleExpAux a γ (t - τ) ≤ Real.exp (|a| * t) :=
          (le_abs_self _).trans
            (abs_riemannLiouvilleExpAux_le hγ0 hγ1 (sub_pos.mpr hτ.2).le (by linarith [hτ.1]))
        have haux_nn : 0 ≤ riemannLiouvilleExpAux a γ (t - τ) := by
          rw [riemannLiouvilleExpAux_apply]
          have hc : 0 ≤ (Real.Gamma (1 - γ) * Real.Gamma γ)⁻¹ := by positivity
          refine mul_nonneg hc (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_)
          exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _).le
            (Real.rpow_pos_of_pos hy.1 _).le) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hexp haux_le haux_nn (Real.exp_pos _).le) (norm_nonneg _)
    have hlhs :
        riemannLiouvilleIntegral (1 - γ) 0
          (fun s ↦ Real.exp (a * s) • riemannLiouvilleIntegral γ 0 g₀ s) t =
        ∫ s, (∫ τ, K₁ (s, τ) ∂μ) ∂μ := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hslice : (∫ τ, K₁ (s, τ) ∂μ) = ∫ τ, (Ioo 0 s).indicator (fun τ ↦
          ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) •
            (Real.exp (a * s) • (((s - τ) ^ (γ - 1) / Real.Gamma γ) • g₀ τ))) τ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases hτs : τ < s
        · have hmem : τ ∈ Ioo 0 s := ⟨hτ.1, hτs⟩
          simp [K₁, S, hτs, indicator_of_mem hmem, smul_smul]
          congr 1
          ring
        · simp [K₁, S, hτs]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul, integral_smul, riemannLiouvilleIntegral_def]
    have hmid : (∫ τ, (∫ s, K₁ (s, τ) ∂μ) ∂μ) =
        ∫ τ in Ioo 0 t, (Real.exp (a * τ) * riemannLiouvilleExpAux a γ (t - τ)) • g₀ τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
      obtain ⟨-, hslice_val⟩ := integrableOn_exp_beta_kernel_slice (a := a) hγ0 hγ1 hτ.2
      have hslice : (∫ s, K₁ (s, τ) ∂μ) = ∫ s, (Ioo τ t).indicator (fun s ↦
          (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
            ((s - τ) ^ (γ - 1) / Real.Gamma γ) * Real.exp (a * s)) • g₀ τ) s ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hτs : τ < s
        · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
          simp [K₁, S, hτs, indicator_of_mem hmem]
        · simp [K₁, S, hτs]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const, hslice_val]
    let K₂ : ℝ × ℝ → X := S.indicator fun p ↦
      a • (riemannLiouvilleExpKernel a γ (p.1 - p.2) • (Real.exp (a * p.2) • g₀ p.2))
    have hK₂_meas : AEStronglyMeasurable K₂ (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm_ker : Measurable fun p : ℝ × ℝ ↦ riemannLiouvilleExpKernel a γ (p.1 - p.2) :=
        ((continuous_riemannLiouvilleExpKernel hγ0 hγ1).comp
          (continuous_fst.sub continuous_snd)).measurable
      have hm_exp : Measurable fun p : ℝ × ℝ ↦ Real.exp (a * p.2) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable
      exact ((hm_ker.aestronglyMeasurable.smul
        (hm_exp.aestronglyMeasurable.smul
          (hg₀_meas.comp_measurable measurable_snd).aestronglyMeasurable)).const_smul a)
    obtain ⟨C, hC_nn, hC_bd⟩ := abs_riemannLiouvilleExpKernel_le hγ0 hγ1 hT.le (a := a)
    have hK₂_int : Integrable K₂ (μ.prod μ) := by
      rw [integrable_prod_iff' hK₂_meas]
      have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        let Mτ : ℝ := |a| * (C * (Real.exp (a * τ) * ‖g₀ τ‖))
        have hcont_s : Continuous fun s : ℝ ↦
            a • (riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g₀ τ)) :=
          ((continuous_riemannLiouvilleExpKernel hγ0 hγ1).comp
            (continuous_id.sub continuous_const)).smul continuous_const |>.const_smul a
        have hdom_s : Integrable (fun _ : ℝ ↦ Mτ) (volume.restrict (Ioo τ t)) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hint_s : IntegrableOn
            (fun s : ℝ ↦
              a • (riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g₀ τ)))
            (Ioo τ t) volume := by
          refine hdom_s.mono' hcont_s.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsτ : s - τ ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hτ.1, ht.2]⟩
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hC_bd _ hsτ)
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
            (abs_nonneg a)
        have hint : Integrable
            ((Ioo τ t).indicator fun s ↦
              a • (riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g₀ τ))) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact hint_s
        refine hint.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hτs : τ < s
        · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
          simp [K₂, S, hτs, indicator_of_mem hmem]
        · simp [K₂, S, hτs]
      · have hdom : Integrable
            (fun τ : ℝ ↦ (t * (|a| * C * Real.exp (|a| * t))) * ‖g₀ τ‖) μ :=
          hg₀_int.norm.const_mul _
        refine hdom.mono' hK₂_meas.norm.prod_swap.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hnn : 0 ≤ ∫ s, ‖K₂ (s, τ)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hexp : Real.exp (a * τ) ≤ Real.exp (|a| * t) := by
          refine Real.exp_le_exp.mpr ?_
          calc a * τ ≤ |a * τ| := le_abs_self _
            _ = |a| * |τ| := abs_mul a τ
            _ ≤ |a| * t := by
              rw [abs_of_pos hτ.1]
              exact mul_le_mul_of_nonneg_left hτ.2.le (abs_nonneg a)
        have hconst_int : Integrable
            (fun _ : ℝ ↦ (|a| * C * Real.exp (|a| * t)) * ‖g₀ τ‖) μ := integrable_const _
        have hle_pt : (∫ s, ‖K₂ (s, τ)‖ ∂μ) ≤
            ∫ _s, (|a| * C * Real.exp (|a| * t)) * ‖g₀ τ‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hconst_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hτs : τ < s
          · have hsτ : s - τ ∈ Icc 0 T := ⟨by linarith [hτs], by linarith [hs.2, hτ.1, ht.2]⟩
            simp only [K₂, S, mem_ofPred_eq, hτs, indicator_of_mem, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            calc |a| * (|riemannLiouvilleExpKernel a γ (s - τ)| * (Real.exp (a * τ) * ‖g₀ τ‖))
                ≤ |a| * (C * (Real.exp (|a| * t) * ‖g₀ τ‖)) := by
                  gcongr
                  exact hC_bd _ hsτ
              _ = (|a| * C * Real.exp (|a| * t)) * ‖g₀ τ‖ := by ring
          · simp only [K₂, S, mem_ofPred_eq, hτs, not_false_eq_true, indicator_of_notMem,
              norm_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg a) hC_nn) (Real.exp_pos _).le)
              (norm_nonneg _)
        have hvol : μ.real Set.univ = t := by
          simp [μ, Measure.real_def, Real.volume_Ioo, ht0.le]
        calc (∫ s, ‖K₂ (s, τ)‖ ∂μ)
            ≤ ∫ _s, (|a| * C * Real.exp (|a| * t)) * ‖g₀ τ‖ ∂μ := hle_pt
          _ = (t * (|a| * C * Real.exp (|a| * t))) * ‖g₀ τ‖ := by
            rw [integral_const, smul_eq_mul, hvol]
            ring
    have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (a * s) • g₀ s) μ :=
      integrableOn_exp_smul_Ioo hg₀_int
    have hk2_left_int : Integrable (fun τ : ℝ ↦ ∫ s, K₂ (s, τ) ∂μ) μ :=
      hK₂_int.integral_prod_right
    have hk2_right_int : Integrable (fun s : ℝ ↦ ∫ τ, K₂ (s, τ) ∂μ) μ :=
      hK₂_int.integral_prod_left
    have hsplit : (fun τ ↦ (Real.exp (a * τ) * riemannLiouvilleExpAux a γ (t - τ)) • g₀ τ) =ᵐ[μ]
        fun τ ↦ Real.exp (a * τ) • g₀ τ + ∫ s, K₂ (s, τ) ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
      have haux := riemannLiouvilleExpAux_eq_one_add_integral (a := a) hγ0 hγ1 (sub_pos.mpr hτ.2).le
      have hshift : (∫ v in Ioo 0 (t - τ), a * riemannLiouvilleExpKernel a γ v) =
          ∫ s in Ioo τ t, a * riemannLiouvilleExpKernel a γ (s - τ) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (sub_pos.mpr hτ.2).le,
          ← intervalIntegral.integral_of_le hτ.2.le]
        have hc := intervalIntegral.integral_comp_sub_right
          (fun v ↦ a * riemannLiouvilleExpKernel a γ v) τ (a := τ) (b := t)
        simp only [sub_self] at hc
        exact hc.symm
      have hslice : (∫ s, K₂ (s, τ) ∂μ) =
          (∫ s in Ioo τ t, a * riemannLiouvilleExpKernel a γ (s - τ)) •
            (Real.exp (a * τ) • g₀ τ) := by
        have h1 : (∫ s, K₂ (s, τ) ∂μ) = ∫ s, (Ioo τ t).indicator
            (fun s ↦ (a * riemannLiouvilleExpKernel a γ (s - τ)) • (Real.exp (a * τ) • g₀ τ))
            s ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hτs : τ < s
          · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
            simp [K₂, S, hτs, indicator_of_mem hmem, smul_smul, mul_assoc]
          · simp [K₂, S, hτs]
        rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
          integral_smul_const]
      rw [mul_comm, mul_smul, haux, hshift, add_smul, one_smul, ← hslice]
    have htransform_eq : (∫ s in Ioo 0 t, riemannLiouvilleExpTransform a γ g₀ s) =
        ∫ s, (Real.exp (a * s) • g₀ s + ∫ τ, K₂ (s, τ) ∂μ) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hslice : (∫ τ, K₂ (s, τ) ∂μ) = a • ∫ τ in Ioo 0 s,
          riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g₀ τ) := by
        have h1 : (∫ τ, K₂ (s, τ) ∂μ) = ∫ τ, (Ioo 0 s).indicator (fun τ ↦
            a • (riemannLiouvilleExpKernel a γ (s - τ) • (Real.exp (a * τ) • g₀ τ))) τ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          by_cases hτs : τ < s
          · have hmem : τ ∈ Ioo 0 s := ⟨hτ.1, hτs⟩
            simp [K₂, S, hτs, indicator_of_mem hmem]
          · simp [K₂, S, hτs]
        rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
          integral_smul]
      rw [riemannLiouvilleExpTransform_apply, hslice]
    have hfub1 : (∫ s, (∫ τ, K₁ (s, τ) ∂μ) ∂μ) = ∫ τ, (∫ s, K₁ (s, τ) ∂μ) ∂μ := by
      rw [← integral_prod K₁ hK₁_int, integral_prod_symm K₁ hK₁_int]
    have hfub2 : (∫ τ, (∫ s, K₂ (s, τ) ∂μ) ∂μ) = ∫ s, (∫ τ, K₂ (s, τ) ∂μ) ∂μ := by
      rw [← integral_prod_symm K₂ hK₂_int, integral_prod K₂ hK₂_int]
    rw [hlhs, hfub1, hmid, integral_congr_ae hsplit, integral_add hexp_int hk2_left_int,
      hfub2, ← integral_add hexp_int hk2_right_int, ← htransform_eq]

/-- **Almost-everywhere exponential commutation for the left-sided Riemann–Liouville integral**:
for $0 < \gamma < 1$, $a \in \mathbb{R}$, $T > 0$, and $g \in L^1((0, T); X)$,
$e^{at} (I_{0^+}^\gamma g)(t) = I_{0^+}^\gamma (\mathcal{T}_{a,\gamma} g)(t)$ for almost every
$t \in (0, T)$. -/
theorem exp_smul_riemannLiouvilleIntegral_ae_eq [CompleteSpace X] {a γ T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) {g : ℝ → X}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    (fun t ↦ Real.exp (a * t) • riemannLiouvilleIntegral γ 0 g t) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral γ 0 (riemannLiouvilleExpTransform a γ g) := by
  have hf1 : IntegrableOn (fun t ↦ Real.exp (a * t) • riemannLiouvilleIntegral γ 0 g t)
      (Ioo 0 T) volume :=
    integrableOn_exp_smul_Ioo (integrableOn_rlIntegral_Ioo hγ0 hg)
  have hTg : IntegrableOn (riemannLiouvilleExpTransform a γ g) (Ioo 0 T) volume :=
    integrableOn_riemannLiouvilleExpTransform hγ0 hγ1 hT hg
  have hf2 : IntegrableOn (riemannLiouvilleIntegral γ 0 (riemannLiouvilleExpTransform a γ g))
      (Ioo 0 T) volume :=
    integrableOn_rlIntegral_Ioo hγ0 hTg
  refine riemannLiouvilleIntegral_ae_injOn (sub_pos.mpr hγ1) (sub_lt_self 1 hγ0) hf1 hf2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [riemannLiouvilleIntegral_one_sub_exp_smul_riemannLiouvilleIntegral hγ0 hγ1 hT hg
      (Ioo_subset_Icc_self ht),
    riemannLiouvilleIntegral_one_sub_riemannLiouvilleIntegral hγ0 hγ1 hTg (Ioo_subset_Icc_self ht)]

end Commutation

end PaperLib.MeasureTheory
