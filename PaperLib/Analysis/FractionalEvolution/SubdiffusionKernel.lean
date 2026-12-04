module

public import PaperLib.Analysis.FractionalEvolution.RightCaputo
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal

/-!
# Subdiffusion Mittag-Leffler Kernels, Pollard Complete Monotonicity, and Weak Caputo ODEs

Develops Pollard's complete monotonicity and Stieltjes–Laplace theory for subdiffusion
Mittag-Leffler kernels, exact Riemann–Liouville fractional integral laws and rational decay bounds,
and $L^2$ well-posedness and weak Caputo uniqueness of the scalar subdiffusion ODE. Temporal
continuity upgrades and the sharp $\gamma = 1 / 2$ regularity dichotomy live in
`PaperLib.Analysis.FractionalEvolution.SubdiffusionRegularity`.

## Main declarations

- `FractionalEvolution.isCompleteBernsteinFunction_rpow`: $s \mapsto s^\alpha$ is a complete
  Bernstein function on $[0, \infty)$ for $0 \le \alpha \le 1$.
- `FractionalEvolution.subdiffusionHomKernel`, `FractionalEvolution.subdiffusionSourceKernel`,
  `FractionalEvolution.scalarSubdiffusionSol`: homogeneous kernel
  $\mathcal{E}_{\gamma, \lambda}(t) = E_\gamma(-\lambda t^\gamma)$, source kernel
  $\mathcal{K}_{\gamma, \lambda}(t)$, and scalar Duhamel solution $\mathcal{S}_{\gamma, \lambda}$.
- `FractionalEvolution.isCompletelyMonotoneOnIoi_subdiffusionHomKernel`,
  `FractionalEvolution.subdiffusionHomKernel_pos`,
  `FractionalEvolution.subdiffusionHomKernel_le_inv_one_add`,
  `FractionalEvolution.mul_integral_subdiffusionHomKernel_sq_le`: Pollard complete monotonicity,
  strict positivity, rational decay, and uniform $\lambda$-weighted $L^2$ energy bound.
- `FractionalEvolution.subdiffusionSourceKernel_nonneg`,
  `FractionalEvolution.subdiffusionSourceKernel_le_rpow_div_gamma`,
  `FractionalEvolution.integral_mul_subdiffusionSourceKernel`,
  `FractionalEvolution.integral_subdiffusionSourceKernel_le`: source kernel positivity, singular
  power upper bound, exact $L^1(0, T)$ mass identity, and $\lambda^{-1}$ bound.
- `FractionalEvolution.memLp_scalarSubdiffusionSol`,
  `FractionalEvolution.mul_integral_scalarSubdiffusionSol_sq_le`,
  `FractionalEvolution.riemannLiouvilleIntegral_scalarSubdiffusionSol_sub`,
  `FractionalEvolution.ae_eq_zero_of_weakCaputo_homogeneous`: $L^2$ well-posedness, energy
  bound, weak Caputo Volterra identity, and uniqueness.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace FractionalEvolution

/-! ### Complete Bernstein Fractional Powers and Subdiffusion Kernel Definitions -/

/-- For every $\alpha \in [0, 1]$, the fractional power $s \mapsto s^\alpha$ is a complete
Bernstein function on $[0, \infty)$. -/
theorem isCompleteBernsteinFunction_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ s ^ α) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simpa [Real.rpow_zero] using TauCeti.isCompleteBernsteinFunction_const zero_le_one
  · rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
    refine ⟨(continuous_id.rpow_const fun _ ↦ Or.inr hα0).continuousWithinAt,
      fun t ht ↦ Real.rpow_nonneg ht.le α, fun z : ℂ ↦ z ^ (α : ℂ),
      analyticOnNhd_id.cpow analyticOnNhd_const fun _ hz ↦ hz,
      fun t ht ↦ (Complex.ofReal_cpow ht.le α).symm, fun z hz ↦ ?_⟩
    have hz_im : 0 < z.im := hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_im
    have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz_im.le
    have harg_pi : z.arg ≤ Real.pi := Complex.arg_le_pi z
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_im]
    have him_eq : (Complex.log z * (α : ℂ)).im = z.arg * α := by
      simp [Complex.mul_im, Complex.log_im]
    rw [him_eq]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith))

/-- Homogeneous subdiffusion Mittag-Leffler kernel
$\mathcal{E}_{\gamma, \lambda}(t) = E_\gamma(-\lambda t^\gamma)$. -/
noncomputable def subdiffusionHomKernel (γ lam t : ℝ) : ℝ :=
  Real.mittagLeffler γ 1 (-lam * t ^ γ)

/-- Definitional unfolding of `FractionalEvolution.subdiffusionHomKernel`. -/
lemma subdiffusionHomKernel_def (γ lam t : ℝ) :
    subdiffusionHomKernel γ lam t = Real.mittagLeffler γ 1 (-lam * t ^ γ) := rfl

/-- Pointwise evaluation of `FractionalEvolution.subdiffusionHomKernel`. -/
@[simp, grind =] theorem subdiffusionHomKernel_apply (γ lam t : ℝ) :
    subdiffusionHomKernel γ lam t = Real.mittagLeffler γ 1 (-lam * t ^ γ) := rfl

/-- Source subdiffusion Mittag-Leffler kernel
$\mathcal{K}_{\gamma, \lambda}(t) = \mathbf{1}_{(0, \infty)}(t) t^{\gamma - 1}
E_{\gamma, \gamma}(-\lambda t^\gamma)$. -/
noncomputable def subdiffusionSourceKernel (γ lam t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * t ^ γ)

/-- Definitional unfolding of `FractionalEvolution.subdiffusionSourceKernel`. -/
lemma subdiffusionSourceKernel_def (γ lam t : ℝ) :
    subdiffusionSourceKernel γ lam t =
      if t ≤ 0 then 0 else t ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * t ^ γ) := rfl

/-- On $(-\infty, 0]$, `subdiffusionSourceKernel` vanishes. -/
@[grind =] theorem subdiffusionSourceKernel_of_nonpos {γ lam t : ℝ} (ht : t ≤ 0) :
    subdiffusionSourceKernel γ lam t = 0 := by simp [subdiffusionSourceKernel_def, ht]

/-- At $t = 0$, `subdiffusionSourceKernel γ lam 0 = 0`. -/
@[simp] theorem subdiffusionSourceKernel_zero (γ lam : ℝ) :
    subdiffusionSourceKernel γ lam 0 = 0 := subdiffusionSourceKernel_of_nonpos le_rfl

/-- On $(0, \infty)$, `subdiffusionSourceKernel γ lam t =
t ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * t ^ γ)`. -/
@[grind =] theorem subdiffusionSourceKernel_of_pos {γ lam t : ℝ} (ht : 0 < t) :
    subdiffusionSourceKernel γ lam t =
      t ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * t ^ γ) := by
  rw [subdiffusionSourceKernel_def, ite_eq_right_iff]; intro h; linarith

/-- Scalar subdiffusion Duhamel solution
$\mathcal{S}_{\gamma, \lambda}(w_0, f)(t) = w_0 \mathcal{E}_{\gamma, \lambda}(t) +
\int_{(0, t)} \mathcal{K}_{\gamma, \lambda}(t - s) f(s)\,\mathrm{d}s$. -/
noncomputable def scalarSubdiffusionSol (γ lam w₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  w₀ * subdiffusionHomKernel γ lam t +
    ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s

/-- Definitional unfolding of `FractionalEvolution.scalarSubdiffusionSol`. -/
lemma scalarSubdiffusionSol_def (γ lam w₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    scalarSubdiffusionSol γ lam w₀ f t = w₀ * subdiffusionHomKernel γ lam t +
      ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s := rfl

/-- Pointwise evaluation of `FractionalEvolution.scalarSubdiffusionSol`. -/
@[simp, grind =] theorem scalarSubdiffusionSol_apply (γ lam w₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    scalarSubdiffusionSol γ lam w₀ f t = w₀ * subdiffusionHomKernel γ lam t +
      ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s := rfl

/-- At $t = 0$ (for $\gamma > 0$), `subdiffusionHomKernel γ lam 0 = 1`. -/
theorem subdiffusionHomKernel_zero {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    subdiffusionHomKernel γ lam 0 = 1 := by
  simp [Real.zero_rpow hγ.ne']

/-- Initial condition at $t = 0$: `scalarSubdiffusionSol γ lam w₀ f 0 = w₀` for $\gamma > 0$. -/
theorem scalarSubdiffusionSol_zero {γ : ℝ} (hγ : 0 < γ) (lam w₀ : ℝ) (f : ℝ → ℝ) :
    scalarSubdiffusionSol γ lam w₀ f 0 = w₀ := by
  rw [scalarSubdiffusionSol_apply, subdiffusionHomKernel_zero hγ]
  simp

/-- Continuity of `subdiffusionHomKernel γ lam` on `ℝ` for $\gamma > 0$. -/
theorem continuous_subdiffusionHomKernel {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    Continuous (subdiffusionHomKernel γ lam) :=
  (Real.contDiff_mittagLeffler hγ 1).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le))

/-- Continuity of `subdiffusionSourceKernel γ lam` on `Ioi 0` for $\gamma > 0$. -/
theorem continuousOn_subdiffusionSourceKernel_Ioi {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    ContinuousOn (subdiffusionSourceKernel γ lam) (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun t ht ↦ subdiffusionSourceKernel_of_pos ht
  exact (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul
    ((Real.contDiff_mittagLeffler hγ γ).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (ne_of_gt ht))))

/-- Measurability of `subdiffusionSourceKernel γ lam` for $\gamma > 0$. -/
theorem measurable_subdiffusionSourceKernel {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    Measurable (subdiffusionSourceKernel γ lam) := by
  unfold subdiffusionSourceKernel
  exact Measurable.ite measurableSet_Iic measurable_const
    ((measurable_id.pow_const _).mul ((Real.contDiff_mittagLeffler hγ γ).continuous.measurable.comp
      (measurable_const.mul (measurable_id.pow_const _))))

/-! ### Termwise Riemann–Liouville Fractional Integral of Mittag-Leffler Kernels -/

/-- **Riemann–Liouville fractional integral of weighted Mittag-Leffler functions**: for
$\alpha, \beta, \gamma > 0$, $w \in \mathbb{R}$, and $t > 0$,
$(I_{0^+}^\alpha (s \mapsto s^{\beta - 1} E_{\gamma, \beta}(w s^\gamma)))(t) =
t^{\alpha + \beta - 1} E_{\gamma, \alpha + \beta}(w t^\gamma)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleIntegral α 0 (fun s ↦ s ^ (β - 1) * Real.mittagLeffler γ β (w * s ^ γ)) t =
      t ^ (α + β - 1) * Real.mittagLeffler γ (α + β) (w * t ^ γ) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F : ℕ → ℝ → ℝ := fun k s ↦ (w ^ k / Real.Gamma (γ * k + β)) *
    (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (γ * k + β - 1))
  have hpoint : ∀ s ∈ Ioo 0 t,
      ((t - s) ^ (α - 1) / Real.Gamma α) •
        (s ^ (β - 1) * Real.mittagLeffler γ β (w * s ^ γ)) = ∑' k : ℕ, F k s := by
    intro s hs
    rw [smul_eq_mul, ← mul_assoc, ← (Real.hasSum_mittagLeffler hγ β (w * s ^ γ)).tsum_eq,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [sub_zero, mul_pow, ← Real.rpow_natCast (s ^ γ) k, ← Real.rpow_mul hs.1.le,
      show (t - s) ^ (α - 1) / Real.Gamma α * s ^ (β - 1) *
          (w ^ k * s ^ (γ * (k : ℝ)) / Real.Gamma (γ * k + β)) =
        (w ^ k / Real.Gamma (γ * k + β)) *
          ((t - s) ^ (α - 1) / Real.Gamma α * (s ^ (β - 1) * s ^ (γ * k))) by ring,
      ← Real.rpow_add hs.1, add_comm (β - 1), add_sub_assoc]
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have hβk : -1 < γ * (k : ℝ) + β - 1 := by
      linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)]
    have hrl := riemannLiouvilleIntegral_sub_rpow hα hβk ht
    have hbase : Integrable (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) *
        (s - 0) ^ (γ * (k : ℝ) + β - 1)) μ := by
      by_contra hni
      rw [riemannLiouvilleIntegral_def] at hrl
      have hrl_zero : riemannLiouvilleIntegral α 0 (fun s ↦ (s - 0) ^ (γ * (k : ℝ) + β - 1)) t =
          0 := by
        rw [riemannLiouvilleIntegral_def]
        exact integral_undef (by simpa [smul_eq_mul] using hni)
      have hpos : 0 < Real.Gamma (γ * (k : ℝ) + β - 1 + 1) /
          Real.Gamma (α + (γ * (k : ℝ) + β - 1) + 1) *
          (t - 0) ^ (α + (γ * (k : ℝ) + β - 1)) := by
        refine mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
          (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos (by linarith) _)
      linarith [hrl.symm.trans hrl_zero]
    exact hbase.const_mul (w ^ k / Real.Gamma (γ * k + β))
  have hF_val : ∀ k : ℕ, ∫ s, F k s ∂μ =
      t ^ (α + β - 1) * ((w * t ^ γ) ^ k / Real.Gamma (γ * k + (α + β))) := fun k ↦ by
    have hGk : 0 < Real.Gamma (γ * k + β) :=
      Real.Gamma_pos_of_pos (by linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)])
    have hGk' : 0 < Real.Gamma (γ * k + (α + β)) :=
      Real.Gamma_pos_of_pos (by linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)])
    have hβk : -1 < γ * (k : ℝ) + β - 1 := by
      linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)]
    have hrl := riemannLiouvilleIntegral_sub_rpow hα hβk ht
    simp only [riemannLiouvilleIntegral_def, smul_eq_mul] at hrl
    dsimp only [F]
    rw [integral_const_mul, hrl, sub_zero, show γ * (k : ℝ) + β - 1 + 1 = γ * k + β by ring,
      show α + (γ * (k : ℝ) + β - 1) + 1 = γ * k + (α + β) by ring,
      show α + (γ * (k : ℝ) + β - 1) = (α + β - 1) + γ * k by ring,
      Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast, mul_pow]
    field_simp [hGk.ne', hGk'.ne']
  have hF_norm : ∀ k : ℕ, ∫ s, ‖F k s‖ ∂μ =
      t ^ (α + β - 1) * ((|w| * t ^ γ) ^ k / Real.Gamma (γ * k + (α + β))) := fun k ↦ by
    have hGk : 0 < Real.Gamma (γ * k + β) :=
      Real.Gamma_pos_of_pos (by linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)])
    have hGk' : 0 < Real.Gamma (γ * k + (α + β)) :=
      Real.Gamma_pos_of_pos (by linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)])
    have hβk : -1 < γ * (k : ℝ) + β - 1 := by
      linarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) k)]
    have hrl := riemannLiouvilleIntegral_sub_rpow hα hβk ht
    simp only [riemannLiouvilleIntegral_def, smul_eq_mul] at hrl
    have hcongr : ∫ s, ‖F k s‖ ∂μ = (|w| ^ k / Real.Gamma (γ * k + β)) *
        ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (γ * k + β - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have h1 : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGα.le
      have h2 : 0 ≤ (s - 0) ^ (γ * (k : ℝ) + β - 1) :=
        Real.rpow_nonneg (sub_pos.mpr hs.1).le _
      simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hGk,
        abs_of_nonneg h1, abs_of_nonneg h2]
    rw [hcongr, hrl, sub_zero, show γ * (k : ℝ) + β - 1 + 1 = γ * k + β by ring,
      show α + (γ * (k : ℝ) + β - 1) + 1 = γ * k + (α + β) by ring,
      show α + (γ * (k : ℝ) + β - 1) = (α + β - 1) + γ * k by ring,
      Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast, mul_pow]
    field_simp [hGk.ne', hGk'.ne']
  have hsum_norm : Summable fun k ↦ ∫ s, ‖F k s‖ ∂μ := by
    simp_rw [hF_norm]
    exact (Real.hasSum_mittagLeffler hγ (α + β) (|w| * t ^ γ)).summable.mul_left _
  rw [riemannLiouvilleIntegral_def, setIntegral_congr_fun measurableSet_Ioo hpoint,
    ← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  simp_rw [hF_val]
  rw [tsum_mul_left, (Real.hasSum_mittagLeffler hγ (α + β) (w * t ^ γ)).tsum_eq]

/-- Three-term Mittag-Leffler index-shift identity: for $\gamma > 0$ and $\beta, z \in \mathbb{R}$,
$z E_{\gamma, \gamma + \beta}(z) = E_{\gamma, \beta}(z) - (\Gamma(\beta))⁻¹$. -/
theorem mul_mittagLeffler_add_self {γ : ℝ} (hγ : 0 < γ) (β z : ℝ) :
    z * Real.mittagLeffler γ (γ + β) z = Real.mittagLeffler γ β z - (Real.Gamma β)⁻¹ := by
  have hs1 := Real.hasSum_mittagLeffler hγ (γ + β) z
  have hs2 := Real.hasSum_mittagLeffler hγ β z
  rw [← hs1.tsum_eq, ← hs2.tsum_eq, ← tsum_mul_left, hs2.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_div]
  have hcongr : (∑' k : ℕ, z * (z ^ k / Real.Gamma (γ * k + (γ + β)))) =
      ∑' k : ℕ, z ^ (k + 1) / Real.Gamma (γ * ↑(k + 1) + β) :=
    tsum_congr fun k ↦ by push_cast; rw [pow_succ']; ring_nf
  rw [hcongr]; ring

/-! ### Pollard Complete Monotonicity, Positivity, and Kernel Estimates -/

private lemma laplace_subdiffusionHomKernel_of_lt {γ lam s : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam) (hs : 0 < s) (hlt : lam < s ^ γ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t) =
        (s + lam * s ^ (1 - γ))⁻¹ := by
  have hw : |-lam| < s ^ γ := by rwa [abs_neg, abs_of_nonneg hlam]
  have hi := Real.integrableOn_exp_neg_mul_mittagLefflerOne hγ hs hw
  have hv := Real.integral_exp_neg_mul_mittagLefflerOne hγ hs hw
  have hcongr : (fun t : ℝ ↦ Real.exp (-s * t) * Real.mittagLefflerOne γ (-lam * t ^ γ)) =
      fun t : ℝ ↦ Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t := by
    ext t; simp [Real.mittagLefflerOne_def, subdiffusionHomKernel_apply, neg_mul]
  rw [hcongr] at hi hv
  refine ⟨hi, hv.trans ?_⟩
  have hsγ : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
  have hs1 : s ^ (γ - 1) * s ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add hs, show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero]
  have hpow : s ^ (γ - 1) * (s + lam * s ^ (1 - γ)) = s ^ γ + lam := by
    rw [mul_add, ← mul_assoc, mul_comm (s ^ (γ - 1)) lam, mul_assoc, hs1, mul_one]
    nth_rw 2 [← Real.rpow_one s]
    rw [← Real.rpow_add hs, show γ - 1 + 1 = γ by ring]
  have hden : 0 < s + lam * s ^ (1 - γ) :=
    add_pos_of_pos_of_nonneg hs (mul_nonneg hlam (Real.rpow_nonneg hs.le _))
  rw [sub_neg_eq_add]
  field_simp [hden.ne', (by positivity : 0 < s ^ γ + lam).ne']
  exact hpow

private theorem pollard_subdiffusionHomKernel_core {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) :
    TauCeti.IsCompletelyMonotoneOnIoi (subdiffusionHomKernel γ lam) ∧
      ∀ s : ℝ, 0 < s →
        IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t) (Ioi 0) ∧
        (∫ t in Ioi 0, Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t) =
          (s + lam * s ^ (1 - γ))⁻¹ := by
  have hcbf : TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ s + lam * s ^ (1 - γ)) :=
    TauCeti.isCompleteBernsteinFunction_id.add
      ((isCompleteBernsteinFunction_rpow (by linarith) (by linarith)).smul hlam)
  have hst : TauCeti.IsStieltjesFunction (fun s : ℝ ↦ (s + lam * s ^ (1 - γ))⁻¹) :=
    hcbf.isStieltjesFunction_inv
  obtain ⟨b, g, hg_cm, hg_int, hg_lap⟩ :=
    TauCeti.isStieltjesFunction_iff_exists_isCompletelyMonotoneOnIoi.mp hst
  have hb0 : (b : ℝ) = 0 := by
    by_contra hb_ne
    have hb_pos : 0 < (b : ℝ) := lt_of_le_of_ne b.coe_nonneg (Ne.symm hb_ne)
    let s₁ : ℝ := 2 / (b : ℝ)
    have hs₁ : 0 < s₁ := by positivity
    have hnn_int : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(s₁ * t)) * g t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.exp_pos _).le (hg_cm.nonneg ht)
    have hpsi_ge : s₁ ≤ s₁ + lam * s₁ ^ (1 - γ) :=
      le_add_of_nonneg_right (mul_nonneg hlam (Real.rpow_nonneg hs₁.le _))
    have hle : (b : ℝ) ≤ s₁⁻¹ := calc
      (b : ℝ) ≤ (b : ℝ) + ∫ t in Ioi (0 : ℝ), Real.exp (-(s₁ * t)) * g t :=
        le_add_of_nonneg_right hnn_int
      _ = (s₁ + lam * s₁ ^ (1 - γ))⁻¹ := (hg_lap s₁ hs₁).symm
      _ ≤ s₁⁻¹ := inv_anti₀ hs₁ hpsi_ge
    have hs₁_inv : s₁⁻¹ = (b : ℝ) / 2 := by simp [s₁]
    linarith
  let s₀ : ℝ := (lam + 1) ^ (1 / γ)
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos (by linarith) _
  have hs₀_pow : s₀ ^ γ = lam + 1 := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ lam + 1), one_div_mul_cancel hγ0.ne', Real.rpow_one]
  have heq_on : EqOn g (subdiffusionHomKernel γ lam) (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn hg_cm.contDiffOn.continuousOn
      (continuous_subdiffusionHomKernel hγ0 lam).continuousOn (hg_int s₀ hs₀)
      (laplace_subdiffusionHomKernel_of_lt hγ0 hlam hs₀ (by linarith [hs₀_pow])).1 ?_
    intro s hs
    have hs_pos : 0 < s := hs₀.trans_le hs
    have hlt : lam < s ^ γ := calc
      lam < lam + 1 := by linarith
      _ = s₀ ^ γ := hs₀_pow.symm
      _ ≤ s ^ γ := Real.rpow_le_rpow hs₀.le hs hγ0.le
    have hl1 := hg_lap s hs_pos
    rw [hb0, zero_add] at hl1
    rw [← hl1, (laplace_subdiffusionHomKernel_of_lt hγ0 hlam hs_pos hlt).2]
  refine ⟨hg_cm.congr heq_on.symm, fun s hs ↦ ⟨?_, ?_⟩⟩
  · exact (hg_int s hs).congr_fun (fun t ht ↦ by dsimp only; rw [heq_on ht]) measurableSet_Ioi
  · have hl := hg_lap s hs
    rw [hb0, zero_add] at hl
    exact (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← heq_on ht]).trans hl.symm

/-- **Pollard complete monotonicity of `subdiffusionHomKernel`**: for $0 < \gamma < 1$ and
$\lambda \ge 0$, $t \mapsto E_\gamma(-\lambda t^\gamma)$ is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_subdiffusionHomKernel {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) :
    TauCeti.IsCompletelyMonotoneOnIoi (subdiffusionHomKernel γ lam) :=
  (pollard_subdiffusionHomKernel_core hγ0 hγ1 hlam).1

/-- `subdiffusionHomKernel γ lam` is continuous on $[0, \infty)$ and completely monotone on
$(0, \infty)$ for $0 < \gamma < 1$ and $\lambda \ge 0$. -/
theorem isContinuousCompletelyMonotoneOnIoi_subdiffusionHomKernel {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (subdiffusionHomKernel γ lam) :=
  TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr
    ⟨(continuous_subdiffusionHomKernel hγ0 lam).continuousOn,
      isCompletelyMonotoneOnIoi_subdiffusionHomKernel hγ0 hγ1 hlam⟩

/-- Laplace-transform integrability of `subdiffusionHomKernel γ lam` at every $s > 0$. -/
theorem integrableOn_exp_neg_mul_subdiffusionHomKernel {γ lam s : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t) (Ioi 0) :=
  ((pollard_subdiffusionHomKernel_core hγ0 hγ1 hlam).2 s hs).1

/-- Exact Laplace transform of `subdiffusionHomKernel γ lam` at every $s > 0$. -/
theorem integral_exp_neg_mul_subdiffusionHomKernel {γ lam s : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hs : 0 < s) :
    (∫ t in Ioi 0, Real.exp (-(s * t)) * subdiffusionHomKernel γ lam t) =
      (s + lam * s ^ (1 - γ))⁻¹ :=
  ((pollard_subdiffusionHomKernel_core hγ0 hγ1 hlam).2 s hs).2

/-- `subdiffusionHomKernel γ lam` is nonincreasing on $[0, \infty)$ for $0 < \gamma < 1$ and
$\lambda \ge 0$. -/
theorem antitoneOn_subdiffusionHomKernel {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) :
    AntitoneOn (subdiffusionHomKernel γ lam) (Ici 0) :=
  (isContinuousCompletelyMonotoneOnIoi_subdiffusionHomKernel hγ0 hγ1 hlam).antitoneOn

/-- Nonnegativity of `subdiffusionHomKernel γ lam` on $[0, \infty)$. -/
theorem subdiffusionHomKernel_nonneg {γ lam t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    0 ≤ subdiffusionHomKernel γ lam t :=
  (isContinuousCompletelyMonotoneOnIoi_subdiffusionHomKernel hγ0 hγ1 hlam).nonneg ht

/-- Upper bound `subdiffusionHomKernel γ lam t ≤ 1` on $[0, \infty)$. -/
theorem subdiffusionHomKernel_le_one {γ lam t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    subdiffusionHomKernel γ lam t ≤ 1 := by
  have h :=
    (isContinuousCompletelyMonotoneOnIoi_subdiffusionHomKernel hγ0 hγ1 hlam).le_apply_zero ht
  rwa [subdiffusionHomKernel_zero hγ0] at h

/-- **Strict positivity** `0 < subdiffusionHomKernel γ lam t` for all $t \ge 0$, $0 < \gamma < 1$,
and $\lambda \ge 0$. -/
theorem subdiffusionHomKernel_pos {γ lam t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    0 < subdiffusionHomKernel γ lam t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hγ0.ne']
  · refine lt_of_le_of_ne (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam ht) ?_
    intro hzero
    have hzero' : subdiffusionHomKernel γ lam t = 0 := hzero.symm
    have h1γ : 0 < 1 - γ := by linarith
    let δ : ℝ := (4 * (t + 1) * (lam + 1))⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    let s : ℝ := δ ^ (1 / (1 - γ))
    have hs : 0 < s := Real.rpow_pos_of_pos hδ_pos _
    have hs_pow : s ^ (1 - γ) = δ := by
      rw [← Real.rpow_mul hδ_pos.le, one_div_mul_cancel h1γ.ne', Real.rpow_one]
    have hs_le_δ : s ≤ δ := by
      have hge1 : 1 ≤ 1 / (1 - γ) := (one_le_div h1γ).mpr (by linarith)
      simpa only [s, one_div, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hge1
    have hlap := integral_exp_neg_mul_subdiffusionHomKernel hγ0 hγ1 hlam hs
    have hint := integrableOn_exp_neg_mul_subdiffusionHomKernel hγ0 hγ1 hlam hs
    have hsplit : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht).symm
    have hvanish : ∫ u in Ioi t, Real.exp (-(s * u)) * subdiffusionHomKernel γ lam u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hle0 : subdiffusionHomKernel γ lam u ≤ 0 :=
        hzero' ▸ antitoneOn_subdiffusionHomKernel hγ0 hγ1 hlam ht (ht.trans hu.le) hu.le
      have hge0 := subdiffusionHomKernel_nonneg hγ0 hγ1 hlam (ht.trans hu.le)
      exact mul_eq_zero_of_right _ (le_antisymm hle0 hge0)
    have hle_t : (s + lam * s ^ (1 - γ))⁻¹ ≤ t := by
      rw [← hlap, hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht)), hvanish, add_zero]
      calc ∫ u in Ioc 0 t, Real.exp (-(s * u)) * subdiffusionHomKernel γ lam u
          ≤ ∫ u in Ioc 0 t, (1 : ℝ) := by
            refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
              ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              measurableSet_Ioc fun u hu ↦ ?_
            have hexp1 : Real.exp (-(s * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
            exact (mul_le_of_le_one_left (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam hu.1.le)
              hexp1).trans (subdiffusionHomKernel_le_one hγ0 hγ1 hlam hu.1.le)
        _ = t := by simp [max_eq_left ht]
    have hden_le : s + lam * s ^ (1 - γ) ≤ (4 * (t + 1))⁻¹ := by
      calc s + lam * s ^ (1 - γ) ≤ δ * (lam + 1) := by rw [hs_pow]; nlinarith
        _ = (4 * (t + 1))⁻¹ := by simp [δ]; field_simp [(by positivity : 0 < lam + 1).ne']
    have hpos_den : 0 < s + lam * s ^ (1 - γ) :=
      add_pos_of_pos_of_nonneg hs (mul_nonneg hlam (Real.rpow_nonneg hs.le _))
    have hge_4t : 4 * (t + 1) ≤ (s + lam * s ^ (1 - γ))⁻¹ := by
      simpa using inv_anti₀ hpos_den hden_le
    linarith

/-- Derivative of `subdiffusionHomKernel γ lam` on $(0, \infty)$:
$\frac{\mathrm{d}}{\mathrm{d}t} \mathcal{E}_{\gamma, \lambda}(t) =
-\lambda \mathcal{K}_{\gamma, \lambda}(t)$. -/
theorem hasDerivAt_subdiffusionHomKernel {γ lam t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    HasDerivAt (subdiffusionHomKernel γ lam) (-lam * subdiffusionSourceKernel γ lam t) t := by
  have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hγ (-lam) ht
  refine hd.congr_deriv ?_
  rw [subdiffusionSourceKernel_of_pos ht]; ring

/-- Pointwise `deriv` formula for `subdiffusionHomKernel γ lam` on $(0, \infty)$. -/
theorem deriv_subdiffusionHomKernel {γ lam t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    deriv (subdiffusionHomKernel γ lam) t = -lam * subdiffusionSourceKernel γ lam t :=
  (hasDerivAt_subdiffusionHomKernel hγ ht).deriv

/-- Nonnegativity of $E_{\gamma, \gamma}(-z)$ for $0 < \gamma < 1$ and $z \ge 0$. -/
theorem mittagLeffler_same_nonneg_of_nonpos {γ z : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hz : z ≤ 0) :
    0 ≤ Real.mittagLeffler γ γ z := by
  rcases eq_or_lt_of_le hz with rfl | hz_neg
  · rw [Real.mittagLeffler_zero]; exact (inv_pos.mpr (Real.Gamma_pos_of_pos hγ0)).le
  · have hlam : 0 < -z := neg_pos.mpr hz_neg
    have hd_nonpos :=
      (isCompletelyMonotoneOnIoi_subdiffusionHomKernel hγ0 hγ1 hlam.le).deriv_nonpos one_pos
    rw [deriv_subdiffusionHomKernel hγ0 one_pos, subdiffusionSourceKernel_of_pos one_pos,
      Real.one_rpow, Real.one_rpow, mul_one, one_mul, neg_neg] at hd_nonpos
    exact nonneg_of_mul_nonneg_right (by linarith) hlam

/-- Nonnegativity of `subdiffusionSourceKernel γ lam t` for all $t \in \mathbb{R}$,
$0 < \gamma < 1$, and $\lambda \ge 0$. -/
theorem subdiffusionSourceKernel_nonneg {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (t : ℝ) :
    0 ≤ subdiffusionSourceKernel γ lam t := by
  by_cases ht : t ≤ 0
  · simp [subdiffusionSourceKernel_of_nonpos ht]
  · push Not at ht
    rw [subdiffusionSourceKernel_of_pos ht]
    exact mul_nonneg (Real.rpow_nonneg ht.le _)
      (mittagLeffler_same_nonneg_of_nonpos hγ0 hγ1
        (by nlinarith [Real.rpow_pos_of_pos ht γ]))

/-- Exact fractional integral identity
$(I_{0^+}^{1 - \gamma} \mathcal{K}_{\gamma, \lambda})(t) = \mathcal{E}_{\gamma, \lambda}(t)$
for $0 < \gamma < 1$, $\lambda \in \mathbb{R}$, and $t > 0$. -/
theorem riemannLiouvilleIntegral_subdiffusionSourceKernel {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleIntegral (1 - γ) 0 (subdiffusionSourceKernel γ lam) t =
      subdiffusionHomKernel γ lam t := by
  have hcongr : riemannLiouvilleIntegral (1 - γ) 0 (subdiffusionSourceKernel γ lam) t =
      riemannLiouvilleIntegral (1 - γ) 0
        (fun s ↦ s ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * s ^ γ)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ subdiffusionSourceKernel_of_pos hs.1
  rw [hcongr, riemannLiouvilleIntegral_rpow_mul_mittagLeffler (by linarith) hγ0 hγ0 (-lam) ht,
    sub_add_cancel, sub_self, Real.rpow_zero, one_mul, subdiffusionHomKernel_apply]

/-- Upper bound $E_{\gamma, \gamma}(-z) \le (\Gamma(\gamma))^{-1}$ for $0 < \gamma < 1$ and
$z \le 0$. -/
theorem mittagLeffler_same_le_inv_gamma_of_nonpos {γ z : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hz : z ≤ 0) :
    Real.mittagLeffler γ γ z ≤ (Real.Gamma γ)⁻¹ := by
  rcases eq_or_lt_of_le hz with rfl | hz_neg
  · rw [Real.mittagLeffler_zero]
  · let lam : ℝ := -z
    have hlam : 0 < lam := neg_pos.mpr hz_neg
    have hnn : 0 ≤ riemannLiouvilleIntegral γ 0 (subdiffusionSourceKernel γ lam) 1 :=
      riemannLiouvilleIntegral_nonneg hγ0 fun s _ ↦
        subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le s
    have hval : riemannLiouvilleIntegral γ 0 (subdiffusionSourceKernel γ lam) 1 =
        Real.mittagLeffler γ (γ + γ) (-lam) := by
      have hc : riemannLiouvilleIntegral γ 0 (subdiffusionSourceKernel γ lam) 1 =
          riemannLiouvilleIntegral γ 0
            (fun s ↦ s ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * s ^ γ)) 1 :=
        riemannLiouvilleIntegral_congr fun s hs ↦ subdiffusionSourceKernel_of_pos hs.1
      rw [hc, riemannLiouvilleIntegral_rpow_mul_mittagLeffler hγ0 hγ0 hγ0 (-lam) one_pos,
        Real.one_rpow, Real.one_rpow, one_mul, mul_one]
    have hshift := mul_mittagLeffler_add_self hγ0 γ z
    have hneg_lam : -lam = z := neg_neg z
    rw [hval, hneg_lam] at hnn
    nlinarith

/-- Singular power upper bound
$\mathcal{K}_{\gamma, \lambda}(t) \le t^{\gamma - 1} / \Gamma(\gamma)$ for $0 < \gamma < 1$,
$\lambda \ge 0$, and $t > 0$. -/
theorem subdiffusionSourceKernel_le_rpow_div_gamma {γ lam t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (ht : 0 < t) :
    subdiffusionSourceKernel γ lam t ≤ t ^ (γ - 1) / Real.Gamma γ := by
  rw [subdiffusionSourceKernel_of_pos ht, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (mittagLeffler_same_le_inv_gamma_of_nonpos hγ0 hγ1
      (by nlinarith [Real.rpow_pos_of_pos ht γ]))
    (Real.rpow_nonneg ht.le _)

/-- Integrability of `subdiffusionSourceKernel γ lam` on `Ioo 0 T` for $0 < \gamma < 1$ and
$\lambda, T \ge 0$. -/
theorem integrableOn_subdiffusionSourceKernel {γ lam T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    IntegrableOn (subdiffusionSourceKernel γ lam) (Ioo 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · have hivl : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (γ - 1) / Real.Gamma γ) (Ioo 0 T) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp hivl).div_const _
    refine hdom.mono' (measurable_subdiffusionSourceKernel hγ0 lam).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam t)]
    exact subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam ht.1

/-- Exact $L^1(0, T)$ mass identity:
$\lambda \int_{(0, T)} \mathcal{K}_{\gamma, \lambda}(t)\,\mathrm{d}t =
1 - \mathcal{E}_{\gamma, \lambda}(T)$ for $0 < \gamma < 1$, $\lambda \ge 0$, and $T \ge 0$. -/
theorem integral_mul_subdiffusionSourceKernel {γ lam T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    lam * (∫ t in Ioo 0 T, subdiffusionSourceKernel γ lam t) =
      1 - subdiffusionHomKernel γ lam T := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [hγ0.ne']
  · have hint : IntegrableOn (fun t ↦ -lam * subdiffusionSourceKernel γ lam t) (Ioo 0 T) :=
      (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam hT).const_mul (-lam)
    have hivl : IntervalIntegrable
        (fun t ↦ -lam * subdiffusionSourceKernel γ lam t) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hint
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (continuous_subdiffusionHomKernel hγ0 lam).continuousOn
      (fun t ht ↦ hasDerivAt_subdiffusionHomKernel hγ0 ht.1) hivl
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
      integral_const_mul, subdiffusionHomKernel_zero hγ0] at hftc
    linarith

/-- Uniform $L^1(0, T)$ bound
$\int_{(0, T)} \mathcal{K}_{\gamma, \lambda}(t)\,\mathrm{d}t \le \lambda^{-1}$ for $0 < \gamma < 1$,
$\lambda > 0$, and $T \ge 0$. -/
theorem integral_subdiffusionSourceKernel_le {γ lam T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 < lam) (hT : 0 ≤ T) :
    (∫ t in Ioo 0 T, subdiffusionSourceKernel γ lam t) ≤ lam⁻¹ := by
  have hmass := integral_mul_subdiffusionSourceKernel hγ0 hγ1 hlam.le hT
  have hpos := subdiffusionHomKernel_pos hγ0 hγ1 hlam.le hT
  rw [← one_div, le_div_iff₀' hlam]
  linarith

/-- Homogeneous weak Caputo Volterra identity: for $0 < \gamma < 1$, $\lambda \in \mathbb{R}$, and
$t \ge 0$,
$(I_{0^+}^{1 - \gamma}(\mathcal{E}_{\gamma, \lambda} - 1))(t) =
-\lambda \int_{(0, t)} \mathcal{E}_{\gamma, \lambda}(s)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_subdiffusionHomKernel_sub_one {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ subdiffusionHomKernel γ lam s - 1) t =
      -lam * ∫ s in Ioo 0 t, subdiffusionHomKernel γ lam s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have h1γ : 0 < 1 - γ := by linarith
    have hlhs : riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ subdiffusionHomKernel γ lam s - 1) t =
        t ^ (1 - γ) * (Real.mittagLeffler γ (2 - γ) (-lam * t ^ γ) -
          (Real.Gamma (2 - γ))⁻¹) := by
      have hsub := riemannLiouvilleIntegral_sub
        (ContinuousOn.riemannLiouvilleIntegrable h1γ
          (continuous_subdiffusionHomKernel hγ0 lam).continuousOn (a := 0) (x := t))
        (ContinuousOn.riemannLiouvilleIntegrable h1γ
          (continuousOn_const (c := (1 : ℝ))) (a := 0) (x := t))
      have hc0 : riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ subdiffusionHomKernel γ lam s - 1) t =
          riemannLiouvilleIntegral (1 - γ) 0 (subdiffusionHomKernel γ lam - fun _ ↦ (1 : ℝ)) t :=
        rfl
      rw [hc0, hsub, riemannLiouvilleIntegral_const h1γ ht (1 : ℝ)]
      have hc : riemannLiouvilleIntegral (1 - γ) 0 (subdiffusionHomKernel γ lam) t =
          riemannLiouvilleIntegral (1 - γ) 0
            (fun s ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler γ 1 (-lam * s ^ γ)) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by simp
      rw [hc, riemannLiouvilleIntegral_rpow_mul_mittagLeffler h1γ one_pos hγ0 (-lam) ht_pos,
        sub_zero, smul_eq_mul, mul_one, show 1 - γ + 1 - 1 = 1 - γ by ring,
        show 1 - γ + 1 = 2 - γ by ring, div_eq_mul_inv, mul_sub]
    have hrhs : ∫ s in Ioo 0 t, subdiffusionHomKernel γ lam s =
        t * Real.mittagLeffler γ 2 (-lam * t ^ γ) := by
      rw [← riemannLiouvilleIntegral_one]
      have hc : riemannLiouvilleIntegral 1 0 (subdiffusionHomKernel γ lam) t =
          riemannLiouvilleIntegral 1 0
            (fun s ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler γ 1 (-lam * s ^ γ)) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by simp
      rw [hc, riemannLiouvilleIntegral_rpow_mul_mittagLeffler one_pos one_pos hγ0 (-lam) ht_pos,
        show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hshift := mul_mittagLeffler_add_self hγ0 (2 - γ) (-lam * t ^ γ)
    rw [show γ + (2 - γ) = 2 by ring] at hshift
    rw [hlhs, hrhs, ← hshift,
      show t ^ (1 - γ) * (-lam * t ^ γ * Real.mittagLeffler γ 2 (-lam * t ^ γ)) =
        -lam * ((t ^ (1 - γ) * t ^ γ) * Real.mittagLeffler γ 2 (-lam * t ^ γ)) by ring,
      ← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]

/-- **Uniform rational decay bound**: for $0 < \gamma < 1$, $\lambda \ge 0$, and $t \ge 0$,
$\mathcal{E}_{\gamma, \lambda}(t) \le \frac{(1 - e^{-1})^{-1}}{1 + \lambda t^\gamma}$. -/
theorem subdiffusionHomKernel_le_inv_one_add {γ lam t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    subdiffusionHomKernel γ lam t ≤ (1 - Real.exp (-1))⁻¹ / (1 + lam * t ^ γ) := by
  have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [subdiffusionHomKernel_zero hγ0, Real.zero_rpow hγ0.ne', mul_zero, add_zero, div_one]
    exact one_le_inv₀ he1 |>.mpr (by linarith [Real.exp_pos (-1)])
  · let s : ℝ := t⁻¹
    have hs : 0 < s := inv_pos.mpr ht_pos
    have hlap := integral_exp_neg_mul_subdiffusionHomKernel hγ0 hγ1 hlam hs
    have hint := integrableOn_exp_neg_mul_subdiffusionHomKernel hγ0 hγ1 hlam hs
    have hexp_int : (∫ u in Ioo 0 t, Real.exp (-(s * u))) = t * (1 - Real.exp (-1)) := by
      have hd : ∀ u : ℝ, HasDerivAt (fun u ↦ -t * Real.exp (-(s * u))) (Real.exp (-(s * u))) u :=
        fun u ↦ by
          have h1 := ((hasDerivAt_id' u).const_mul s).neg.exp.const_mul (-t)
          convert h1 using 1; simp [s]; field_simp [ht_pos.ne']
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable
            0 t)]
      have hst : s * t = 1 := inv_mul_cancel₀ ht_pos.ne'
      simp only [s, mul_zero, neg_zero, Real.exp_zero, mul_one] at *
      rw [hst]; ring
    have hlow : subdiffusionHomKernel γ lam t * (t * (1 - Real.exp (-1))) ≤
        ∫ u in Ioo 0 t, Real.exp (-(s * u)) * subdiffusionHomKernel γ lam u := by
      rw [← hexp_int, ← integral_const_mul]
      refine setIntegral_mono_on
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self).const_mul _)
        (hint.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun u hu ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (antitoneOn_subdiffusionHomKernel hγ0 hγ1 hlam hu.1.le ht hu.2.le) (Real.exp_pos _).le
    have hhigh : (∫ u in Ioo 0 t, Real.exp (-(s * u)) * subdiffusionHomKernel γ lam u) ≤
        (s + lam * s ^ (1 - γ))⁻¹ := by
      rw [← hlap]
      exact setIntegral_mono_set hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
          mul_nonneg (Real.exp_pos _).le (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam hu.le))
        (Eventually.of_forall fun _ hu ↦ hu.1)
    have halg : (s + lam * s ^ (1 - γ))⁻¹ = t / (1 + lam * t ^ γ) := by
      have hs_pow : s ^ (1 - γ) = t ^ (γ - 1) := by
        rw [show s = t ^ (-1 : ℝ) by simp [s, Real.rpow_neg_one],
          ← Real.rpow_mul ht, show (-1 : ℝ) * (1 - γ) = γ - 1 by ring]
      have ht_pow : t * t ^ (γ - 1) = t ^ γ := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos, show 1 + (γ - 1) = γ by ring]
      have hmul_eq : (s + lam * s ^ (1 - γ)) * t = 1 + lam * t ^ γ := by
        rw [hs_pow, add_mul, mul_comm s t, show t * s = 1 by simp [s, ht_pos.ne'],
          mul_assoc, mul_comm (t ^ (γ - 1)) t, ht_pow]
      calc (s + lam * s ^ (1 - γ))⁻¹
          = ((1 + lam * t ^ γ) / t)⁻¹ := by
            rw [← hmul_eq, mul_div_cancel_right₀ _ ht_pos.ne']
        _ = t / (1 + lam * t ^ γ) := inv_div _ _
    have hcomb := hlow.trans (hhigh.trans_eq halg)
    have hden_pos : 0 < 1 + lam * t ^ γ := by positivity
    have h1 : subdiffusionHomKernel γ lam t * (1 + lam * t ^ γ) ≤ (1 - Real.exp (-1))⁻¹ := by
      have hcomb' : subdiffusionHomKernel γ lam t * (t * (1 - Real.exp (-1))) * (1 + lam * t ^ γ) ≤
          t := (le_div_iff₀ hden_pos).mp hcomb
      have h2 : t * (subdiffusionHomKernel γ lam t * (1 + lam * t ^ γ) * (1 - Real.exp (-1))) ≤
          t * 1 := by linarith
      have h3 : subdiffusionHomKernel γ lam t * (1 + lam * t ^ γ) * (1 - Real.exp (-1)) ≤ 1 :=
        le_of_mul_le_mul_left h2 ht_pos
      exact (le_div_iff₀ he1).mpr h3 |>.trans_eq (one_div _)
    exact (le_div_iff₀ hden_pos).mpr h1

/-- **Uniform $\lambda$-weighted $L^2(0, T)$ energy bound**: for $0 < \gamma < 1$, $\lambda > 0$,
and $T > 0$,
$\lambda \int_{(0, T)} \mathcal{E}_{\gamma, \lambda}(t)^2\,\mathrm{d}t \le
\frac{(1 - e^{-1})^{-2} T^{1 - \gamma}}{4 (1 - \gamma)}$. -/
theorem mul_integral_subdiffusionHomKernel_sq_le {γ lam T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 < lam) (hT : 0 < T) :
    lam * (∫ t in Ioo 0 T, subdiffusionHomKernel γ lam t ^ 2) ≤
      (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (4 * (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hivl : IntervalIntegrable (fun t : ℝ ↦ t ^ (-γ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hdom : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-1))⁻¹ ^ 2 / 4 * t ^ (-γ)) (Ioo 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hivl).const_mul _
  have hint_sq : IntegrableOn (fun t ↦ lam * subdiffusionHomKernel γ lam t ^ 2) (Ioo 0 T) :=
    (((continuous_subdiffusionHomKernel hγ0 lam).pow 2).const_mul
      lam).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← integral_const_mul]
  have hle : (∫ t in Ioo 0 T, lam * subdiffusionHomKernel γ lam t ^ 2) ≤
      ∫ t in Ioo 0 T, (1 - Real.exp (-1))⁻¹ ^ 2 / 4 * t ^ (-γ) := by
    refine setIntegral_mono_on hint_sq hdom measurableSet_Ioo fun t ht ↦ ?_
    have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht.1 γ
    have hrat := subdiffusionHomKernel_le_inv_one_add hγ0 hγ1 hlam.le ht.1.le
    have hsq : subdiffusionHomKernel γ lam t ^ 2 ≤
        (1 - Real.exp (-1))⁻¹ ^ 2 / (1 + lam * t ^ γ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam.le ht.1.le) hrat 2
      simpa [div_pow] using h1
    have hamgm : 4 * (lam * t ^ γ) ≤ (1 + lam * t ^ γ) ^ 2 := by
      nlinarith [sq_nonneg (1 - lam * t ^ γ)]
    calc lam * subdiffusionHomKernel γ lam t ^ 2
        ≤ lam * ((1 - Real.exp (-1))⁻¹ ^ 2 / (1 + lam * t ^ γ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hlam.le
      _ ≤ lam * ((1 - Real.exp (-1))⁻¹ ^ 2 / (4 * (lam * t ^ γ))) := by
          gcongr
      _ = (1 - Real.exp (-1))⁻¹ ^ 2 / 4 * t ^ (-γ) := by
          rw [Real.rpow_neg ht.1.le]; field_simp [hlam.ne', htγ.ne']
  have hval : (∫ t in Ioo 0 T, (1 - Real.exp (-1))⁻¹ ^ 2 / 4 * t ^ (-γ)) =
      (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (4 * (1 - γ)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
      Real.zero_rpow h1γ.ne', sub_zero]
    field_simp [h1γ.ne']
  exact hle.trans_eq hval

/-! ### Scalar Weak Caputo Subdiffusion ODE and Uniqueness -/

/-- $L^2(0, T)$ membership of `scalarSubdiffusionSol γ lam w₀ f` for $0 < \gamma < 1$,
$\lambda > 0$, $T > 0$, $w_0 \in \mathbb{R}$, and $f \in L^2(0, T)$. -/
theorem memLp_scalarSubdiffusionSol {γ lam w₀ T : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (scalarSubdiffusionSol γ lam w₀ f) 2 (volume.restrict (Ioo 0 T)) := by
  have hhom : MemLp (fun t ↦ w₀ * subdiffusionHomKernel γ lam t) 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_bound
      (((continuous_subdiffusionHomKernel hγ0 lam).const_mul w₀).aestronglyMeasurable) |w₀| ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam.le ht.1.le)]
    exact mul_le_of_le_one_right (abs_nonneg w₀)
      (subdiffusionHomKernel_le_one hγ0 hγ1 hlam.le ht.1.le)
  have hsrc : MemLp (fun t ↦ ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s) 2
      (volume.restrict (Ioo 0 T)) :=
    hf.causalConv_Ioo one_le_two (measurable_subdiffusionSourceKernel hγ0 lam)
      (fun u _ ↦ subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le u)
      (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam.le hT.le)
      (integral_subdiffusionSourceKernel_le hγ0 hγ1 hlam hT.le)
  exact hhom.add hsrc

/-- **Uniform $\lambda$-weighted $L^2(0, T)$ energy estimate** for `scalarSubdiffusionSol`. -/
theorem mul_integral_scalarSubdiffusionSol_sq_le {γ lam w₀ T : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    lam * (∫ t in Ioo 0 T, scalarSubdiffusionSol γ lam w₀ f t ^ 2) ≤
      (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (2 * (1 - γ)) * w₀ ^ 2 +
        2 / lam * ∫ t in Ioo 0 T, f t ^ 2 := by
  let u₁ : ℝ → ℝ := fun t ↦ w₀ * subdiffusionHomKernel γ lam t
  let u₂ : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s
  have hu₁_L2 : IntegrableOn (fun t ↦ u₁ t ^ 2) (Ioo 0 T) :=
    (((continuous_subdiffusionHomKernel hγ0 lam).const_mul w₀).pow
      2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hu₂_mem : MemLp u₂ 2 (volume.restrict (Ioo 0 T)) :=
    hf.causalConv_Ioo one_le_two (measurable_subdiffusionSourceKernel hγ0 lam)
      (fun u _ ↦ subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le u)
      (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam.le hT.le)
      (integral_subdiffusionSourceKernel_le hγ0 hγ1 hlam hT.le)
  have hu₂_L2 : IntegrableOn (fun t ↦ u₂ t ^ 2) (Ioo 0 T) := by
    change Integrable (fun t ↦ u₂ t ^ 2) (volume.restrict (Ioo 0 T))
    simpa only [Real.norm_eq_abs, sq_abs] using hu₂_mem.integrable_sq
  have hw_L2 : IntegrableOn (fun t ↦ scalarSubdiffusionSol γ lam w₀ f t ^ 2) (Ioo 0 T) := by
    change Integrable (fun t ↦ scalarSubdiffusionSol γ lam w₀ f t ^ 2) (volume.restrict (Ioo 0 T))
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_scalarSubdiffusionSol hγ0 hγ1 hlam hT hf).integrable_sq
  have hsplit : (∫ t in Ioo 0 T, scalarSubdiffusionSol γ lam w₀ f t ^ 2) ≤
      2 * (∫ t in Ioo 0 T, u₁ t ^ 2) + 2 * (∫ t in Ioo 0 T, u₂ t ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu₁_L2.const_mul 2)
      (hu₂_L2.const_mul 2)]
    refine setIntegral_mono_on hw_L2 ((hu₁_L2.const_mul 2).add (hu₂_L2.const_mul 2))
      measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [scalarSubdiffusionSol_apply, u₁, u₂]
    nlinarith [sq_nonneg (u₁ t - u₂ t)]
  have h1 : lam * (2 * ∫ t in Ioo 0 T, u₁ t ^ 2) ≤
      (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (2 * (1 - γ)) * w₀ ^ 2 := by
    have heq : (∫ t in Ioo 0 T, u₁ t ^ 2) =
        w₀ ^ 2 * ∫ t in Ioo 0 T, subdiffusionHomKernel γ lam t ^ 2 := by
      simp_rw [u₁, mul_pow]; exact integral_const_mul _ _
    have hhom := mul_integral_subdiffusionHomKernel_sq_le hγ0 hγ1 hlam hT
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right hhom (mul_nonneg zero_le_two (sq_nonneg w₀))
    have halg : (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (4 * (1 - γ)) * (2 * w₀ ^ 2) =
        (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (2 * (1 - γ)) * w₀ ^ 2 := by
      have h1γ : 1 - γ ≠ 0 := by linarith
      field_simp [h1γ]; ring
    linarith [hmul, halg]
  have h2 : (∫ t in Ioo 0 T, u₂ t ^ 2) ≤ lam⁻¹ ^ 2 * ∫ t in Ioo 0 T, f t ^ 2 := by
    have hy := integral_norm_sq_causalConv_le (inv_nonneg.mpr hlam.le)
      (measurable_subdiffusionSourceKernel hγ0 lam)
      (fun u _ ↦ subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le u)
      (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam.le hT.le)
      (integral_subdiffusionSourceKernel_le hγ0 hγ1 hlam hT.le) hf
    simpa [u₂, Real.norm_eq_abs, sq_abs, smul_eq_mul] using hy
  calc lam * (∫ t in Ioo 0 T, scalarSubdiffusionSol γ lam w₀ f t ^ 2)
      ≤ lam * (2 * (∫ t in Ioo 0 T, u₁ t ^ 2) + 2 * (∫ t in Ioo 0 T, u₂ t ^ 2)) :=
        mul_le_mul_of_nonneg_left hsplit hlam.le
    _ = lam * (2 * ∫ t in Ioo 0 T, u₁ t ^ 2) + 2 * lam * ∫ t in Ioo 0 T, u₂ t ^ 2 := by ring
    _ ≤ (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (2 * (1 - γ)) * w₀ ^ 2 +
          2 * lam * (lam⁻¹ ^ 2 * ∫ t in Ioo 0 T, f t ^ 2) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (1 - Real.exp (-1))⁻¹ ^ 2 * T ^ (1 - γ) / (2 * (1 - γ)) * w₀ ^ 2 +
          2 / lam * ∫ t in Ioo 0 T, f t ^ 2 := by
        congr 1; field_simp [hlam.ne']

/-- **Weak Caputo Volterra identity for `scalarSubdiffusionSol`**: for $0 < \gamma < 1$,
$\lambda > 0$, $T > 0$, $w_0 \in \mathbb{R}$, $f \in L^2(0, T)$, and every $t \in [0, T]$,
$(I_{0^+}^{1 - \gamma}(\mathcal{S}_{\gamma, \lambda}(w_0, f) - w_0))(t) =
\int_{(0, t)} (f(s) - \lambda \mathcal{S}_{\gamma, \lambda}(w_0, f)(s))\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_scalarSubdiffusionSol_sub {γ lam w₀ T : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 < lam) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ scalarSubdiffusionSol γ lam w₀ f s - w₀) t =
      ∫ s in Ioo 0 t, (f s - lam * scalarSubdiffusionSol γ lam w₀ f s) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have h1γ : 0 < 1 - γ := by linarith
    have hG1γ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hf_L1 : IntegrableOn f (Ioo 0 t) := IntegrableOn.mono_set (hf.integrable one_le_two) hsub_t
    let u_s : ℝ → ℝ := fun s ↦ ∫ τ in Ioo 0 s, subdiffusionSourceKernel γ lam (s - τ) * f τ
    let μt : Measure ℝ := volume.restrict (Ioo 0 t)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let Φ : ℝ × ℝ → ℝ := S.indicator fun p ↦
      ((t - p.1) ^ (-γ) / Real.Gamma (1 - γ)) *
        subdiffusionSourceKernel γ lam (p.1 - p.2) * f p.2
    have hΦ_meas : AEStronglyMeasurable Φ (μt.prod μt) := AEStronglyMeasurable.indicator
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        ((measurable_subdiffusionSourceKernel hγ0 lam).comp
          (measurable_fst.sub measurable_snd))).aestronglyMeasurable.mul
        hf_L1.aestronglyMeasurable.comp_snd) hS
    have hslice_ker : ∀ τ ∈ Ioo 0 t,
        (∫ s in Ioo τ t, ((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
          subdiffusionSourceKernel γ lam (s - τ)) =
          subdiffusionHomKernel γ lam (t - τ) := fun τ hτ ↦ by
      have hmp := (measurePreserving_sub_right volume τ).setIntegral_preimage_emb
        (Homeomorph.subRight τ).isClosedEmbedding.measurableEmbedding
        (fun u ↦ ((t - τ - u) ^ (-γ) / Real.Gamma (1 - γ)) * subdiffusionSourceKernel γ lam u)
        (Ioo 0 (t - τ))
      have hpre : (fun s : ℝ ↦ s - τ) ⁻¹' Ioo 0 (t - τ) = Ioo τ t := by
        ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      rw [hpre] at hmp
      have hcongr : (∫ s in Ioo τ t, ((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
          subdiffusionSourceKernel γ lam (s - τ)) =
          ∫ s in Ioo τ t, ((t - τ - (s - τ)) ^ (-γ) / Real.Gamma (1 - γ)) *
            subdiffusionSourceKernel γ lam (s - τ) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring_nf
      rw [hcongr, hmp, ← riemannLiouvilleIntegral_subdiffusionSourceKernel hγ0 hγ1 lam
        (sub_pos.mpr hτ.2), riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        rw [smul_eq_mul, show 1 - γ - 1 = -γ by ring]
    have hΦ_int : IntegrableOn Φ (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]; refine ⟨hΦ_meas, ?_⟩; rw [HasFiniteIntegral]
      let k : ℝ → ℝ → ℝ≥0∞ := fun s τ ↦ if τ < s then ENNReal.ofReal
        (((t - s) ^ (-γ) / Real.Gamma (1 - γ)) * subdiffusionSourceKernel γ lam (s - τ)) else 0
      have hk_meas : Measurable (Function.uncurry k) := Measurable.ite hS
        (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
          ((measurable_subdiffusionSourceKernel hγ0 lam).comp
            (measurable_fst.sub measurable_snd))).ennreal_ofReal) measurable_const
      have hjoint : AEMeasurable (fun p : ℝ × ℝ ↦ k p.1 p.2 * ‖f p.2‖ₑ) (μt.prod μt) :=
        hk_meas.aemeasurable.mul hf_L1.aestronglyMeasurable.eNorm.comp_snd
      have hle_prod : ∫⁻ p, ‖Φ p‖ₑ ∂(μt.prod μt) ≤ ∫⁻ τ, ∫⁻ s, k s τ * ‖f τ‖ₑ ∂μt ∂μt := by
        rw [← lintegral_lintegral_swap hjoint, ← lintegral_prod _ hjoint]
        have hae_mem : ∀ᵐ p ∂(μt.prod μt), p ∈ Ioo 0 t ×ˢ Ioo 0 t := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        refine lintegral_mono_ae <| hae_mem.mono fun p hp ↦ ?_
        dsimp only [Φ]
        by_cases hst : p.2 < p.1
        · have hnn : 0 ≤ ((t - p.1) ^ (-γ) / Real.Gamma (1 - γ)) *
              subdiffusionSourceKernel γ lam (p.1 - p.2) :=
            mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hp.1.2).le _) hG1γ.le)
              (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le _)
          have hmemS : p ∈ S := hst
          rw [indicator_of_mem hmemS, eNorm_mul, Real.eNorm_eq_ofReal hnn]; simp [k, hst]
        · have hnotS : p ∉ S := hst
          rw [indicator_of_notMem hnotS]; simp [k, hst]
      refine lt_of_le_of_lt hle_prod ?_
      have hle_f : ∫⁻ τ, ∫⁻ s, k s τ * ‖f τ‖ₑ ∂μt ∂μt ≤ ∫⁻ τ, ‖f τ‖ₑ ∂μt := by
        refine lintegral_mono_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_
        have hkτ : Measurable fun s ↦ k s τ := hk_meas.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_mul_const _ hkτ]
        have hk_int_τ : IntegrableOn (fun s ↦ ((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
            subdiffusionSourceKernel γ lam (s - τ)) (Ioo τ t) := by
          by_contra hni
          linarith [hslice_ker τ hτ, integral_undef hni,
            subdiffusionHomKernel_pos hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2).le]
        have h1 : ∫⁻ s, k s τ ∂μt = ∫⁻ s in Ioo τ t, ENNReal.ofReal
            (((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
              subdiffusionSourceKernel γ lam (s - τ)) := by
          calc ∫⁻ s, k s τ ∂μt = ∫⁻ s, (Ioo τ t).indicator (fun s ↦ ENNReal.ofReal
                (((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
                  subdiffusionSourceKernel γ lam (s - τ))) s ∂μt :=
                lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
                  dsimp only
                  by_cases hst : τ < s
                  · have hm : s ∈ Ioo τ t := ⟨hst, hs.2⟩
                    rw [indicator_of_mem hm]; simp [k, hst]
                  · have hn : s ∉ Ioo τ t := fun h ↦ hst h.1
                    rw [indicator_of_notMem hn]; simp [k, hst]
            _ = _ := by
                rw [lintegral_indicator measurableSet_Ioo,
                  Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le)]
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal hk_int_τ
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
            mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG1γ.le)
              (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le _)),
          hslice_ker τ hτ]
        calc ENNReal.ofReal (subdiffusionHomKernel γ lam (t - τ)) * ‖f τ‖ₑ
            ≤ ENNReal.ofReal 1 * ‖f τ‖ₑ := by
              gcongr
              exact subdiffusionHomKernel_le_one hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2).le
          _ = ‖f τ‖ₑ := by simp
      exact lt_of_le_of_lt hle_f hf_L1.2
    let Ψ : ℝ × ℝ → ℝ := S.indicator fun p ↦ subdiffusionSourceKernel γ lam (p.1 - p.2) * f p.2
    have hΨ_int : IntegrableOn Ψ (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
      have hΨ_meas : AEStronglyMeasurable Ψ (μt.prod μt) := AEStronglyMeasurable.indicator
        (((measurable_subdiffusionSourceKernel hγ0 lam).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
          hf_L1.aestronglyMeasurable.comp_snd) hS
      rw [IntegrableOn, ← Measure.prod_restrict]; refine ⟨hΨ_meas, ?_⟩; rw [HasFiniteIntegral]
      let k₂ : ℝ → ℝ → ℝ≥0∞ := fun s τ ↦
        if τ < s then ENNReal.ofReal (subdiffusionSourceKernel γ lam (s - τ)) else 0
      have hk₂_meas : Measurable (Function.uncurry k₂) := Measurable.ite hS
        (((measurable_subdiffusionSourceKernel hγ0 lam).comp
          (measurable_fst.sub measurable_snd)).ennreal_ofReal) measurable_const
      have hjoint₂ : AEMeasurable (fun p : ℝ × ℝ ↦ k₂ p.1 p.2 * ‖f p.2‖ₑ) (μt.prod μt) :=
        hk₂_meas.aemeasurable.mul hf_L1.aestronglyMeasurable.eNorm.comp_snd
      have hle₂ : ∫⁻ p, ‖Ψ p‖ₑ ∂(μt.prod μt) ≤
          ENNReal.ofReal lam⁻¹ * ∫⁻ τ, ‖f τ‖ₑ ∂μt := by
        rw [← lintegral_const_mul'' _ hf_L1.aestronglyMeasurable.eNorm]
        calc ∫⁻ p, ‖Ψ p‖ₑ ∂(μt.prod μt)
            ≤ ∫⁻ τ, ∫⁻ s, k₂ s τ * ‖f τ‖ₑ ∂μt ∂μt := by
              rw [← lintegral_lintegral_swap hjoint₂, ← lintegral_prod _ hjoint₂]
              refine lintegral_mono_ae (Eventually.of_forall fun p ↦ ?_)
              dsimp only [Ψ]; by_cases hst : p.2 < p.1
              · have hmS : p ∈ S := hst
                rw [indicator_of_mem hmS, eNorm_mul,
                  Real.eNorm_eq_ofReal (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le _)]
                simp [k₂, hst]
              · have hnS : p ∉ S := hst
                rw [indicator_of_notMem hnS]; simp [k₂, hst]
          _ ≤ ∫⁻ τ, ENNReal.ofReal lam⁻¹ * ‖f τ‖ₑ ∂μt := by
              refine lintegral_mono_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_
              have hk₂τ : Measurable fun s ↦ k₂ s τ :=
                hk₂_meas.comp (measurable_id.prodMk measurable_const)
              rw [lintegral_mul_const _ hk₂τ]
              gcongr
              have hpre : (fun s : ℝ ↦ s - τ) ⁻¹' Ioo 0 (t - τ) = Ioo τ t := by
                ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
                  constructor <;> linarith
              have hemb := (Homeomorph.subRight τ).isClosedEmbedding.measurableEmbedding
              have hmp := (measurePreserving_sub_right volume τ).restrict_preimage_emb hemb
                (Ioo 0 (t - τ))
              rw [hpre] at hmp
              have hk₂_int : IntegrableOn (fun s ↦ subdiffusionSourceKernel γ lam (s - τ))
                  (Ioo τ t) :=
                (hmp.integrable_comp_emb hemb).mpr
                  (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2).le)
              have hcov := (measurePreserving_sub_right volume τ).setIntegral_preimage_emb hemb
                (subdiffusionSourceKernel γ lam) (Ioo 0 (t - τ))
              rw [hpre] at hcov
              have h1 : ∫⁻ s, k₂ s τ ∂μt =
                  ∫⁻ s in Ioo τ t, ENNReal.ofReal (subdiffusionSourceKernel γ lam (s - τ)) := by
                calc ∫⁻ s, k₂ s τ ∂μt = ∫⁻ s, (Ioo τ t).indicator (fun s ↦
                      ENNReal.ofReal (subdiffusionSourceKernel γ lam (s - τ))) s ∂μt :=
                      lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
                        dsimp only; by_cases hst : τ < s
                        · have hm : s ∈ Ioo τ t := ⟨hst, hs.2⟩
                          rw [indicator_of_mem hm]; simp [k₂, hst]
                        · have hn : s ∉ Ioo τ t := fun h ↦ hst h.1
                          rw [indicator_of_notMem hn]; simp [k₂, hst]
                  _ = _ := by
                      rw [lintegral_indicator measurableSet_Ioo,
                        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le)]
              rw [h1, ← ofReal_integral_eq_lintegral_ofReal hk₂_int
                (Eventually.of_forall fun _ ↦ subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le _),
                hcov]
              exact ENNReal.ofReal_le_ofReal
                (integral_subdiffusionSourceKernel_le hγ0 hγ1 hlam (sub_pos.mpr hτ.2).le)
      exact lt_of_le_of_lt hle₂ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_L1.2)
    have hae_src_int : ∀ᵐ s ∂μt,
        IntegrableOn (fun τ ↦ subdiffusionSourceKernel γ lam (s - τ) * f τ) (Ioo 0 s) := by
      have hae_rl := ae_riemannLiouvilleIntegrable_of_integrableOn hγ0 ht_pos hf_L1
      refine hae_rl.mp ((ae_restrict_mem measurableSet_Ioo).mono fun s hs hrl ↦ ?_)
      rw [riemannLiouvilleIntegrable_iff] at hrl
      refine hrl.norm.mono' (((measurable_subdiffusionSourceKernel hγ0 lam).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (hf_L1.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right hs.2.le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le _), norm_smul,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
          (Real.Gamma_pos_of_pos hγ0).le)]
      exact mul_le_mul_of_nonneg_right
        (subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2))
        (abs_nonneg _)
    have hlhs_eq : (fun s ↦ ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) • u_s s)
        =ᵐ[μt] (fun s ↦ ∫ τ in Ioo 0 t, Φ (s, τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_src_int] with s hs _
      dsimp only [u_s, smul_eq_mul]
      rw [show 1 - γ - 1 = -γ by ring, ← integral_const_mul]
      have h1 : ∫ τ in Ioo 0 t, Φ (s, τ) = ∫ τ in Ioo 0 t, (Ioo 0 s).indicator
          (fun τ ↦ ((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
            (subdiffusionSourceKernel γ lam (s - τ) * f τ)) τ :=
        setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          dsimp only [Φ]; by_cases hst : τ < s
          · have hmS : (s, τ) ∈ S := hst
            have hm : τ ∈ Ioo 0 s := ⟨hτ.1, hst⟩
            rw [indicator_of_mem hmS, indicator_of_mem hm, mul_assoc]
          · have hnS : (s, τ) ∉ S := hst
            have hn : τ ∉ Ioo 0 s := fun h ↦ hst h.2
            rw [indicator_of_notMem hnS, indicator_of_notMem hn]
      rw [h1, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
    have hrl_us_int : RiemannLiouvilleIntegrable (1 - γ) 0 u_s t := by
      rw [riemannLiouvilleIntegrable_iff]
      have hprod_left : Integrable (fun s ↦ ∫ τ, Φ (s, τ) ∂μt) μt := by
        rw [IntegrableOn, ← Measure.prod_restrict] at hΦ_int
        exact hΦ_int.integral_prod_left
      exact hprod_left.congr hlhs_eq.symm
    have hrl_us : riemannLiouvilleIntegral (1 - γ) 0 u_s t =
        (∫ τ in Ioo 0 t, f τ) - lam * ∫ s in Ioo 0 t, u_s s := by
      have hlhs : riemannLiouvilleIntegral (1 - γ) 0 u_s t =
          ∫ s in Ioo 0 t, ∫ τ in Ioo 0 t, Φ (s, τ) := by
        rw [riemannLiouvilleIntegral_def]; exact integral_congr_ae hlhs_eq
      have hrhs_Φ : ∫ τ in Ioo 0 t, ∫ s in Ioo 0 t, Φ (s, τ) =
          ∫ τ in Ioo 0 t, subdiffusionHomKernel γ lam (t - τ) * f τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have h1 : ∫ s in Ioo 0 t, Φ (s, τ) = ∫ s in Ioo 0 t, (Ioo τ t).indicator
            (fun s ↦ (((t - s) ^ (-γ) / Real.Gamma (1 - γ)) *
              subdiffusionSourceKernel γ lam (s - τ)) * f τ) s :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            dsimp only [Φ]; by_cases hst : τ < s
            · have hmS : (s, τ) ∈ S := hst; have hm : s ∈ Ioo τ t := ⟨hst, hs.2⟩
              rw [indicator_of_mem hmS, indicator_of_mem hm]
            · have hnS : (s, τ) ∉ S := hst; have hn : s ∉ Ioo τ t := fun h ↦ hst h.1
              rw [indicator_of_notMem hnS, indicator_of_notMem hn]
        rw [h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le),
          integral_mul_const, hslice_ker τ hτ]
      have hint_us_lhs : ∫ s in Ioo 0 t, u_s s = ∫ s in Ioo 0 t, ∫ τ in Ioo 0 t, Ψ (s, τ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have h1 : ∫ τ in Ioo 0 t, Ψ (s, τ) = ∫ τ in Ioo 0 t, (Ioo 0 s).indicator
            (fun τ ↦ subdiffusionSourceKernel γ lam (s - τ) * f τ) τ :=
          setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
            dsimp only [Ψ]; by_cases hst : τ < s
            · have hmS : (s, τ) ∈ S := hst; have hm : τ ∈ Ioo 0 s := ⟨hτ.1, hst⟩
              rw [indicator_of_mem hmS, indicator_of_mem hm]
            · have hnS : (s, τ) ∉ S := hst; have hn : τ ∉ Ioo 0 s := fun h ↦ hst h.2
              rw [indicator_of_notMem hnS, indicator_of_notMem hn]
        rw [h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
      have hint_us_rhs : lam * ∫ τ in Ioo 0 t, ∫ s in Ioo 0 t, Ψ (s, τ) =
          ∫ τ in Ioo 0 t, (1 - subdiffusionHomKernel γ lam (t - τ)) * f τ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have h1 : ∫ s in Ioo 0 t, Ψ (s, τ) = ∫ s in Ioo 0 t, (Ioo τ t).indicator
            (fun s ↦ subdiffusionSourceKernel γ lam (s - τ) * f τ) s :=
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            dsimp only [Ψ]; by_cases hst : τ < s
            · have hmS : (s, τ) ∈ S := hst; have hm : s ∈ Ioo τ t := ⟨hst, hs.2⟩
              rw [indicator_of_mem hmS, indicator_of_mem hm]
            · have hnS : (s, τ) ∉ S := hst; have hn : s ∉ Ioo τ t := fun h ↦ hst h.1
              rw [indicator_of_notMem hnS, indicator_of_notMem hn]
        have hpre : (fun s : ℝ ↦ s - τ) ⁻¹' Ioo 0 (t - τ) = Ioo τ t := by
          ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            constructor <;> linarith
        have hcov := (measurePreserving_sub_right volume τ).setIntegral_preimage_emb
          (Homeomorph.subRight τ).isClosedEmbedding.measurableEmbedding
          (subdiffusionSourceKernel γ lam) (Ioo 0 (t - τ))
        rw [hpre] at hcov
        rw [h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le),
          integral_mul_const, hcov, ← mul_assoc,
          integral_mul_subdiffusionSourceKernel hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2).le]
      have hEf_int : IntegrableOn
          (fun τ ↦ subdiffusionHomKernel γ lam (t - τ) * f τ) (Ioo 0 t) := by
        refine hf_L1.norm.mono'
          (((continuous_subdiffusionHomKernel hγ0 lam).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hf_L1.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2).le),
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (subdiffusionHomKernel_le_one hγ0 hγ1 hlam.le (sub_pos.mpr hτ.2).le)
      have hΦ_swap : ∫ s in Ioo 0 t, ∫ τ in Ioo 0 t, Φ (s, τ) =
          ∫ τ in Ioo 0 t, ∫ s in Ioo 0 t, Φ (s, τ) :=
        integral_integral_swap (f := fun s τ ↦ Φ (s, τ))
          (by rw [IntegrableOn, ← Measure.prod_restrict] at hΦ_int; exact hΦ_int)
      have hΨ_swap : ∫ s in Ioo 0 t, ∫ τ in Ioo 0 t, Ψ (s, τ) =
          ∫ τ in Ioo 0 t, ∫ s in Ioo 0 t, Ψ (s, τ) :=
        integral_integral_swap (f := fun s τ ↦ Ψ (s, τ))
          (by rw [IntegrableOn, ← Measure.prod_restrict] at hΨ_int; exact hΨ_int)
      rw [hlhs, hΦ_swap, hrhs_Φ, hint_us_lhs, hΨ_swap, hint_us_rhs]
      have hdiff : (∫ τ in Ioo 0 t, (1 - subdiffusionHomKernel γ lam (t - τ)) * f τ) =
          (∫ τ in Ioo 0 t, f τ) -
            ∫ τ in Ioo 0 t, subdiffusionHomKernel γ lam (t - τ) * f τ := by
        simp_rw [sub_mul, one_mul]; exact integral_sub hf_L1 hEf_int
      linarith
    have hsplit_fn : EqOn (fun s ↦ scalarSubdiffusionSol γ lam w₀ f s - w₀)
        ((fun s ↦ w₀ • (subdiffusionHomKernel γ lam s - 1)) + u_s) (Ioo 0 t) := fun s _ ↦ by
      simp [scalarSubdiffusionSol_apply, u_s, smul_eq_mul]; ring
    have hhom_int : RiemannLiouvilleIntegrable (1 - γ) 0
        (fun s ↦ w₀ • (subdiffusionHomKernel γ lam s - 1)) t :=
      (ContinuousOn.riemannLiouvilleIntegrable h1γ
        ((continuous_subdiffusionHomKernel hγ0 lam).sub continuous_const).continuousOn).smul w₀
    have hus_L1 : IntegrableOn u_s (Ioo 0 t) :=
      IntegrableOn.mono_set
        ((hf.causalConv_Ioo one_le_two (measurable_subdiffusionSourceKernel hγ0 lam)
          (fun u _ ↦ subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam.le u)
          (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam.le hT.le)
          (integral_subdiffusionSourceKernel_le hγ0 hγ1 hlam hT.le)).integrable one_le_two)
        hsub_t
    have hhom_L1 : IntegrableOn (fun s ↦ w₀ * subdiffusionHomKernel γ lam s) (Ioo 0 t) :=
      ((continuous_subdiffusionHomKernel hγ0 lam).const_mul
        w₀).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [riemannLiouvilleIntegral_congr hsplit_fn,
      riemannLiouvilleIntegral_add hhom_int hrl_us_int]
    change riemannLiouvilleIntegral (1 - γ) 0
        (w₀ • fun s ↦ subdiffusionHomKernel γ lam s - 1) t +
        riemannLiouvilleIntegral (1 - γ) 0 u_s t =
      ∫ s in Ioo 0 t, (f s - lam * scalarSubdiffusionSol γ lam w₀ f s)
    rw [riemannLiouvilleIntegral_const_smul (1 - γ) 0 w₀
        (fun s ↦ subdiffusionHomKernel γ lam s - 1) t,
      riemannLiouvilleIntegral_subdiffusionHomKernel_sub_one hγ0 hγ1 lam ht.1,
      hrl_us, smul_eq_mul]
    have hrhs_split : (∫ s in Ioo 0 t, (f s - lam * scalarSubdiffusionSol γ lam w₀ f s)) =
        (∫ s in Ioo 0 t, f s) - lam * ((w₀ * ∫ s in Ioo 0 t, subdiffusionHomKernel γ lam s) +
          ∫ s in Ioo 0 t, u_s s) := by
      have hw_L1 : IntegrableOn (scalarSubdiffusionSol γ lam w₀ f) (Ioo 0 t) :=
        hhom_L1.add hus_L1
      rw [integral_sub hf_L1 (hw_L1.const_mul lam), integral_const_mul]
      have hw_sum : ∫ s in Ioo 0 t, scalarSubdiffusionSol γ lam w₀ f s =
          (w₀ * ∫ s in Ioo 0 t, subdiffusionHomKernel γ lam s) + ∫ s in Ioo 0 t, u_s s := by
        change ∫ s in Ioo 0 t, (w₀ * subdiffusionHomKernel γ lam s + u_s s) = _
        rw [integral_add hhom_L1 hus_L1, integral_const_mul]
      rw [hw_sum]
    rw [hrhs_split]; ring

/-- **Weak Caputo uniqueness in $L^2(0, T)$**: if $0 < \gamma < 1$, $\lambda \in \mathbb{R}$,
$T > 0$, $z \in L^2(0, T)$, and $(I_{0^+}^{1 - \gamma} z)(t) = -\lambda \int_{(0, t)} z(s)\,
\mathrm{d}s$ for a.e. $t \in (0, T)$, then $z = 0$ a.e. on $(0, T)$. -/
theorem ae_eq_zero_of_weakCaputo_homogeneous {γ lam T : ℝ} {z : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T)
    (hz : MemLp z 2 (volume.restrict (Ioo 0 T)))
    (heq : riemannLiouvilleIntegral (1 - γ) 0 z =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ -lam * ∫ s in Ioo 0 t, z s) :
    z =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  let g : ℝ → ℝ := (Ioo 0 T).indicator z
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    (hz.integrable one_le_two)
  let Z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hZ_cont : Continuous Z :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable) 0
  have hZ_eq_I1 : EqOn Z (fun t ↦ ∫ s in Ioo 0 t, z s) (Icc 0 T) := fun t ht ↦ by
    dsimp only [Z]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      dsimp only [g]
      rw [indicator_of_mem hsT]
  have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hγ0
    (by linarith : 0 < 1 - γ) hT hz
  rw [add_sub_cancel] at hsemi
  have hae_Z : Z =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ -lam * riemannLiouvilleIntegral γ 0 Z t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsemi] with t ht ht1
    have hZ_t := hZ_eq_I1 (Ioo_subset_Icc_self ht)
    dsimp only at hZ_t
    rw [hZ_t, ← riemannLiouvilleIntegral_one, ← ht1,
      riemannLiouvilleIntegral_congr_ae_Ioo (Ioo_subset_Icc_self ht) heq]
    have hc : riemannLiouvilleIntegral γ 0 (fun s ↦ -lam * ∫ u in Ioo 0 s, z u) t =
        riemannLiouvilleIntegral γ 0 ((-lam) • Z) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        have hZ_s := hZ_eq_I1 ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
        dsimp only at hZ_s
        rw [Pi.smul_apply, smul_eq_mul, hZ_s]
    rw [hc, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  have hZ_all_Ioo : ∀ t ∈ Ioo 0 T, Z t = -lam * riemannLiouvilleIntegral γ 0 Z t :=
    Measure.eqOn_open_of_ae_eq hae_Z isOpen_Ioo hZ_cont.continuousOn
      (continuousOn_const.mul ((continuousOn_riemannLiouvilleIntegral hγ0 hT.le
        hZ_cont.continuousOn).mono Ioo_subset_Icc_self))
  have hZ_Icc : ∀ t ∈ Icc 0 T, Z t = -lam * riemannLiouvilleIntegral γ 0 Z t :=
    Set.EqOn.of_subset_closure hZ_all_Ioo hZ_cont.continuousOn
      (continuousOn_const.mul (continuousOn_riemannLiouvilleIntegral hγ0 hT.le
        hZ_cont.continuousOn)) Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Z t = (-lam) ^ (n + 1) * riemannLiouvilleIntegral (γ * (n + 1)) 0 Z t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        simpa [pow_one, mul_one] using hZ_Icc t ht
    | succ n ih =>
        intro t ht
        rw [hZ_Icc t ht]
        have hc : riemannLiouvilleIntegral γ 0 Z t =
            riemannLiouvilleIntegral γ 0
              (((-lam) ^ (n + 1)) •
                fun s ↦ riemannLiouvilleIntegral (γ * (n + 1)) 0 Z s) t :=
          riemannLiouvilleIntegral_congr fun s hs ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [hc, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral hγ0
            (by positivity : 0 < γ * ((n : ℝ) + 1)) hZ_cont.continuousOn ht]
        push_cast; ring_nf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (Z 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hZ_zero_Ioo : ∀ t ∈ Ioo 0 T, Z t = 0 := fun t ht ↦ by
    have hbound : ∀ n : ℕ, ‖Z t‖ ≤
        M * ((|lam| * T ^ γ) ^ (n + 1) / Real.Gamma (γ * (n + 1) + 1)) := fun n ↦ by
      rw [hiter n t (Ioo_subset_Icc_self ht), Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
      have hrl_le := norm_riemannLiouvilleIntegral_le (α := γ * (n + 1)) (a := 0) (x := t)
        (by positivity) ht.1.le fun s hs ↦ hM s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      rw [sub_zero, Real.norm_eq_abs] at hrl_le
      have ht_le : t ^ (γ * ((n : ℝ) + 1)) ≤ (T ^ γ) ^ (n + 1) := by
        rw [← Real.rpow_natCast (T ^ γ), ← Real.rpow_mul hT.le]
        push_cast
        exact Real.rpow_le_rpow ht.1.le ht.2.le (by positivity)
      calc |lam| ^ (n + 1) * |riemannLiouvilleIntegral (γ * (n + 1)) 0 Z t|
          ≤ |lam| ^ (n + 1) * (M * t ^ (γ * ((n : ℝ) + 1)) / Real.Gamma (γ * (n + 1) + 1)) :=
            mul_le_mul_of_nonneg_left hrl_le (by positivity)
        _ ≤ |lam| ^ (n + 1) * (M * (T ^ γ) ^ (n + 1) / Real.Gamma (γ * (n + 1) + 1)) := by
            gcongr
        _ = M * ((|lam| * T ^ γ) ^ (n + 1) / Real.Gamma (γ * (n + 1) + 1)) := by
            rw [mul_pow]; ring
    have htend : Tendsto (fun n : ℕ ↦
        M * ((|lam| * T ^ γ) ^ (n + 1) / Real.Gamma (γ * (n + 1) + 1))) atTop (𝓝 0) := by
      have hs := (Real.hasSum_mittagLeffler hγ0 1 (|lam| * T ^ γ)).summable.tendsto_atTop_zero.comp
        (tendsto_add_atTop_nat 1)
      simpa [mul_zero] using hs.const_mul M
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)
  refine ae_eq_zero_of_setIntegral_Ioo_ae_eq_zero (hz.integrable one_le_two) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  dsimp only [Pi.zero_apply]
  have h1 := hZ_eq_I1 (Ioo_subset_Icc_self ht)
  dsimp only at h1
  rw [← h1, hZ_zero_Ioo t ht]

end FractionalEvolution
