module

public import PaperLib.Analysis.Convolution.BoundaryHolder
public import PaperLib.Analysis.Convolution.Commutator
public import TauCeti.Analysis.Sobolev.Wkp.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Mollification
public import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantitative $L^2$ and Sobolev Mollification Rates and Moment Saturation

Domain zero-extension mollification, $L^2$ contraction and convergence, Lebesgue-point almost
everywhere convergence, mollifier moments, quantitative $W^{k,2} \to W^{s,2}$ convergence rates of
order $O(\xi^{\min(k - s, 2)})$ on the whole space, zero-boundary Sobolev spaces
$W_0^{k,2}(\Omega)$, and interior subdomains, together with boundary and moment-saturation lower
bounds (`MeasureTheory`).

## Main declarations

* `MeasureTheory.domainMollify`, `MeasureTheory.domainMollify_def`,
  `MeasureTheory.domainMollify_apply`, `MeasureTheory.contDiff_domainMollify`,
  `MeasureTheory.hasCompactSupport_domainMollify`: zero-extension domain mollification, $C^n$
  regularity, and compact support on bounded domains.
* `MeasureTheory.eLpNorm_radialMollification_le`, `MeasureTheory.eLpNorm_domainMollify_le`,
  `MeasureTheory.eLpNorm_domainMollify_restrict_le`: $L^2$ contraction estimates on whole space and
  measurable domains.
* `MeasureTheory.ae_tendsto_radialMollification_nhdsGT`,
  `MeasureTheory.ae_tendsto_domainMollify_nhdsGT`,
  `MeasureTheory.tendsto_eLpNorm_radialMollification_sub`,
  `MeasureTheory.tendsto_eLpNorm_domainMollify_sub`: almost everywhere Lebesgue-point convergence
  and $L^2$ strong convergence as $\xi \to 0^+$.
* `MeasureTheory.mollifierFirstMoment`, `MeasureTheory.mollifierSecondMoment`,
  `MeasureTheory.mollifierSecondMoment_normalizedRadialBump_pos`: first and second radial mollifier
  moments and strict positivity of the second moment for `MeasureTheory.normalizedRadialBump`.
* `MeasureTheory.eLpNorm_radialMollification_sub_le_of_w1p`,
  `MeasureTheory.eLpNorm_radialMollification_sub_le_of_w2p`,
  `MeasureTheory.wkpLowerOrderL`, `MeasureTheory.radialMollifyWkp`,
  `MeasureTheory.norm_sub_radialMollify_wkp_le`,
  `MeasureTheory.norm_sub_domainMollify_wkp_le_of_mem_wkp0Submodule`,
  `MeasureTheory.exists_domainMollify_wkp_interior_rate`: quantitative $O(\xi)$, $O(\xi^2)$, and
  $O(\xi^{\min(k - s, 2)})$ rates in $W^{k,2} \to W^{s,2}$ on whole space, $W_0^{k,2}(\Omega)$,
  and interior subdomains.
* `MeasureTheory.exists_boundary_obstruction_domainMollify`,
  `MeasureTheory.exists_moment_saturation_lower_bound`: sharpness counterexamples on $(0, 1)$
  ($\gtrsim \xi^{1/2}$ boundary mismatch) and $\mathbb{R}$ ($\gtrsim \xi^2$ moment saturation).
-/

@[expose] public section
noncomputable section

namespace MeasureTheory

open Set Filter Metric Topology ContinuousLinearMap TopologicalSpace
open scoped ContDiff NNReal ENNReal Convolution

/-! ### Section 1: Domain zero-extension mollification and $L^2$ / a.e. convergence -/

section DomainMollify

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {φ u : E → ℝ} {ξ : ℝ}

/-- Zero-extension radial mollification $\varphi_\xi \star (\mathbf{1}_\Omega u)$ on $E$. -/
def domainMollify (Ω : Set E) (φ : E → ℝ) (ξ : ℝ) (u : E → ℝ) : E → ℝ :=
  radialMollification φ ξ (Ω.indicator u)

/-- Definitional formula for `MeasureTheory.domainMollify`. -/
theorem domainMollify_def (Ω : Set E) (φ : E → ℝ) (ξ : ℝ) (u : E → ℝ) :
    domainMollify Ω φ ξ u = radialMollification φ ξ (Ω.indicator u) := by rfl

/-- Pointwise evaluation of `MeasureTheory.domainMollify`. -/
@[simp, grind =]
theorem domainMollify_apply (Ω : Set E) (φ : E → ℝ) (ξ : ℝ) (u : E → ℝ) (x : E) :
    domainMollify Ω φ ξ u x = radialMollification φ ξ (Ω.indicator u) x := by rfl

/-- Convolution form of `MeasureTheory.domainMollify`. -/
theorem domainMollify_eq_convolution (Ω : Set E) (φ : E → ℝ) (ξ : ℝ) (u : E → ℝ) :
    domainMollify Ω φ ξ u =
      rescaledMollifier φ ξ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (Ω.indicator u) := by
  rw [domainMollify_def, radialMollification_eq_convolution]

/-- $C^n$ smoothness ($n \in \mathbb{N}_\infty$) of `MeasureTheory.domainMollify` for
$\mathbf{1}_\Omega u \in L^1_{\mathrm{loc}}(E)$ and $C^n$ kernel $\varphi$ supported in
$B_1(0)$. -/
theorem contDiff_domainMollify {n : ℕ∞} (hξ : 0 < ξ) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_diff : ContDiff ℝ n φ) (hu : LocallyIntegrable (Ω.indicator u) volume) :
    ContDiff ℝ n (domainMollify Ω φ ξ u) := by
  rw [domainMollify_def]
  exact contDiff_radialMollification hξ hφ_supp hφ_diff hu

/-- $C^n$ smoothness of `MeasureTheory.domainMollify` when $\Omega$ is measurable and
$u \in L^2(\Omega)$. -/
theorem contDiff_domainMollify_of_memLp {n : ℕ∞} (hξ : 0 < ξ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ n φ)
    (hΩ : MeasurableSet Ω) (hu : MemLp u 2 (volume.restrict Ω)) :
    ContDiff ℝ n (domainMollify Ω φ ξ u) :=
  contDiff_domainMollify hξ hφ_supp hφ_diff
    (((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hu).locallyIntegrable (by norm_num))

/-- Compact support of `MeasureTheory.domainMollify` when $\Omega$ is bounded, $\xi > 0$, and
$\varphi$ vanishes outside $B_1(0)$. -/
theorem hasCompactSupport_domainMollify (hΩ : Bornology.IsBounded Ω) (hξ : 0 < ξ)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) :
    HasCompactSupport (domainMollify Ω φ ξ u) := by
  rw [domainMollify_eq_convolution]
  refine (hasCompactSupport_rescaledMollifier hξ hφ_supp).convolution (lsmul ℝ ℝ) ?_
  exact HasCompactSupport.of_support_subset_isCompact hΩ.isCompact_closure
    (Set.support_indicator_subset.trans subset_closure)

/-- General $L^p$ contraction ($1 \le p < \infty$) for `MeasureTheory.radialMollification`
when $\varphi \ge 0$ and $\int_E \varphi = 1$. -/
theorem eLpNorm_radialMollification_le_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : ∫ y, φ y = 1) (u : E → ℝ) :
    eLpNorm (radialMollification φ ξ u) p volume ≤ eLpNorm u p volume := by
  have hk_int : Integrable (rescaledMollifier φ ξ) volume :=
    integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  have hk_nn : ∀ y, 0 ≤ rescaledMollifier φ ξ y := rescaledMollifier_nonneg hξ.le hφ_nn
  have hk_one : ∫ y, rescaledMollifier φ ξ y = 1 := (integral_rescaledMollifier hξ).trans hφ_int
  rcases eq_or_ne (eLpNorm u p volume) ⊤ with hu_top | hu_fin
  · rw [hu_top]; exact le_top
  have hu_mem : MemLp u p volume := lt_top_iff_ne_top.mpr hu_fin
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h_conv := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) hp_top hk_int hu_mem
  have h_norm := (TauCeti.convolutionLp (F := ℝ) hp_top (rescaledMollifier φ ξ)
    volume).le_of_opNorm_le (TauCeti.norm_convolutionLp_le hp_top (rescaledMollifier φ ξ))
    (hu_mem.toLp u)
  have h_norm_k : ∫ y, ‖rescaledMollifier φ ξ y‖ = 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hk_nn _)] using
      (integral_congr_ae (Eventually.of_forall fun y ↦ abs_of_nonneg (hk_nn y))).trans hk_one
  rw [h_norm_k, one_mul] at h_norm
  have h_ae : radialMollification φ ξ u =ᵐ[volume]
      TauCeti.convolutionLp hp_top (rescaledMollifier φ ξ) volume (hu_mem.toLp u) := by
    rw [radialMollification_eq_convolution]; exact h_conv.symm
  calc eLpNorm (radialMollification φ ξ u) p volume
      = ‖TauCeti.convolutionLp hp_top (rescaledMollifier φ ξ) volume (hu_mem.toLp u)‖ₑ := by
        rw [MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae h_ae
    _ ≤ ‖hu_mem.toLp u‖ₑ := by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal h_norm
    _ = eLpNorm u p volume := by
      rw [MeasureTheory.Lp.eNorm_def]; exact eLpNorm_congr_ae hu_mem.coeFn_toLp

/-- $L^2$ contraction for `MeasureTheory.radialMollification` when $\varphi \ge 0$,
$\int_E \varphi = 1$, and $\xi > 0$. -/
theorem eLpNorm_radialMollification_le (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : ∫ y, φ y = 1) (u : E → ℝ) :
    eLpNorm (radialMollification φ ξ u) 2 volume ≤ eLpNorm u 2 volume :=
  eLpNorm_radialMollification_le_of_one_le (by norm_num) (by norm_num) hξ hφ_nn hφ_int u

/-- Whole-space $L^2$ contraction for `MeasureTheory.domainMollify` when $\Omega$ is measurable,
$\varphi \ge 0$, $\int_E \varphi = 1$, and $\xi > 0$. -/
theorem eLpNorm_domainMollify_le (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : ∫ y, φ y = 1)
    (hΩ : MeasurableSet Ω) (u : E → ℝ) :
    eLpNorm (domainMollify Ω φ ξ u) 2 volume ≤ eLpNorm u 2 (volume.restrict Ω) := by
  rw [domainMollify_def]
  exact (eLpNorm_radialMollification_le hξ hφ_nn hφ_int (Ω.indicator u)).trans_eq
    (eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet)

/-- Restricted $L^2(\Omega)$ contraction for `MeasureTheory.domainMollify`. -/
theorem eLpNorm_domainMollify_restrict_le (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : ∫ y, φ y = 1) (hΩ : MeasurableSet Ω) (u : E → ℝ) :
    eLpNorm (domainMollify Ω φ ξ u) 2 (volume.restrict Ω) ≤ eLpNorm u 2 (volume.restrict Ω) :=
  (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_domainMollify_le hξ hφ_nn hφ_int hΩ u)

/-- Almost everywhere convergence $\lim_{\xi \to 0^+} u^\xi(x_0) = u(x_0)$ for locally integrable
$u$ and any bounded kernel $\varphi$ supported in $B_1(0)$ with $\int_E \varphi = 1$. -/
theorem ae_tendsto_radialMollification_nhdsGT_of_bounded {M : ℝ}
    (hφ_supp : ∀ w : E, 1 ≤ ‖w‖ → φ w = 0) (hφ_int : ∫ w : E, φ w = 1)
    (hφ_bnd : ∀ w : E, |φ w| ≤ M) (hu : LocallyIntegrable u volume) :
    ∀ᵐ x₀ ∂volume, Tendsto (fun ξ ↦ radialMollification φ ξ u x₀) (𝓝[>] 0) (𝓝 (u x₀)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure E)).ae_tendsto_average_norm_sub hu]
    with x₀ h₀
  have havg : Tendsto (fun ξ ↦ ⨍ y in closedBall x₀ ξ, ‖u y - u x₀‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    h₀.comp (Besicovitch.tendsto_filterAt (volume : Measure E) x₀)
  let K : ℝ := M * (volume : Measure E).real (closedBall (0 : E) 1)
  have hvol_pos : 0 < (volume : Measure E).real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos
      (((isOpen_ball.measure_pos (volume : Measure E) ⟨0, mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono ball_subset_closedBall)).ne') measure_closedBall_lt_top.ne
  refine (tendsto_integral_smul_of_tendsto_average_norm_sub K
    (g := fun ξ y ↦ rescaledMollifier φ ξ (x₀ - y)) havg
    (Eventually.of_forall fun ξ ↦ hu.integrableOn_isCompact (isCompact_closedBall x₀ ξ)) ?_ ?_
    ?_).congr' (Eventually.of_forall fun ξ ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
    rw [integral_sub_left_eq_self (rescaledMollifier φ ξ) volume x₀,
      integral_rescaledMollifier hξ, hφ_int]
  · filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ) y hy
    rw [Function.mem_support] at hy; rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra! hgt; exact hy (rescaledMollifier_eq_zero_of_le_norm hξ hφ_supp hgt.le)
  · filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ) y
    rw [rescaledMollifier_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξ.le _),
      Real.rpow_neg hξ.le, Real.rpow_natCast, Measure.addHaar_real_closedBall' volume x₀ hξ.le,
      show K / (ξ ^ Module.finrank ℝ E * (volume : Measure E).real (closedBall (0 : E) 1)) =
        (ξ ^ Module.finrank ℝ E)⁻¹ * M by dsimp only [K]; field_simp]
    exact mul_le_mul_of_nonneg_left (hφ_bnd _) (inv_nonneg.mpr (pow_nonneg hξ.le _))
  · dsimp only; rw [radialMollification_apply]
    simpa only [sub_sub_cancel, smul_eq_mul, mul_comm] using
      integral_sub_left_eq_self (fun z ↦ u (x₀ - z) * rescaledMollifier φ ξ z) volume x₀

/-- Almost everywhere convergence $\lim_{\xi \to 0^+} u^\xi(x_0) = u(x_0)$ for
`MeasureTheory.normalizedRadialBump` and $u \in L^1_{\mathrm{loc}}(E)$. -/
theorem ae_tendsto_radialMollification_nhdsGT (hu : LocallyIntegrable u volume) :
    ∀ᵐ x₀ ∂volume,
      Tendsto (fun ξ ↦ radialMollification normalizedRadialBump ξ u x₀) (𝓝[>] 0) (𝓝 (u x₀)) := by
  obtain ⟨M, hM⟩ := (contDiff_normalizedRadialBump (n := (0 : ℕ∞))
    (E := E)).continuous.abs.bddAbove_range_of_hasCompactSupport
    hasCompactSupport_normalizedRadialBump.abs
  exact ae_tendsto_radialMollification_nhdsGT_of_bounded
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) integral_normalizedRadialBump
    (fun w ↦ hM ⟨w, rfl⟩) hu

/-- Almost everywhere convergence on $E$ of `MeasureTheory.domainMollify` against
`MeasureTheory.normalizedRadialBump` to $\mathbf{1}_\Omega u$. -/
theorem ae_tendsto_domainMollify_nhdsGT (hu : LocallyIntegrable (Ω.indicator u) volume) :
    ∀ᵐ x₀ ∂volume,
      Tendsto (fun ξ ↦ domainMollify Ω normalizedRadialBump ξ u x₀)
        (𝓝[>] 0) (𝓝 (Ω.indicator u x₀)) := by
  simpa only [domainMollify_def] using ae_tendsto_radialMollification_nhdsGT hu

/-- Almost everywhere convergence on $\Omega$ of `MeasureTheory.domainMollify` against
`MeasureTheory.normalizedRadialBump` to $u$. -/
theorem ae_tendsto_domainMollify_nhdsGT_restrict (hΩ : MeasurableSet Ω)
    (hu : LocallyIntegrable (Ω.indicator u) volume) :
    ∀ᵐ x₀ ∂(volume.restrict Ω),
      Tendsto (fun ξ ↦ domainMollify Ω normalizedRadialBump ξ u x₀) (𝓝[>] 0) (𝓝 (u x₀)) := by
  filter_upwards [ae_restrict_of_ae (ae_tendsto_domainMollify_nhdsGT hu), ae_restrict_mem hΩ]
    with x₀ hx hxΩ
  simpa only [Set.indicator_of_mem hxΩ] using hx

/-- $L^2$ convergence $\lim_{\xi \to 0^+} \|u^\xi - u\|_{L^2(E)} = 0$ in `ℝ≥0∞`. -/
theorem tendsto_eLpNorm_radialMollification_sub_ennreal (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1)
    (hu : MemLp u 2 volume) :
    Tendsto (fun ξ ↦ eLpNorm (fun x ↦ radialMollification φ ξ u x - u x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hφ_int1 : Integrable φ volume := integrable_of_integral_eq_one hφ_int
  let F : Lp ℝ 2 (volume : Measure E) := hu.toLp u
  have h_cont : Continuous (fun y : E ↦ (volume : Measure E).translateLp 2 (-y) F - F) :=
    ((Measure.continuous_translateLp (by norm_num) F).comp continuous_neg).sub continuous_const
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let ε : ℝ := if δ = ⊤ then 1 else δ.toReal / 2
  have hε : 0 < ε := by
    dsimp only [ε]; split_ifs with htop
    · exact zero_lt_one
    · exact half_pos (ENNReal.toReal_pos hδ.ne' htop)
  have hε_le : ENNReal.ofReal ε ≤ δ := by
    dsimp only [ε]; split_ifs with htop
    · rw [htop]; exact le_top
    · exact (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
        (ENNReal.ofReal_toReal htop)
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.1 h_cont.continuousAt ε hε
  filter_upwards [Ioo_mem_nhdsGT hr0] with ξ hξ
  have hk_int : Integrable (rescaledMollifier φ ξ) volume :=
    integrable_rescaledMollifier hξ.1 hφ_int1
  have hk_nn : ∀ y, 0 ≤ rescaledMollifier φ ξ y := rescaledMollifier_nonneg hξ.1.le hφ_nn
  have hk_one : ∫ y, rescaledMollifier φ ξ y = 1 := (integral_rescaledMollifier hξ.1).trans hφ_int
  have h_eq : TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ) volume F - F =
      ∫ y, rescaledMollifier φ ξ y • ((volume : Measure E).translateLp 2 (-y) F - F) := by
    have h_int_F : ∫ y, rescaledMollifier φ ξ y • F = F := by
      rw [integral_smul_const, hk_one, one_smul]
    rw [TauCeti.convolutionLp_apply (by norm_num) hk_int F]
    conv_lhs => rhs; rw [← h_int_F]
    rw [← integral_sub (TauCeti.integrable_smul_translateLp (by norm_num) hk_int F)
      (hk_int.smul_const F)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_sub])
  have h_norm : ‖TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ) volume F - F‖ ≤ ε := by
    rw [h_eq]
    refine (norm_integral_le_of_norm_le (hk_int.mul_const ε)
      (Eventually.of_forall fun y ↦ ?_)).trans_eq (by rw [integral_mul_const, hk_one, one_mul])
    by_cases hy : ‖y‖ < ξ
    · rw [norm_smul, Real.norm_of_nonneg (hk_nn y)]
      have h_le := (hr (by simpa [dist_zero_right] using hy.trans hξ.2 : dist y 0 < r)).le
      simp only [neg_zero, Measure.translateLp_zero, sub_self, dist_zero_right] at h_le
      exact mul_le_mul_of_nonneg_left h_le (hk_nn y)
    · push Not at hy
      rw [rescaledMollifier_eq_zero_of_le_norm hξ.1 hφ_supp hy, zero_smul, norm_zero]
      exact mul_nonneg le_rfl hε.le
  have h_ae : (fun x ↦ radialMollification φ ξ u x - u x) =ᵐ[volume]
      ⇑(TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ) volume F - F) := by
    have h_conv := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (by norm_num) hk_int hu
    filter_upwards [Lp.coeFn_sub
        (TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ) volume F) F,
      h_conv, hu.coeFn_toLp] with x hsub hconv huF
    rw [radialMollification_eq_convolution, hsub, Pi.sub_apply, hconv, huF]
  rw [eLpNorm_congr_ae h_ae, ← MeasureTheory.Lp.eNorm_def]
  exact ((ENNReal.ofReal_le_ofReal h_norm).trans' (le_of_eq (ofReal_norm _).symm)).trans hε_le

/-- $L^2$ convergence $\lim_{\xi \to 0^+} \|u^\xi - u\|_{L^2(E)} = 0$ as a real limit. -/
theorem tendsto_eLpNorm_radialMollification_sub (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1)
    (hu : MemLp u 2 volume) :
    Tendsto (fun ξ ↦ (eLpNorm (fun x ↦ radialMollification φ ξ u x - u x) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) :=
  ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_radialMollification_sub_ennreal hφ_nn hφ_supp hφ_int hu)).congr
    (fun _ ↦ by simp)

/-- $L^2(E)$ convergence of `MeasureTheory.domainMollify` to $\mathbf{1}_\Omega u$. -/
theorem tendsto_eLpNorm_domainMollify_sub_indicator (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) (hΩ : MeasurableSet Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) :
    Tendsto (fun ξ ↦ (eLpNorm (fun x ↦ domainMollify Ω φ ξ u x - Ω.indicator u x) 2
      volume).toReal) (𝓝[>] 0) (𝓝 0) := by
  simpa only [domainMollify_def] using tendsto_eLpNorm_radialMollification_sub hφ_nn hφ_supp hφ_int
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hu)

/-- $L^2(\Omega)$ convergence $\lim_{\xi \to 0^+} \|u^\xi - u\|_{L^2(\Omega)} = 0$ for
`MeasureTheory.domainMollify` when $\Omega$ is measurable and $u \in L^2(\Omega)$. -/
theorem tendsto_eLpNorm_domainMollify_sub (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) (hΩ : MeasurableSet Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) :
    Tendsto (fun ξ ↦ (eLpNorm (fun x ↦ domainMollify Ω φ ξ u x - u x) 2
      (volume.restrict Ω)).toReal) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (tendsto_eLpNorm_domainMollify_sub_indicator hφ_nn hφ_supp hφ_int hΩ hu)
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  have h_ae : (fun x ↦ domainMollify Ω φ ξ u x - u x) =ᵐ[volume.restrict Ω]
      fun x ↦ domainMollify Ω φ ξ u x - Ω.indicator u x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [Set.indicator_of_mem hx]
  rw [eLpNorm_congr_ae h_ae]
  have hu_ind : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hu
  have h2 : MemLp (domainMollify Ω φ ξ u) 2 volume :=
    memLp_iff.mpr ((eLpNorm_domainMollify_le hξ hφ_nn hφ_int hΩ u).trans_lt hu.eLpNorm_lt_top)
  exact ENNReal.toReal_mono (h2.sub hu_ind).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end DomainMollify

/-! ### Section 2: Mollifier moments and whole-space / $W_0^{k,2}$ / interior Sobolev rates -/

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {ξ : ℝ}

/-- First radial moment $M_1(\varphi) = \int_E \|y\|\,\varphi(y)\,\mathrm{d}y$. -/
def mollifierFirstMoment (φ : E → ℝ) : ℝ := ∫ y : E, ‖y‖ * φ y

/-- Definitional formula for `MeasureTheory.mollifierFirstMoment`. -/
theorem mollifierFirstMoment_def (φ : E → ℝ) :
    mollifierFirstMoment φ = ∫ y : E, ‖y‖ * φ y := by rfl

/-- Pointwise evaluation of `MeasureTheory.mollifierFirstMoment`. -/
@[simp, grind =]
theorem mollifierFirstMoment_apply (φ : E → ℝ) :
    mollifierFirstMoment φ = ∫ y : E, ‖y‖ * φ y := by rfl

/-- Nonnegativity $M_1(\varphi) \ge 0$ when $\varphi \ge 0$. -/
theorem mollifierFirstMoment_nonneg (hφ_nn : ∀ y, 0 ≤ φ y) : 0 ≤ mollifierFirstMoment φ :=
  integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (hφ_nn y)

/-- Second radial moment $M_2(\varphi) = \int_E \|y\|^2\,\varphi(y)\,\mathrm{d}y$. -/
def mollifierSecondMoment (φ : E → ℝ) : ℝ := ∫ y : E, ‖y‖ ^ 2 * φ y

/-- Definitional formula for `MeasureTheory.mollifierSecondMoment`. -/
theorem mollifierSecondMoment_def (φ : E → ℝ) :
    mollifierSecondMoment φ = ∫ y : E, ‖y‖ ^ 2 * φ y := by rfl

/-- Pointwise evaluation of `MeasureTheory.mollifierSecondMoment`. -/
@[simp, grind =]
theorem mollifierSecondMoment_apply (φ : E → ℝ) :
    mollifierSecondMoment φ = ∫ y : E, ‖y‖ ^ 2 * φ y := by rfl

/-- Nonnegativity $M_2(\varphi) \ge 0$ when $\varphi \ge 0$. -/
theorem mollifierSecondMoment_nonneg (hφ_nn : ∀ y, 0 ≤ φ y) : 0 ≤ mollifierSecondMoment φ :=
  integral_nonneg fun y ↦ mul_nonneg (sq_nonneg ‖y‖) (hφ_nn y)

private lemma integral_norm_pow_mul_le_one (p : ℕ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) :
    ∫ y : E, ‖y‖ ^ p * φ y ≤ 1 := by
  rw [← hφ_int]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ mul_nonneg
    (pow_nonneg (norm_nonneg y) p) (hφ_nn y)) (integrable_of_integral_eq_one hφ_int)
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : 1 ≤ ‖y‖
  · rw [hφ_supp y hy, mul_zero]
  · push Not at hy; exact mul_le_of_le_one_left (hφ_nn y) (pow_le_one₀ (norm_nonneg y) hy.le)

/-- Unit bound $M_1(\varphi) \le 1$ when $\varphi \ge 0$ is supported in $B_1(0)$ with
$\int_E \varphi = 1$. -/
theorem mollifierFirstMoment_le_one (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) :
    mollifierFirstMoment φ ≤ 1 := by
  simpa only [mollifierFirstMoment_apply, pow_one] using
    integral_norm_pow_mul_le_one 1 hφ_nn hφ_supp hφ_int

/-- Unit bound $M_2(\varphi) \le 1$ when $\varphi \ge 0$ is supported in $B_1(0)$ with
$\int_E \varphi = 1$. -/
theorem mollifierSecondMoment_le_one (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) :
    mollifierSecondMoment φ ≤ 1 :=
  integral_norm_pow_mul_le_one 2 hφ_nn hφ_supp hφ_int

/-- Strict positivity $M_2(\widetilde{\Phi}_E) > 0$ of the second moment of
`MeasureTheory.normalizedRadialBump` on any nontrivial space $E$. -/
theorem mollifierSecondMoment_normalizedRadialBump_pos [Nontrivial E] :
    0 < mollifierSecondMoment (normalizedRadialBump : E → ℝ) := by
  have hφ_cont : Continuous (normalizedRadialBump : E → ℝ) :=
    (contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
  obtain ⟨r, hr, hr_pos⟩ := Metric.mem_nhds_iff.mp
    (hφ_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds normalizedRadialBump_pos_at_zero))
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y₀ : E := ((min (r / 2) (1 / 2)) * ‖v‖⁻¹) • v
  have hy₀_norm : ‖y₀‖ = min (r / 2) (1 / 2) := by
    dsimp only [y₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_pos.ne',
      mul_one]
  have hy₀_pos : 0 < ‖y₀‖ ^ 2 * normalizedRadialBump y₀ := by
    have h1 : 0 < ‖y₀‖ := by rw [hy₀_norm]; positivity
    have h2 : y₀ ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff, hy₀_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hr)
    exact mul_pos (sq_pos_of_pos h1) (hr_pos h2)
  rw [mollifierSecondMoment_apply]
  exact ((continuous_norm.pow 2).mul hφ_cont).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_normalizedRadialBump.mul_left
    (fun y ↦ mul_nonneg (sq_nonneg ‖y‖) (normalizedRadialBump_nonneg y)) hy₀_pos.ne'

private lemma integrable_norm_pow_mul_rescaledMollifier (p : ℕ) (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) :
    Integrable (fun y : E ↦ ‖y‖ ^ p * rescaledMollifier φ ξ y) volume := by
  have hk := integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  refine (hk.const_mul (ξ ^ p)).mono'
    ((continuous_norm.pow p).aestronglyMeasurable.mul hk.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : ‖y‖ < ξ
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg y) p),
      abs_of_nonneg (rescaledMollifier_nonneg hξ.le hφ_nn y)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hy.le p)
      (rescaledMollifier_nonneg hξ.le hφ_nn y)
  · push Not at hy
    rw [rescaledMollifier_eq_zero_of_le_norm hξ hφ_supp hy, mul_zero, norm_zero]
    exact mul_nonneg (pow_nonneg hξ.le p) le_rfl

private lemma integral_norm_pow_mul_rescaledMollifier (p : ℕ) (hξ : 0 < ξ) :
    ∫ y : E, ‖y‖ ^ p * rescaledMollifier φ ξ y = (∫ w : E, ‖w‖ ^ p * φ w) * ξ ^ p := by
  have h_pt : ∀ y : E, ‖y‖ ^ p * rescaledMollifier φ ξ y =
      (ξ ^ p * ξ ^ (-(Module.finrank ℝ E : ℝ))) * (‖ξ⁻¹ • y‖ ^ p * φ (ξ⁻¹ • y)) := by
    intro y
    rw [rescaledMollifier_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le), mul_pow,
      inv_pow]
    have h_ne : ξ ^ p ≠ 0 := pow_ne_zero p hξ.ne'
    field_simp
  rw [integral_congr_ae (Eventually.of_forall h_pt), integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun w : E ↦ ‖w‖ ^ p * φ w) ξ⁻¹
      (hR := inv_nonneg.mpr hξ.le), inv_pow, inv_inv, smul_eq_mul, Real.rpow_neg hξ.le,
    Real.rpow_natCast]
  have hne : ξ ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hξ.ne'
  calc (ξ ^ p * (ξ ^ Module.finrank ℝ E)⁻¹) *
        (ξ ^ Module.finrank ℝ E * ∫ w : E, ‖w‖ ^ p * φ w)
      = ((ξ ^ Module.finrank ℝ E)⁻¹ * ξ ^ Module.finrank ℝ E) *
          ((∫ w : E, ‖w‖ ^ p * φ w) * ξ ^ p) := by ring
    _ = (∫ w : E, ‖w‖ ^ p * φ w) * ξ ^ p := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Scaling of the first radial moment: $\int_E \|y\|\,\varphi_\xi(y)\,\mathrm{d}y =
M_1(\varphi)\,\xi$ for $\xi > 0$. -/
theorem integral_norm_mul_rescaledMollifier (hξ : 0 < ξ) :
    ∫ y : E, ‖y‖ * rescaledMollifier φ ξ y = mollifierFirstMoment φ * ξ := by
  simpa only [pow_one, mollifierFirstMoment_apply] using
    integral_norm_pow_mul_rescaledMollifier (φ := φ) 1 hξ

/-- Scaling of the second radial moment: $\int_E \|y\|^2\,\varphi_\xi(y)\,\mathrm{d}y =
M_2(\varphi)\,\xi^2$ for $\xi > 0$. -/
theorem rescaledMollifier_secondMoment (hξ : 0 < ξ) :
    ∫ y : E, ‖y‖ ^ 2 * rescaledMollifier φ ξ y = mollifierSecondMoment φ * ξ ^ 2 :=
  integral_norm_pow_mul_rescaledMollifier (φ := φ) 2 hξ

end Moments

section WkpOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance instIsAddHaarMeasure_restrict_top :
    ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]
  infer_instance

/-- Continuous lower-order projection `W^{k,p}(Ω) →L[ℝ] W^{s,p}(Ω)` for $s \le k$. -/
def wkpLowerOrderL {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p : ENNReal} [Fact (1 ≤ p)] :
    ∀ {k s : ℕ}, s ≤ k → TauCeti.Wkp mu Omega p k →L[ℝ] TauCeti.Wkp mu Omega p s
  | 0, _, h => (Nat.le_zero.mp h) ▸ ContinuousLinearMap.id ℝ _
  | k + 1, s, h =>
      if h_eq : s = k + 1 then h_eq ▸ ContinuousLinearMap.id ℝ _
      else (wkpLowerOrderL (Nat.le_of_lt_succ (lt_of_le_of_ne h h_eq))).comp
        (TauCeti.Wkp.lowerOrderL k)

/-- Self-projection identity `wkpLowerOrderL (le_refl k) u = u`. -/
@[simp]
theorem wkpLowerOrderL_self {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p : ENNReal} [Fact (1 ≤ p)] (k : ℕ) (u : TauCeti.Wkp mu Omega p k) :
    wkpLowerOrderL (le_refl k) u = u := by
  cases k with
  | zero => rfl
  | succ k => simp [wkpLowerOrderL]

/-- One-step unfolding `wkpLowerOrderL (Nat.le_succ_of_le hsk) u =
wkpLowerOrderL hsk (TauCeti.Wkp.lowerOrder k u)`. -/
theorem wkpLowerOrderL_succ {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p : ENNReal} [Fact (1 ≤ p)] {k s : ℕ} (hsk : s ≤ k)
    (u : TauCeti.Wkp mu Omega p (k + 1)) :
    wkpLowerOrderL (Nat.le_succ_of_le hsk) u =
      wkpLowerOrderL hsk (TauCeti.Wkp.lowerOrder k u) := by
  have hne : s ≠ k + 1 := by omega
  dsimp only [wkpLowerOrderL]
  split_ifs with heq
  · exact absurd heq hne
  · rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply]

/-- `wkpLowerOrderL` preserves the `L^p` value component. -/
@[simp]
theorem value_wkpLowerOrderL {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p : ENNReal} [Fact (1 ≤ p)] {k s : ℕ} (hsk : s ≤ k) (u : TauCeti.Wkp mu Omega p k) :
    TauCeti.Wkp.value s (wkpLowerOrderL hsk u) = TauCeti.Wkp.value k u := by
  induction k with
  | zero => obtain rfl : s = 0 := Nat.le_zero.mp hsk; rw [wkpLowerOrderL_self]
  | succ k ih =>
    rcases eq_or_lt_of_le hsk with rfl | hlt
    · rw [wkpLowerOrderL_self]
    · have hsk' : s ≤ k := Nat.le_of_lt_succ hlt
      rw [show hsk = Nat.le_succ_of_le hsk' from rfl, wkpLowerOrderL_succ hsk' u,
        ih hsk' (TauCeti.Wkp.lowerOrder k u), ← TauCeti.Wkp.value_succ]

/-- `wkpLowerOrderL` is a contraction on `W^{k,p}`. -/
theorem norm_wkpLowerOrderL_le {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p : ENNReal} [Fact (1 ≤ p)] {k s : ℕ} (hsk : s ≤ k) (u : TauCeti.Wkp mu Omega p k) :
    ‖wkpLowerOrderL hsk u‖ ≤ ‖u‖ := by
  induction k with
  | zero => obtain rfl : s = 0 := Nat.le_zero.mp hsk; rw [wkpLowerOrderL_self]
  | succ k ih =>
    rcases eq_or_lt_of_le hsk with rfl | hlt
    · rw [wkpLowerOrderL_self]
    · have hsk' : s ≤ k := Nat.le_of_lt_succ hlt
      rw [show hsk = Nat.le_succ_of_le hsk' from rfl, wkpLowerOrderL_succ hsk' u]
      exact (ih hsk' _).trans (TauCeti.Wkp.norm_lowerOrder_le k u)

/-- Composition of `wkpLowerOrderL` projections. -/
@[simp]
theorem wkpLowerOrderL_comp {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p : ENNReal} [Fact (1 ≤ p)] {r s k : ℕ} (hrs : r ≤ s) (hsk : s ≤ k)
    (u : TauCeti.Wkp mu Omega p k) :
    wkpLowerOrderL hrs (wkpLowerOrderL hsk u) = wkpLowerOrderL (hrs.trans hsk) u := by
  apply TauCeti.Wkp.ext r; simp only [value_wkpLowerOrderL]

/-- `wkpLowerOrderL` commutes with domain restriction. -/
theorem wkpLowerOrderL_restrictL {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega U : Opens E} (hU : U ≤ Omega) {p : ENNReal} [Fact (1 ≤ p)] {k s : ℕ} (hsk : s ≤ k)
    (u : TauCeti.Wkp mu Omega p k) :
    wkpLowerOrderL hsk (TauCeti.Wkp.restrictL hU k u) =
      TauCeti.Wkp.restrictL hU s (wkpLowerOrderL hsk u) := by
  apply TauCeti.Wkp.ext s; simp only [value_wkpLowerOrderL, TauCeti.Wkp.value_restrictL]

private lemma integrable_smul_translate_wkp {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hφ_int : ∫ y, φ y = 1) (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    Integrable (fun y : E ↦ rescaledMollifier φ ξ y • TauCeti.Wkp.translate (-y) k u) volume := by
  have hk_int : Integrable (rescaledMollifier φ ξ) volume :=
    integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  have hcont : Continuous (fun y : E ↦ TauCeti.Wkp.translate (-y) k u) :=
    (TauCeti.Wkp.continuous_translate (by norm_num) k u).comp continuous_neg
  exact hk_int.smul_of_top_left <| memLp_top_of_bound hcont.aestronglyMeasurable ‖u‖
    (ae_of_all _ fun y ↦ (TauCeti.Wkp.norm_translate (-y) k u).le)

/-- Whole-space Sobolev mollification $\varphi_\xi \star u =
\int_E \varphi_\xi(y)\,u(\cdot - y)\,\mathrm{d}y$ as an element of $W^{k,2}(E)$. -/
def radialMollifyWkp (φ : E → ℝ) (ξ : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k :=
  ∫ y : E, rescaledMollifier φ ξ y • TauCeti.Wkp.translate (-y) k u

/-- Definitional formula for `MeasureTheory.radialMollifyWkp`. -/
theorem radialMollifyWkp_def (φ : E → ℝ) (ξ : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    radialMollifyWkp φ ξ k u =
      ∫ y : E, rescaledMollifier φ ξ y • TauCeti.Wkp.translate (-y) k u := by rfl

/-- Evaluation of `MeasureTheory.radialMollifyWkp`. -/
@[simp, grind =]
theorem radialMollifyWkp_apply (φ : E → ℝ) (ξ : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    radialMollifyWkp φ ξ k u =
      ∫ y : E, rescaledMollifier φ ξ y • TauCeti.Wkp.translate (-y) k u := by rfl

/-- Continuous linear map packaging `MeasureTheory.radialMollifyWkp`. -/
def radialMollifyWkpL {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : ∫ y, φ y = 1) (k : ℕ) :
    TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k →L[ℝ]
      TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k :=
  LinearMap.mkContinuous
    { toFun := radialMollifyWkp φ ξ k
      map_add' := fun u v ↦ by
        rw [radialMollifyWkp_apply, radialMollifyWkp_apply, radialMollifyWkp_apply,
          ← integral_add (integrable_smul_translate_wkp hξ hφ_int k u)
            (integrable_smul_translate_wkp hξ hφ_int k v)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [← TauCeti.Wkp.translateLIE_apply, ← TauCeti.Wkp.translateLIE_apply,
            ← TauCeti.Wkp.translateLIE_apply, map_add, smul_add])
      map_smul' := fun c u ↦ by
        rw [radialMollifyWkp_apply, radialMollifyWkp_apply, RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [← TauCeti.Wkp.translateLIE_apply, ← TauCeti.Wkp.translateLIE_apply,
            map_smul, smul_comm]) }
    1 fun u ↦ by
      have hk_int := integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
      change ‖radialMollifyWkp φ ξ k u‖ ≤ 1 * ‖u‖
      rw [one_mul, radialMollifyWkp_apply]
      refine (norm_integral_le_of_norm_le (hk_int.mul_const ‖u‖)
        (Eventually.of_forall fun y ↦ ?_)).trans_eq
          (by rw [integral_mul_const, (integral_rescaledMollifier hξ).trans hφ_int, one_mul])
      rw [norm_smul, Real.norm_of_nonneg (rescaledMollifier_nonneg hξ.le hφ_nn y),
        TauCeti.Wkp.norm_translate]

@[simp, grind =]
theorem radialMollifyWkpL_apply {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : ∫ y, φ y = 1) (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    radialMollifyWkpL hξ hφ_nn hφ_int k u = radialMollifyWkp φ ξ k u := by rfl

/-- Value component of `MeasureTheory.radialMollifyWkp` as `TauCeti.convolutionLp`. -/
theorem value_radialMollifyWkp {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_int : ∫ y, φ y = 1)
    (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    TauCeti.Wkp.value k (radialMollifyWkp φ ξ k u) =
      TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) (TauCeti.Wkp.value k u) := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have hk_int : Integrable (rescaledMollifier φ ξ) nu := by
    rw [hnu]; exact integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  rw [radialMollifyWkp_apply, ← TauCeti.Wkp.valueL_apply,
    ← (TauCeti.Wkp.valueL k).integral_comp_comm (integrable_smul_translate_wkp hξ hφ_int k u),
    TauCeti.convolutionLp_apply (by norm_num) hk_int (TauCeti.Wkp.value k u)]
  have h_int_eq : ∀ f : E → Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)),
      ∫ y, f y ∂volume = ∫ y, f y ∂nu := fun f ↦ by rw [hnu]
  rw [h_int_eq]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [map_smul, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_translate])

/-- Almost everywhere equality between the value of `MeasureTheory.radialMollifyWkp` and
pointwise `MeasureTheory.radialMollification`. -/
theorem value_radialMollifyWkp_ae {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_int : ∫ y, φ y = 1)
    (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    (TauCeti.Wkp.value k (radialMollifyWkp φ ξ k u) : E → ℝ) =ᵐ[volume]
      radialMollification φ ξ (TauCeti.Wkp.value k u) := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have hk_int : Integrable (rescaledMollifier φ ξ) nu := by
    rw [hnu]; exact integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  have h_mem : MemLp (TauCeti.Wkp.value k u : E → ℝ) 2 nu := Lp.memLp _
  have h_conv := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (by norm_num) hk_int h_mem
  rw [Lp.toLp_coeFn (TauCeti.Wkp.value k u) h_mem] at h_conv
  rw [value_radialMollifyWkp hξ hφ_int]
  refine (h_conv.filter_mono (ae_mono (le_of_eq hnu.symm))).trans (EventuallyEq.of_eq ?_)
  ext x
  rw [radialMollification_eq_convolution, convolution_def, convolution_def]
  simp_rw [hnu]

/-- Highest weak derivative of `MeasureTheory.radialMollifyWkp` as `TauCeti.convolutionLp`. -/
theorem iteratedGradient_radialMollifyWkp {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hφ_int : ∫ y, φ y = 1) (j : ℕ)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 (j + 1)) :
    TauCeti.Wkp.iteratedGradient j (radialMollifyWkp φ ξ (j + 1) u) =
      TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (TauCeti.Wkp.iteratedGradient j u) := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have hk_int : Integrable (rescaledMollifier φ ξ) nu := by
    rw [hnu]; exact integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  rw [radialMollifyWkp_apply, ← TauCeti.Wkp.iteratedGradientL_apply,
    ← (TauCeti.Wkp.iteratedGradientL j).integral_comp_comm
      (integrable_smul_translate_wkp hξ hφ_int (j + 1) u),
    TauCeti.convolutionLp_apply (by norm_num) hk_int (TauCeti.Wkp.iteratedGradient j u)]
  have h_int_eq : ∀ f : E → Lp (TauCeti.IteratedGradient E j) 2
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)),
      ∫ y, f y ∂volume = ∫ y, f y ∂nu := fun f ↦ by rw [hnu]
  rw [h_int_eq]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [map_smul, TauCeti.Wkp.iteratedGradientL_apply,
      TauCeti.Wkp.iteratedGradient_translate])

/-- `MeasureTheory.radialMollifyWkp` commutes with `MeasureTheory.wkpLowerOrderL`. -/
theorem wkpLowerOrderL_radialMollifyWkp {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hφ_int : ∫ y, φ y = 1) {k s : ℕ} (hsk : s ≤ k)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    wkpLowerOrderL hsk (radialMollifyWkp φ ξ k u) =
      radialMollifyWkp φ ξ s (wkpLowerOrderL hsk u) := by
  apply TauCeti.Wkp.ext s
  rw [value_wkpLowerOrderL, value_radialMollifyWkp hξ hφ_int,
    value_radialMollifyWkp hξ hφ_int, value_wkpLowerOrderL]

/-- Contraction bound `‖radialMollifyWkp φ ξ k u‖ ≤ ‖u‖` on $W^{k,2}(E)$. -/
theorem norm_radialMollifyWkp_le {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : ∫ y, φ y = 1) (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    ‖radialMollifyWkp φ ξ k u‖ ≤ ‖u‖ := by
  simpa only [radialMollifyWkpL_apply, one_mul] using
    (radialMollifyWkpL hξ hφ_nn hφ_int k).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

private lemma convolutionLp_sub_self_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_int : ∫ y, φ y = 1)
    (f : Lp F 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) f - f =
      ∫ y, rescaledMollifier φ ξ y •
        (((volume : Measure E).restrict ((⊤ : Opens E) : Set E)).translateLp 2 (-y) f - f)
          ∂((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have hk_int : Integrable (rescaledMollifier φ ξ) nu :=
    hnu ▸ integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  have h_int_f : ∫ y, rescaledMollifier φ ξ y • f ∂nu = f := by
    rw [integral_smul_const, hnu, (integral_rescaledMollifier hξ).trans hφ_int, one_smul]
  rw [TauCeti.convolutionLp_apply (by norm_num) hk_int f]
  conv_lhs => rhs; rw [← h_int_f]
  rw [← integral_sub (TauCeti.integrable_smul_translateLp (by norm_num) hk_int f)
    (hk_int.smul_const f)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_sub])

private lemma norm_convolutionLp_sub_le_firstMoment_of_contDiff {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
    {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (f : Lp F 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (f' : Lp F' 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (hf : (f : E → F) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] g)
    (hf' : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E),
      ‖f' x‖ = ‖fderiv ℝ g x‖) :
    ‖TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) f - f‖ ≤
      mollifierFirstMoment φ * ξ * ‖f'‖ := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have hk_nn : ∀ y, 0 ≤ rescaledMollifier φ ξ y := rescaledMollifier_nonneg hξ.le hφ_nn
  have hint_m : Integrable (fun y ↦ ‖f'‖ * (‖y‖ * rescaledMollifier φ ξ y)) nu := by
    rw [hnu]
    simpa only [pow_one] using
      (integrable_norm_pow_mul_rescaledMollifier 1 hξ hφ_nn hφ_supp hφ_int).const_mul ‖f'‖
  have h_grad : eLpNorm (fderiv ℝ g) 2 nu = ‖f'‖ₑ := by
    conv_rhs => rw [MeasureTheory.Lp.eNorm_def]
    exact eLpNorm_congr_norm_ae ((hg.of_le (by simp)).continuous_fderiv
      one_ne_zero).aestronglyMeasurable (Lp.aestronglyMeasurable f') (hf'.mono fun x hx ↦ hx.symm)
  have h_mem_fd : eLpNorm (fderiv ℝ g) 2 nu ≠ ⊤ := h_grad ▸ eNorm_ne_top
  rw [convolutionLp_sub_self_eq_integral hξ hφ_int f]
  refine (norm_integral_le_of_norm_le hint_m (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (hk_nn y)]
    have h_tr := (hg.of_le (by simp)).eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv
      (mu := nu) (p := 2) (by norm_num) (-y)
    have hqmp := (measurePreserving_add_right nu (-y)).quasiMeasurePreserving
    have h_ae1 : ⇑(nu.translateLp 2 (-y) f - f) =ᵐ[nu] fun x ↦ g (x + (-y)) - g x := by
      filter_upwards [Lp.coeFn_sub (nu.translateLp 2 (-y) f) f,
        Measure.coeFn_translateLp (mu := nu) (-y) f, hqmp.ae_eq_comp hf, hf]
        with x hs ht hfw hx
      dsimp only [Function.comp_apply] at ht hfw
      rw [hs, Pi.sub_apply, ht, hfw, hx]
    have h_real : ‖nu.translateLp 2 (-y) f - f‖ ≤ ‖f'‖ * ‖y‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae h_ae1]
      have h_r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h_mem_fd) h_tr
      rw [ENNReal.toReal_mul, h_grad] at h_r
      simp only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, norm_neg] at h_r
      rwa [mul_comm] at h_r
    exact (mul_le_mul_of_nonneg_left h_real (hk_nn y)).trans_eq (by ring)
  · rw [integral_const_mul, hnu, integral_norm_mul_rescaledMollifier hξ]; ring

private lemma norm_convolutionLp_sub_le_secondMoment_of_contDiff {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
    {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1)
    (hφ_even : ∀ y, φ (-y) = φ y) {g : E → F} (hg : ContDiff ℝ ∞ g)
    (f : Lp F 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (f'' : Lp F' 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (hf : (f : E → F) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] g)
    (hf'' : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E),
      ‖f'' x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖) :
    ‖TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
        ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) f - f‖ ≤
      (1 / 2) * mollifierSecondMoment φ * ξ ^ 2 * ‖f''‖ := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have hk_int : Integrable (rescaledMollifier φ ξ) nu :=
    hnu ▸ integrable_rescaledMollifier hξ (integrable_of_integral_eq_one hφ_int)
  have hk_nn : ∀ y, 0 ≤ rescaledMollifier φ ξ y := rescaledMollifier_nonneg hξ.le hφ_nn
  have h_eq1 := convolutionLp_sub_self_eq_integral hξ hφ_int f
  have hint_neg : Integrable (fun y ↦ rescaledMollifier φ ξ y • (nu.translateLp 2 (-y) f - f)) nu :=
    ((TauCeti.integrable_smul_translateLp (by norm_num) hk_int f).sub
      (hk_int.smul_const f)).congr (Eventually.of_forall fun y ↦ by
        dsimp only; rw [Pi.sub_apply, smul_sub])
  have h_pos_eq : (∫ y, rescaledMollifier φ ξ y • (nu.translateLp 2 y f - f) ∂nu) =
      ∫ y, rescaledMollifier φ ξ y • (nu.translateLp 2 (-y) f - f) ∂nu := by
    rw [← integral_neg_eq_self (fun y ↦ rescaledMollifier φ ξ y • (nu.translateLp 2 y f - f)) nu]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [rescaledMollifier_neg hφ_even])
  have hint_pos : Integrable (fun y ↦ rescaledMollifier φ ξ y • (nu.translateLp 2 y f - f)) nu := by
    simpa only [Function.comp_def, neg_neg, rescaledMollifier_neg hφ_even] using hint_neg.comp_neg
  have h_symm : (2 : ℝ) • (TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ) nu f - f) =
      ∫ y, rescaledMollifier φ ξ y •
        (nu.translateLp 2 (-y) f - (2 : ℝ) • f + nu.translateLp 2 y f) ∂nu := by
    rw [two_smul]
    conv_lhs => rhs; rw [h_eq1, ← h_pos_eq]
    conv_lhs => lhs; rw [h_eq1]
    rw [← integral_add hint_neg hint_pos]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [← smul_add]; congr 1; module)
  have h_eq2 : TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ) nu f - f =
      (1 / 2 : ℝ) • ∫ y, rescaledMollifier φ ξ y •
        (nu.translateLp 2 (-y) f - (2 : ℝ) • f + nu.translateLp 2 y f) ∂nu := by
    rw [← h_symm, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hint_m : Integrable (fun y ↦ ‖f''‖ * (‖y‖ ^ 2 * rescaledMollifier φ ξ y)) nu := by
    rw [hnu]
    exact (integrable_norm_pow_mul_rescaledMollifier 2 hξ hφ_nn hφ_supp hφ_int).const_mul ‖f''‖
  have h_hess : eLpNorm (fderiv ℝ (fderiv ℝ g)) 2 nu = ‖f''‖ₑ := by
    conv_rhs => rw [MeasureTheory.Lp.eNorm_def]
    exact eLpNorm_congr_norm_ae
      (((hg.fderiv_right (m := 1) (by simp)).continuous_fderiv
        one_ne_zero).aestronglyMeasurable)
      (Lp.aestronglyMeasurable f'') (hf''.mono fun x hx ↦ hx.symm)
  have h_mem_h : eLpNorm (fderiv ℝ (fderiv ℝ g)) 2 nu ≠ ⊤ := h_hess ▸ eNorm_ne_top
  rw [h_eq2, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le hint_m (Eventually.of_forall fun y ↦ ?_))
    (by positivity)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (hk_nn y)]
    have h_s : ContDiff ℝ (2 : WithTop ℕ∞) g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
    have h_tr := h_s.eLpNorm_comp_add_add_sub_sub_le_mul_eLpNorm_fderiv_fderiv
      (mu := nu) (p := 2) (by norm_num) y (-y)
    have hqmp_m := (measurePreserving_add_right nu (-y)).quasiMeasurePreserving
    have hqmp_p := (measurePreserving_add_right nu y).quasiMeasurePreserving
    have h_ae1 : ⇑(nu.translateLp 2 (-y) f - (2 : ℝ) • f + nu.translateLp 2 y f) =ᵐ[nu]
        fun x ↦ -(g (x + y + (-y)) - g (x + y) - (g (x + (-y)) - g x)) := by
      filter_upwards [Lp.coeFn_add (nu.translateLp 2 (-y) f - (2 : ℝ) • f) (nu.translateLp 2 y f),
        Lp.coeFn_sub (nu.translateLp 2 (-y) f) ((2 : ℝ) • f), Lp.coeFn_smul (2 : ℝ) f,
        Measure.coeFn_translateLp (mu := nu) (-y) f, Measure.coeFn_translateLp (mu := nu) y f,
        hqmp_m.ae_eq_comp hf, hqmp_p.ae_eq_comp hf, hf]
        with x ha hs hsm hm hp hfm hfp hx
      dsimp only [Function.comp_apply] at hm hp hfm hfp
      rw [ha, Pi.add_apply, hs, Pi.sub_apply, hsm, Pi.smul_apply, hm, hp, hfm, hfp, hx,
        add_neg_cancel_right]
      module
    have h_real : ‖nu.translateLp 2 (-y) f - (2 : ℝ) • f + nu.translateLp 2 y f‖ ≤
        ‖f''‖ * ‖y‖ ^ 2 := by
      rw [Lp.norm_def, eLpNorm_congr_ae h_ae1]
      rw [show (fun x ↦ -(g (x + y + -y) - g (x + y) - (g (x + -y) - g x))) =
        -(fun x ↦ g (x + y + -y) - g (x + y) - (g (x + -y) - g x)) from rfl, eLpNorm_neg]
      have h_r := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) h_mem_h)
        h_tr
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, h_hess] at h_r
      simp only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, norm_neg] at h_r
      rwa [← sq, mul_comm (‖y‖ ^ 2)] at h_r
    exact (mul_le_mul_of_nonneg_left h_real (hk_nn y)).trans_eq (by ring)
  · rw [integral_const_mul, hnu, rescaledMollifier_secondMoment hξ]; ring

private lemma norm_sub_radialMollifyWkp_of_step_bound {φ : E → ℝ} {ξ : ℝ} (A : ℝ) (hξ : 0 < ξ)
    (hφ_int : ∫ y, φ y = 1) (hA : 0 ≤ A) (m : ℕ) :
    ∀ (s k : ℕ) (hkd : m + 1 ≤ k) (hsk : m + 1 + s ≤ k)
      (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k),
      (‖TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) (TauCeti.Wkp.value k u) -
          TauCeti.Wkp.value k u‖ ≤
        A * ‖TauCeti.Wkp.iteratedGradient m (wkpLowerOrderL hkd u)‖) →
      (∀ (j : ℕ) (hj : m + 1 + j + 1 ≤ k),
        ‖TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
            ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
            (TauCeti.Wkp.iteratedGradient j (wkpLowerOrderL (by omega : j + 1 ≤ k) u)) -
            TauCeti.Wkp.iteratedGradient j (wkpLowerOrderL (by omega : j + 1 ≤ k) u)‖ ≤
          A * ‖TauCeti.Wkp.iteratedGradient (m + 1 + j) (wkpLowerOrderL hj u)‖) →
      ‖wkpLowerOrderL (by omega : s ≤ k) (radialMollifyWkp φ ξ k u - u)‖ ≤
        A * ‖wkpLowerOrderL hsk u‖
  | 0, k, hkd, hsk, u, h0, _ => by
    have h_val : ‖wkpLowerOrderL (by omega : 0 ≤ k) (radialMollifyWkp φ ξ k u - u)‖ =
        ‖TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) (TauCeti.Wkp.value k u) -
          TauCeti.Wkp.value k u‖ := by
      rw [← TauCeti.Wkp.value_zero (wkpLowerOrderL (by omega : 0 ≤ k) _),
        value_wkpLowerOrderL, ← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, value_radialMollifyWkp hξ hφ_int]
    rw [h_val]
    exact h0.trans (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_iteratedGradient_le m _) hA)
  | s + 1, k, hkd, hsk, u, h0, hs => by
    have ih := norm_sub_radialMollifyWkp_of_step_bound A hξ hφ_int hA m s k hkd
      (Nat.le_of_succ_le hsk) u h0 hs
    have hsq := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq s
      (wkpLowerOrderL (by omega : s + 1 ≤ k) (radialMollifyWkp φ ξ k u - u))
    have hlow : TauCeti.Wkp.lowerOrder s
        (wkpLowerOrderL (by omega : s + 1 ≤ k) (radialMollifyWkp φ ξ k u - u)) =
        wkpLowerOrderL (by omega : s ≤ k) (radialMollifyWkp φ ξ k u - u) := by
      apply TauCeti.Wkp.ext s
      rw [← TauCeti.Wkp.value_succ, value_wkpLowerOrderL, value_wkpLowerOrderL]
    have hgrad_eq : TauCeti.Wkp.iteratedGradient s
        (wkpLowerOrderL (by omega : s + 1 ≤ k) (radialMollifyWkp φ ξ k u - u)) =
        TauCeti.convolutionLp (by norm_num) (rescaledMollifier φ ξ)
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
          (TauCeti.Wkp.iteratedGradient s (wkpLowerOrderL (by omega : s + 1 ≤ k) u)) -
          TauCeti.Wkp.iteratedGradient s (wkpLowerOrderL (by omega : s + 1 ≤ k) u) := by
      rw [map_sub, wkpLowerOrderL_radialMollifyWkp hξ hφ_int, ← TauCeti.Wkp.iteratedGradientL_apply,
        map_sub, TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply,
        iteratedGradient_radialMollifyWkp hξ hφ_int]
    have hgrad_le := hs s hsk
    have hu_sq := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq
      (m + 1 + s) (wkpLowerOrderL hsk u)
    have hu_low : TauCeti.Wkp.lowerOrder (m + 1 + s) (wkpLowerOrderL hsk u) =
        wkpLowerOrderL (Nat.le_of_succ_le hsk) u := by
      apply TauCeti.Wkp.ext (m + 1 + s)
      rw [← TauCeti.Wkp.value_succ, value_wkpLowerOrderL, value_wkpLowerOrderL]
    rw [hu_low] at hu_sq
    have h1_sq : ‖TauCeti.Wkp.lowerOrder s
        (wkpLowerOrderL (by omega : s + 1 ≤ k) (radialMollifyWkp φ ξ k u - u))‖ ^ 2 ≤
        A ^ 2 * ‖wkpLowerOrderL (Nat.le_of_succ_le hsk) u‖ ^ 2 := by
      rw [hlow, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ih 2
    have h2_sq : ‖TauCeti.Wkp.iteratedGradient s
        (wkpLowerOrderL (by omega : s + 1 ≤ k) (radialMollifyWkp φ ξ k u - u))‖ ^ 2 ≤
        A ^ 2 * ‖TauCeti.Wkp.iteratedGradient (m + 1 + s) (wkpLowerOrderL hsk u)‖ ^ 2 := by
      rw [hgrad_eq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    have h_tot : ‖wkpLowerOrderL (by omega : s + 1 ≤ k) (radialMollifyWkp φ ξ k u - u)‖ ^ 2 ≤
        (A * ‖wkpLowerOrderL hsk u‖) ^ 2 := by
      rw [mul_pow, hu_sq]; nlinarith
    exact le_of_sq_le_sq h_tot (mul_nonneg hA (norm_nonneg _))

private lemma eLpNorm_radialMollification_value_sub_eq {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hφ_int : ∫ y, φ y = 1) (k : ℕ)
    (v : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    (eLpNorm (fun x ↦ radialMollification φ ξ (TauCeti.Wkp.value k v) x -
        TauCeti.Wkp.value k v x) 2 volume).toReal =
      ‖wkpLowerOrderL (Nat.zero_le k) (radialMollifyWkp φ ξ k v - v)‖ := by
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu : nu = volume := by simp [nu]
  have h_ae : (TauCeti.Wkp.value k (radialMollifyWkp φ ξ k v - v) : E → ℝ) =ᵐ[nu]
      fun x ↦ radialMollification φ ξ (TauCeti.Wkp.value k v) x - TauCeti.Wkp.value k v x := by
    rw [← TauCeti.Wkp.valueL_apply k, map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value k (radialMollifyWkp φ ξ k v))
        (TauCeti.Wkp.value k v),
      (value_radialMollifyWkp_ae hξ hφ_int k v).filter_mono (ae_mono (le_of_eq hnu))]
      with x hsub hval
    rw [hsub, Pi.sub_apply, hval]
  rw [← TauCeti.Wkp.value_zero (wkpLowerOrderL (Nat.zero_le k) _), value_wkpLowerOrderL]
  have h_lp : ∀ fn : E → ℝ, lpNorm fn 2 volume = lpNorm fn 2 nu := fun fn ↦ by rw [hnu]
  change lpNorm _ 2 volume = ‖TauCeti.Wkp.value k (radialMollifyWkp φ ξ k v - v)‖
  rw [h_lp, ← Lp.norm_eq_lpNorm_of_ae_eq h_ae]

private lemma wkp_le_of_contDiff_bound {k : ℕ} (g₁ g₂ : TauCeti.Wkp (volume : Measure E)
    (⊤ : Opens E) 2 k → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h_sm : ∀ (w : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) (f : E → ℝ),
      ContDiff ℝ ∞ f →
      (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] f → g₁ w ≤ g₂ w)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) : g₁ u ≤ g₂ u := by
  have h_sub : {w : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k | ∃ f : E → ℝ,
      ContDiff ℝ ∞ f ∧ (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
        f} ⊆ {w | g₁ w ≤ g₂ w} := fun w ⟨f, hf, hwf⟩ ↦ h_sm w f hf hwf
  exact (closure_minimal h_sub (isClosed_le hg₁ hg₂))
    ((TauCeti.Wkp.dense_contDiff_representatives (mu := (volume : Measure E)) (p := 2)
      (by norm_num) k).closure_eq ▸ mem_univ u)

private lemma value_extendByZero_ae {Omega : Opens E} {k : ℕ}
    {u : TauCeti.Wkp (volume : Measure E) Omega 2 k}
    (hu : u ∈ TauCeti.wkp0Submodule volume Omega 2 k) :
    (TauCeti.Wkp.value k (TauCeti.Wkp0.extendByZeroₗᵢ (le_top : Omega ≤ ⊤) k ⟨u, hu⟩ :
      TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) : E → ℝ) =ᵐ[volume]
      (Omega : Set E).indicator (TauCeti.Wkp.value k u) := by
  have h := TauCeti.Wkp0.value_extendByZeroₗᵢ (mu := volume) (le_top : Omega ≤ ⊤) k ⟨u, hu⟩
  have h_coe := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
    Omega.isOpen.measurableSet.nullMeasurableSet (subset_univ _) (TauCeti.Wkp.value k u)
  rw [congrArg (fun f : Lp ℝ 2 _ ↦ (f : E → ℝ)) h]
  simpa only [Opens.coe_top, Measure.restrict_univ] using h_coe

/-- Quantitative $O(\xi)$ $L^2$-mollification rate for $u \in W^{1,2}(E)$:
$\|\varphi_\xi \star u - u\|_{L^2(E)} \le M_1(\varphi)\,\xi\,\|\nabla u\|_{L^2(E)}$. -/
theorem eLpNorm_radialMollification_sub_le_of_w1p {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1)
    (u : TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2) :
    (eLpNorm (fun x ↦ radialMollification φ ξ (TauCeti.W1p.value u) x -
        TauCeti.W1p.value u x) 2 volume).toReal ≤
      mollifierFirstMoment φ * ξ * ‖TauCeti.W1p.gradient u‖ := by
  let u1 : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 1 := u
  rw [show TauCeti.W1p.value u = TauCeti.Wkp.value 1 u1 from (TauCeti.Wkp.value_one u1).symm,
    eLpNorm_radialMollification_value_sub_eq hξ hφ_int 1 u1,
    show ‖TauCeti.W1p.gradient u‖ = ‖TauCeti.Wkp.iteratedGradientL 0 u1‖ by
      rw [TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradient_zero]]
  refine wkp_le_of_contDiff_bound
    (fun w ↦ ‖wkpLowerOrderL (Nat.zero_le 1) (radialMollifyWkp φ ξ 1 w - w)‖)
    (fun w ↦ mollifierFirstMoment φ * ξ *
      ‖TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 0 w‖)
    (((wkpLowerOrderL (Nat.zero_le 1)).continuous.comp
      ((radialMollifyWkpL hξ hφ_nn hφ_int 1).continuous.sub continuous_id)).norm)
    (continuous_const.mul
      (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 0).continuous.norm)
    (fun w f hf hwf ↦ ?_) u1
  rw [← TauCeti.Wkp.value_zero (wkpLowerOrderL (Nat.zero_le 1) _), value_wkpLowerOrderL,
    ← TauCeti.Wkp.valueL_apply 1 (radialMollifyWkp φ ξ 1 w - w), map_sub, TauCeti.Wkp.valueL_apply,
    TauCeti.Wkp.valueL_apply, value_radialMollifyWkp hξ hφ_int, TauCeti.Wkp.iteratedGradientL_apply]
  exact norm_convolutionLp_sub_le_firstMoment_of_contDiff hξ hφ_nn hφ_supp hφ_int hf _ _ hwf
    ((TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w (hf.of_le (by simp)).contDiffOn
      hwf).mono fun x hx ↦ by rw [hx, TauCeti.norm_iteratedGradientChain, norm_iteratedFDeriv_one])

/-- Quantitative $O(\xi^2)$ $L^2$-mollification rate for even kernels and $u \in W^{2,2}(E)$:
$\|\varphi_\xi \star u - u\|_{L^2(E)} \le \frac{1}{2}\,M_2(\varphi)\,\xi^2\,\|D^2 u\|_{L^2(E)}$. -/
theorem eLpNorm_radialMollification_sub_le_of_w2p {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1)
    (hφ_even : ∀ y, φ (-y) = φ y)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 2) :
    (eLpNorm (fun x ↦ radialMollification φ ξ (TauCeti.Wkp.value 2 u) x -
        TauCeti.Wkp.value 2 u x) 2 volume).toReal ≤
      (1 / 2) * mollifierSecondMoment φ * ξ ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rw [eLpNorm_radialMollification_value_sub_eq hξ hφ_int 2 u, ← TauCeti.Wkp.iteratedGradientL_apply]
  refine wkp_le_of_contDiff_bound
    (fun w ↦ ‖wkpLowerOrderL (Nat.zero_le 2) (radialMollifyWkp φ ξ 2 w - w)‖)
    (fun w ↦ (1 / 2) * mollifierSecondMoment φ * ξ ^ 2 *
      ‖TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 1 w‖)
    (((wkpLowerOrderL (Nat.zero_le 2)).continuous.comp
      ((radialMollifyWkpL hξ hφ_nn hφ_int 2).continuous.sub continuous_id)).norm)
    (continuous_const.mul
      (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 1).continuous.norm)
    (fun w f hf hwf ↦ ?_) u
  rw [← TauCeti.Wkp.value_zero (wkpLowerOrderL (Nat.zero_le 2) _), value_wkpLowerOrderL,
    ← TauCeti.Wkp.valueL_apply 2 (radialMollifyWkp φ ξ 2 w - w), map_sub, TauCeti.Wkp.valueL_apply,
    TauCeti.Wkp.valueL_apply, value_radialMollifyWkp hξ hφ_int, TauCeti.Wkp.iteratedGradientL_apply]
  exact norm_convolutionLp_sub_le_secondMoment_of_contDiff hξ hφ_nn hφ_supp hφ_int hφ_even hf _ _
    hwf ((TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w (hf.of_le (by simp)).contDiffOn
      hwf).mono fun x hx ↦ by
        rw [hx, TauCeti.norm_iteratedGradientChain, ← norm_iteratedFDeriv_fderiv (n := 1),
          norm_iteratedFDeriv_one])

/-- Quantitative whole-space Sobolev mollification rate $W^{k,2}(E) \to W^{s,2}(E)$ ($s \le k$):
$\|u^\xi - u\|_{W^{s,2}(E)} \le 2\,\xi^{\min(k - s, 2)}\,\|u\|_{W^{k,2}(E)}$ for even unit-mass
nonnegative kernels supported in $B_1(0)$. -/
theorem norm_sub_radialMollify_wkp_le {k s : ℕ} (hsk : s ≤ k) {φ : E → ℝ} {ξ : ℝ}
    (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y, φ y = 1) (hφ_even : ∀ y, φ (-y) = φ y)
    (u : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k) :
    ‖wkpLowerOrderL hsk (radialMollifyWkp φ ξ k u - u)‖ ≤ 2 * ξ ^ min (k - s) 2 * ‖u‖ := by
  refine wkp_le_of_contDiff_bound
    (fun w ↦ ‖wkpLowerOrderL hsk (radialMollifyWkp φ ξ k w - w)‖)
    (fun w ↦ 2 * ξ ^ min (k - s) 2 * ‖w‖)
    (((wkpLowerOrderL hsk).continuous.comp
      ((radialMollifyWkpL hξ hφ_nn hφ_int k).continuous.sub continuous_id)).norm)
    (continuous_const.mul continuous_norm) (fun w f hf hwf ↦ ?_) u
  by_cases h0 : k - s = 0
  · rw [show min (k - s) 2 = 0 by omega, pow_zero, mul_one, two_mul]
    exact (norm_wkpLowerOrderL_le hsk _).trans ((norm_sub_le _ _).trans
      (add_le_add (norm_radialMollifyWkp_le hξ hφ_nn hφ_int k w) le_rfl))
  · by_cases h1 : k - s = 1
    · have hs1 : 0 + 1 + s ≤ k := by omega
      rw [show min (k - s) 2 = 1 by omega, pow_one]
      have h_step := norm_sub_radialMollifyWkp_of_step_bound (mollifierFirstMoment φ * ξ)
        hξ hφ_int (mul_nonneg (mollifierFirstMoment_nonneg hφ_nn) hξ.le) 0 s k (by omega) hs1 w
        (norm_convolutionLp_sub_le_firstMoment_of_contDiff hξ hφ_nn hφ_supp hφ_int hf _ _ hwf
          ((TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (wkpLowerOrderL (by omega : 1 ≤ k) w)
            (hf.of_le (by simp)).contDiffOn (by rw [value_wkpLowerOrderL]; exact hwf)).mono
              fun x hx ↦ by rw [hx, TauCeti.norm_iteratedGradientChain, norm_iteratedFDeriv_one]))
        (fun j hj ↦ norm_convolutionLp_sub_le_firstMoment_of_contDiff hξ hφ_nn hφ_supp hφ_int
          (contDiff_iff_contDiffAt.mpr fun x ↦
            TauCeti.contDiffAt_iteratedGradientChain hf.contDiffAt j (by simp)) _ _
          (TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn j
            (wkpLowerOrderL (by omega : j + 1 ≤ k) w) (hf.of_le (by simp)).contDiffOn
            (by rw [value_wkpLowerOrderL]; exact hwf))
          ((TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn (0 + 1 + j) (wkpLowerOrderL hj w)
            (hf.of_le (by simp)).contDiffOn (by rw [value_wkpLowerOrderL]; exact hwf)).mono
              fun x hx ↦ by
                rw [hx, show 0 + 1 + j = j + 1 by omega, TauCeti.iteratedGradientChain_succ]))
      exact h_step.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        ((mollifierFirstMoment_le_one hφ_nn hφ_supp hφ_int).trans one_le_two) hξ.le)
        (norm_wkpLowerOrderL_le hs1 w) (norm_nonneg _) (by positivity))
    · have hs2 : 1 + 1 + s ≤ k := by omega
      rw [show min (k - s) 2 = 2 by omega]
      have h_step := norm_sub_radialMollifyWkp_of_step_bound
        ((1 / 2) * mollifierSecondMoment φ * ξ ^ 2) hξ hφ_int
        (mul_nonneg (mul_nonneg (by positivity) (mollifierSecondMoment_nonneg hφ_nn))
          (sq_nonneg ξ)) 1 s k (by omega) hs2 w
        (norm_convolutionLp_sub_le_secondMoment_of_contDiff hξ hφ_nn hφ_supp hφ_int hφ_even hf _ _
          hwf ((TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1
            (wkpLowerOrderL (by omega : 2 ≤ k) w) (hf.of_le (by simp)).contDiffOn
            (by rw [value_wkpLowerOrderL]; exact hwf)).mono fun x hx ↦ by
              rw [hx, TauCeti.norm_iteratedGradientChain, ← norm_iteratedFDeriv_fderiv (n := 1),
                norm_iteratedFDeriv_one]))
        (fun j hj ↦ norm_convolutionLp_sub_le_secondMoment_of_contDiff hξ hφ_nn hφ_supp hφ_int
          hφ_even (contDiff_iff_contDiffAt.mpr fun x ↦
            TauCeti.contDiffAt_iteratedGradientChain hf.contDiffAt j (by simp)) _ _
          (TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn j
            (wkpLowerOrderL (by omega : j + 1 ≤ k) w) (hf.of_le (by simp)).contDiffOn
            (by rw [value_wkpLowerOrderL]; exact hwf))
          ((TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn (1 + 1 + j) (wkpLowerOrderL hj w)
            (hf.of_le (by simp)).contDiffOn (by rw [value_wkpLowerOrderL]; exact hwf)).mono
              fun x hx ↦ by
                rw [hx, show 1 + 1 + j = (j + 1) + 1 by omega, TauCeti.iteratedGradientChain_succ,
                  TauCeti.iteratedGradientChain_succ]))
      have hc2 : (1 / 2) * mollifierSecondMoment φ ≤ 2 := by
        linarith [mollifierSecondMoment_le_one hφ_nn hφ_supp hφ_int]
      exact h_step.trans (mul_le_mul (mul_le_mul_of_nonneg_right hc2 (sq_nonneg ξ))
        (norm_wkpLowerOrderL_le hs2 w) (norm_nonneg _) (by positivity))

/-- Zero-boundary $W_0^{k,2}(\Omega) \to W^{s,2}(E)$ and $W^{s,2}(\Omega)$ mollification rates via
zero extension (`TauCeti.wkp0Submodule`): extending $u \in W_0^{k,2}(\Omega)$ by zero gives a
$W^{k,2}(E)$ element whose mollification has value `MeasureTheory.domainMollify` a.e., satisfies
the $O(\xi^{\min(k - s, 2)})$ error bound on $E$, and restricts to $\Omega$ with the same rate. -/
theorem norm_sub_domainMollify_wkp_le_of_mem_wkp0Submodule {Omega : Opens E} {k s : ℕ}
    (hsk : s ≤ k) {φ : E → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y, φ y = 1)
    (hφ_even : ∀ y, φ (-y) = φ y) {u : TauCeti.Wkp (volume : Measure E) Omega 2 k}
    (hu : u ∈ TauCeti.wkp0Submodule volume Omega 2 k) :
    let uExt : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k :=
      TauCeti.Wkp0.extendByZeroₗᵢ (le_top : Omega ≤ ⊤) k ⟨u, hu⟩
    (TauCeti.Wkp.value k (radialMollifyWkp φ ξ k uExt) : E → ℝ) =ᵐ[volume]
        domainMollify (Omega : Set E) φ ξ (TauCeti.Wkp.value k u) ∧
      ‖wkpLowerOrderL hsk (radialMollifyWkp φ ξ k uExt - uExt)‖ ≤
        2 * ξ ^ min (k - s) 2 * ‖u‖ ∧
      ‖TauCeti.Wkp.restrictL (le_top : Omega ≤ ⊤) s
          (wkpLowerOrderL hsk (radialMollifyWkp φ ξ k uExt)) - wkpLowerOrderL hsk u‖ ≤
        2 * ξ ^ min (k - s) 2 * ‖u‖ := by
  intro uExt
  have hu_ae := value_extendByZero_ae hu
  have h_moll_eq : radialMollification φ ξ (TauCeti.Wkp.value k uExt) =
      domainMollify (Omega : Set E) φ ξ (TauCeti.Wkp.value k u) := by
    ext x; rw [domainMollify_apply, radialMollification_apply, radialMollification_apply]
    exact integral_congr_ae ((((Measure.measurePreserving_sub_left (volume : Measure E)
      x).quasiMeasurePreserving).ae hu_ae).mono fun y hy ↦ by dsimp only; rw [hy])
  have h_whole := (norm_sub_radialMollify_wkp_le hsk hξ hφ_nn hφ_supp hφ_int hφ_even
    uExt).trans_eq (congrArg (2 * ξ ^ min (k - s) 2 * ·)
      ((TauCeti.Wkp0.extendByZeroₗᵢ (le_top : Omega ≤ ⊤) k).norm_map ⟨u, hu⟩))
  refine ⟨(value_radialMollifyWkp_ae hξ hφ_int k uExt).trans (EventuallyEq.of_eq h_moll_eq),
    h_whole, ?_⟩
  have h_res_ext : TauCeti.Wkp.restrictL (le_top : Omega ≤ ⊤) s (wkpLowerOrderL hsk uExt) =
      wkpLowerOrderL hsk u := by
    apply TauCeti.Wkp.ext s; apply Lp.ext
    have h1 := TauCeti.Wkp.value_restrictL_ae (le_top : Omega ≤ ⊤) s (wkpLowerOrderL hsk uExt)
    rw [value_wkpLowerOrderL] at h1 ⊢
    filter_upwards [h1, ae_restrict_of_ae hu_ae, ae_restrict_mem Omega.isOpen.measurableSet]
      with x hx1 hx hxO
    rw [hx1, hx, Set.indicator_of_mem hxO]
  rw [← h_res_ext, ← map_sub, ← map_sub]
  exact (TauCeti.Wkp.norm_restrictL_le (mu := volume) (le_top : Omega ≤ ⊤) s _).trans h_whole

/-- Quantitative interior $W^{k,2}(\Omega) \to W^{s,2}(U)$ mollification rate on any open
subdomain $U$ compactly contained in $\Omega$ ($\overline{U}$ compact and $\overline{U} \subseteq
\Omega$): there exist a scale threshold $\xi_0 > 0$ and a constant $C \ge 0$ depending only on
$(\Omega, U, k)$ such that for every $0 < \xi < \xi_0$, every even unit-mass nonnegative
mollifier $\varphi$ supported in $B_1(0)$, and every $u \in W^{k,2}(\Omega)$, the zero-extension
mollification `MeasureTheory.domainMollify` represents an element $u_\xi \in W^{k,2}(U)$ satisfying
$\|u_\xi - u|_{U}\|_{W^{s,2}(U)} \le C\,\xi^{\min(k - s, 2)}\,\|u\|_{W^{k,2}(\Omega)}$. -/
theorem exists_domainMollify_wkp_interior_rate {Omega U : Opens E}
    (hUc : IsCompact (closure (U : Set E))) (hUO : closure (U : Set E) ⊆ Omega)
    {k s : ℕ} (hsk : s ≤ k) :
    ∃ (ξ₀ C : ℝ), 0 < ξ₀ ∧ 0 ≤ C ∧
      ∀ {φ : E → ℝ} {ξ : ℝ}, 0 < ξ → ξ < ξ₀ →
        (∀ y, 0 ≤ φ y) → (∀ y : E, 1 ≤ ‖y‖ → φ y = 0) → ∫ y, φ y = 1 →
        (∀ y, φ (-y) = φ y) →
        ∀ u : TauCeti.Wkp (volume : Measure E) Omega 2 k,
          ∃ u_ξ : TauCeti.Wkp (volume : Measure E) U 2 k,
            (TauCeti.Wkp.value k u_ξ : E → ℝ) =ᵐ[volume.restrict U]
                domainMollify (Omega : Set E) φ ξ (TauCeti.Wkp.value k u) ∧
              ‖wkpLowerOrderL hsk (u_ξ -
                  TauCeti.Wkp.restrictL (subset_closure.trans hUO) k u)‖ ≤
                C * ξ ^ min (k - s) 2 * ‖u‖ := by
  obtain ⟨V_set, hVo, hUV, hVcl, hVc⟩ :=
    exists_open_between_and_isCompact_closure hUc Omega.isOpen hUO
  let V : Opens E := ⟨V_set, hVo⟩
  have hUV_le : U ≤ V := subset_closure.trans hUV
  have hVO_le : V ≤ Omega := subset_closure.trans hVcl
  obtain ⟨W_set, hWo, hVW, hWcl, hWc⟩ :=
    exists_open_between_and_isCompact_closure hVc Omega.isOpen hVcl
  let W : Opens E := ⟨W_set, hWo⟩
  have hWc' : IsCompact (closure (W : Set E)) := hWc
  have hVW_le : V ≤ W := subset_closure.trans hVW
  have hWO_le : W ≤ Omega := subset_closure.trans hWcl
  obtain ⟨ξ₀, hξ₀, hcth⟩ := hUc.exists_cthickening_subset_open hVo hUV
  obtain ⟨ζ, hζ_diff, -, hζ_one, hζ_cpt, hζ_tsupp⟩ := hVc.exists_contDiff_cutoff hWo hVW
  let M_ζ := TauCeti.Wkp.contDiffOnSMulL (mu := volume) (Omega := W) (p := 2) uniqueDiffOn_univ
    hWc' (subset_univ _) k hζ_diff.contDiffOn
  let L : TauCeti.Wkp (volume : Measure E) Omega 2 k →L[ℝ]
      TauCeti.Wkp (volume : Measure E) W 2 k := M_ζ.comp (TauCeti.Wkp.restrictL hWO_le k)
  refine ⟨ξ₀, 2 * ‖L‖, hξ₀, mul_nonneg zero_le_two (norm_nonneg L), ?_⟩
  intro φ ξ hξ hξ_lt hφ_nn hφ_supp hφ_int hφ_even u
  have huW_mem : L u ∈ TauCeti.wkp0Submodule volume W 2 k := by
    obtain ⟨v, hv_mem, hv_ae⟩ := TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul
      (mu := volume) (Omega := W) (p := 2) (by norm_num) hζ_diff hζ_cpt hζ_tsupp k
      (TauCeti.Wkp.restrictL hWO_le k u)
    have h_mul := TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := W) uniqueDiffOn_univ hWc'
      (subset_univ _) k hζ_diff.contDiffOn (TauCeti.Wkp.restrictL hWO_le k u)
    exact (TauCeti.Wkp.ext k (Lp.ext (h_mul.trans hv_ae.symm)) : L u = v) ▸ hv_mem
  have h_wkp0 := norm_sub_domainMollify_wkp_le_of_mem_wkp0Submodule (Omega := W) hsk hξ hφ_nn
    hφ_supp hφ_int hφ_even huW_mem
  let uExt : TauCeti.Wkp (volume : Measure E) (⊤ : Opens E) 2 k :=
    TauCeti.Wkp0.extendByZeroₗᵢ (le_top : W ≤ ⊤) k ⟨L u, huW_mem⟩
  let u_ξ : TauCeti.Wkp (volume : Measure E) U 2 k :=
    TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) k (radialMollifyWkp φ ξ k uExt)
  have h_ae_W : (TauCeti.Wkp.value k (L u) : E → ℝ) =ᵐ[volume.restrict V]
      TauCeti.Wkp.value k u := by
    have h_mul := TauCeti.Wkp.value_contDiffOnSMulL_ae (Omega := W) uniqueDiffOn_univ hWc'
      (subset_univ _) k hζ_diff.contDiffOn (TauCeti.Wkp.restrictL hWO_le k u)
    have h1 := h_mul.filter_mono (ae_mono (Measure.restrict_mono hVW_le le_rfl))
    have h2 := (TauCeti.Wkp.value_restrictL_ae hWO_le k u).filter_mono
      (ae_mono (Measure.restrict_mono hVW_le le_rfl))
    filter_upwards [h1, h2, ae_restrict_mem V.isOpen.measurableSet] with z hz1 hz2 hzV
    have hζ1 : ζ z = 1 := interior_subset (hζ_one (subset_closure hzV))
    change TauCeti.Wkp.value k (M_ζ (TauCeti.Wkp.restrictL hWO_le k u)) z = _
    rw [hz1, hζ1, one_mul, hz2]
  have h_ind_eq_V : ∀ᵐ z ∂volume, z ∈ (V : Set E) →
      (W : Set E).indicator (TauCeti.Wkp.value k (L u)) z =
        (Omega : Set E).indicator (TauCeti.Wkp.value k u) z := by
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp h_ae_W] with z hz hzV
    rw [Set.indicator_of_mem (hVW_le hzV), Set.indicator_of_mem (hVO_le hzV), hz hzV]
  have h_moll_U : ∀ x ∈ (U : Set E),
      domainMollify (W : Set E) φ ξ (TauCeti.Wkp.value k (L u)) x =
        domainMollify (Omega : Set E) φ ξ (TauCeti.Wkp.value k u) x := by
    intro x hxU
    rw [domainMollify_apply, domainMollify_apply, radialMollification_apply,
      radialMollification_apply]
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [hqmp.ae h_ind_eq_V] with y hy
    by_cases hy_norm : ‖y‖ < ξ
    · have hx_sub_V : x - y ∈ (V : Set E) := by
        refine hcth (mem_cthickening_of_dist_le (x - y) x ξ₀ (closure (U : Set E))
          (subset_closure hxU) ?_)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hy_norm.le.trans hξ_lt.le
      exact congrArg (· * rescaledMollifier φ ξ y) (hy hx_sub_V)
    · push Not at hy_norm
      have hz := rescaledMollifier_eq_zero_of_le_norm hξ hφ_supp hy_norm
      exact (mul_eq_zero_of_right _ hz).trans (mul_eq_zero_of_right _ hz).symm
  have h_val_uξ : (TauCeti.Wkp.value k u_ξ : E → ℝ) =ᵐ[volume.restrict U]
      domainMollify (Omega : Set E) φ ξ (TauCeti.Wkp.value k u) := by
    refine (TauCeti.Wkp.value_restrictL_ae (le_top : U ≤ ⊤) k _).trans ?_
    filter_upwards [ae_restrict_of_ae h_wkp0.1, ae_restrict_mem U.isOpen.measurableSet]
      with x hx hxU
    rw [hx, h_moll_U x hxU]
  have h_res_eq : TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) k uExt =
      TauCeti.Wkp.restrictL (subset_closure.trans hUO) k u := by
    apply TauCeti.Wkp.ext k; apply Lp.ext
    refine (TauCeti.Wkp.value_restrictL_ae (le_top : U ≤ ⊤) k uExt).trans ?_
    refine (?_ : _ =ᵐ[volume.restrict U] TauCeti.Wkp.value k u).trans
      (TauCeti.Wkp.value_restrictL_ae (subset_closure.trans hUO) k u).symm
    filter_upwards [ae_restrict_of_ae (value_extendByZero_ae huW_mem),
      ae_restrict_of_ae h_ind_eq_V, ae_restrict_mem U.isOpen.measurableSet] with x hxe hx hxU
    rw [hxe, hx (hUV_le hxU), Set.indicator_of_mem ((subset_closure.trans hUO) hxU)]
  refine ⟨u_ξ, h_val_uξ, ?_⟩
  have h_sub_eq : wkpLowerOrderL hsk (u_ξ -
      TauCeti.Wkp.restrictL (subset_closure.trans hUO) k u) =
      TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) s
        (wkpLowerOrderL hsk (radialMollifyWkp φ ξ k uExt - uExt)) := by
    rw [← h_res_eq, ← map_sub, wkpLowerOrderL_restrictL]
  rw [h_sub_eq]
  calc ‖TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) s
          (wkpLowerOrderL hsk (radialMollifyWkp φ ξ k uExt - uExt))‖
      ≤ ‖wkpLowerOrderL hsk (radialMollifyWkp φ ξ k uExt - uExt)‖ :=
        TauCeti.Wkp.norm_restrictL_le (mu := volume) (le_top : U ≤ ⊤) s _
    _ ≤ 2 * ξ ^ min (k - s) 2 * ‖L u‖ := h_wkp0.2.1
    _ ≤ 2 * ξ ^ min (k - s) 2 * (‖L‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm u) (by positivity)
    _ = 2 * ‖L‖ * ξ ^ min (k - s) 2 * ‖u‖ := by ring

end WkpOperators

/-! ### Section 3: Sharpness counterexamples — boundary obstruction and moment saturation -/

section Sharpness

/-- Boundary mismatch obstruction on $\Omega = (0, 1)$: for the constant function
$u \equiv 1 \in C^\infty(\overline{\Omega}) \cap W^{1,2}(\Omega)$ with non-zero boundary trace,
the zero-extension mollification against `MeasureTheory.normalizedRadialBump` loses the interior
$O(\xi)$ rate globally on $\Omega$, satisfying
$\|u^\xi - u\|_{L^2(\Omega)} \ge c_0\,\xi^{1/2}$ for all $0 < \xi \le \frac{1}{2}$ with an
explicit strictly positive constant $c_0 > 0$. -/
theorem exists_boundary_obstruction_domainMollify :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) (1 / 2),
        c₀ * Real.sqrt ξ ≤
          (eLpNorm (fun x : ℝ ↦
              domainMollify (Ioo (0 : ℝ) 1) normalizedRadialBump ξ (fun _ ↦ 1) x - 1) 2
            (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by
  let φ : ℝ → ℝ := normalizedRadialBump
  have hφ_cont : Continuous φ := (contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
  have hφ_nn : ∀ y, 0 ≤ φ y := normalizedRadialBump_nonneg
  have hφ_int : ∫ y : ℝ, φ y = 1 := integral_normalizedRadialBump
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (hφ_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds normalizedRadialBump_pos_at_zero))
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let y₀ : ℝ := (4 / 3) * δ
  have hy₀_Ioi : y₀ ∈ Ioi δ := by rw [mem_Ioi]; dsimp only [y₀]; linarith
  have hy₀_ball : y₀ ∈ ball (0 : ℝ) r := by
    rw [Real.ball_eq_Ioo, mem_Ioo]
    have h1 : δ ≤ r / 2 := min_le_left _ _
    constructor <;> dsimp only [y₀] <;> linarith
  have hy₀_pos : 0 < φ y₀ := hr_ball hy₀_ball
  let α : ℝ := ∫ w in Ioi δ, φ w
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hφ_nn)
      (integrable_of_integral_eq_one hφ_int).integrableOn]
    have h_open : IsOpen (Function.support φ ∩ Ioi δ) :=
      hφ_cont.isOpen_support.inter isOpen_Ioi
    exact h_open.measure_pos volume ⟨y₀, hy₀_pos.ne', hy₀_Ioi⟩
  refine ⟨α * Real.sqrt δ, mul_pos hα_pos (Real.sqrt_pos.mpr hδ_pos), ?_⟩
  intro ξ ⟨hξ_pos, hξ_le⟩
  have h_pt : ∀ x ∈ Ioo (0 : ℝ) (δ * ξ),
      α ≤ 1 - domainMollify (Ioo (0 : ℝ) 1) φ ξ (fun _ ↦ 1) x := by
    intro x ⟨hx0, hxδ⟩
    have hk_int : Integrable (rescaledMollifier φ ξ) volume :=
      integrable_rescaledMollifier hξ_pos (integrable_of_integral_eq_one hφ_int)
    have hk_one : ∫ y, rescaledMollifier φ ξ y = 1 :=
      (integral_rescaledMollifier hξ_pos).trans hφ_int
    have hk_nn : ∀ y, 0 ≤ rescaledMollifier φ ξ y := rescaledMollifier_nonneg hξ_pos.le hφ_nn
    have h_dom : domainMollify (Ioo (0 : ℝ) 1) φ ξ (fun _ ↦ 1) x =
        ∫ y in Ioo (x - 1) x, rescaledMollifier φ ξ y := by
      rw [domainMollify_apply, radialMollification_apply, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ Ioo (x - 1) x
      · have hxy : x - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy, one_mul]
      · have hxy : x - y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy, zero_mul]
    have h_compl : 1 - ∫ y in Ioo (x - 1) x, rescaledMollifier φ ξ y =
        ∫ y in (Ioo (x - 1) x)ᶜ, rescaledMollifier φ ξ y := by
      have h_add := integral_add_compl (s := Ioo (x - 1) x) measurableSet_Ioo hk_int
      linarith
    have h_sub_Ioi : Ioi (δ * ξ) ⊆ (Ioo (x - 1) x)ᶜ := fun y hy ↦ by
      rw [mem_compl_iff, mem_Ioo]; intro h; linarith [mem_Ioi.mp hy, h.2]
    have h_scale : ∫ y in Ioi (δ * ξ), rescaledMollifier φ ξ y = α := by
      have h_eq : ∀ y : ℝ, (Ioi (δ * ξ)).indicator (rescaledMollifier φ ξ) y =
          ξ⁻¹ * (Ioi δ).indicator φ (ξ⁻¹ * y) := fun y ↦ by
        by_cases hy : δ * ξ < y
        · have hy' : δ < ξ⁻¹ * y := by rwa [lt_inv_mul_iff₀ hξ_pos, mul_comm]
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', rescaledMollifier_apply,
            Module.finrank_self, Nat.cast_one, Real.rpow_neg_one, smul_eq_mul]
        · have hy' : ¬(δ < ξ⁻¹ * y) := by rw [lt_inv_mul_iff₀ hξ_pos, mul_comm]; exact hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', mul_zero]
      rw [← integral_indicator measurableSet_Ioi, integral_congr_ae (Eventually.of_forall h_eq),
        integral_const_mul, Measure.integral_comp_mul_left (fun w ↦ (Ioi δ).indicator φ w) ξ⁻¹,
        inv_inv, abs_of_pos hξ_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hξ_pos.ne',
        one_mul, integral_indicator measurableSet_Ioi]
    rw [h_dom, h_compl, ← h_scale]
    exact setIntegral_mono_set hk_int.integrableOn (Eventually.of_forall hk_nn)
      (Eventually.of_forall h_sub_Ioi)
  have h_sub_dom : Ioo (0 : ℝ) (δ * ξ) ⊆ Ioo (0 : ℝ) 1 := fun x ⟨hx0, hxδ⟩ ↦
    ⟨hx0, by nlinarith⟩
  have hu_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [memLp_const_iff (by norm_num) (by norm_num)]; exact Or.inr (by simp [Real.volume_Ioo])
  have hm_err : MemLp
      (fun x : ℝ ↦ domainMollify (Ioo (0 : ℝ) 1) φ ξ (fun _ ↦ 1) x - 1) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_iff.mpr ((eLpNorm_domainMollify_restrict_le hξ_pos hφ_nn hφ_int measurableSet_Ioo
      _).trans_lt hu_mem.eLpNorm_lt_top)).sub hu_mem
  have h_lower_enn : ENNReal.ofReal (α * Real.sqrt (δ * ξ)) ≤
      eLpNorm (fun x : ℝ ↦ domainMollify (Ioo (0 : ℝ) 1) φ ξ (fun _ ↦ 1) x - 1) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
    calc ENNReal.ofReal (α * Real.sqrt (δ * ξ))
        = eLpNorm (fun _ : ℝ ↦ α) 2 (volume.restrict (Ioo (0 : ℝ) (δ * ξ))) := by
          rw [eLpNorm_const' α (by norm_num) (by norm_num), Measure.restrict_apply_univ,
            Real.volume_Ioo, sub_zero, Real.eNorm_of_nonneg hα_pos.le, ENNReal.toReal_ofNat,
            ENNReal.ofReal_mul hα_pos.le, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hδ_pos.le hξ_pos.le) (by positivity)]
      _ ≤ eLpNorm (fun x : ℝ ↦ domainMollify (Ioo (0 : ℝ) 1) φ ξ (fun _ ↦ 1) x - 1) 2
            (volume.restrict (Ioo (0 : ℝ) (δ * ξ))) := by
          refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Real.norm_of_nonneg hα_pos.le, Real.norm_eq_abs, abs_sub_comm]
          exact (h_pt x hx).trans (le_abs_self _)
      _ ≤ eLpNorm (fun x : ℝ ↦ domainMollify (Ioo (0 : ℝ) 1) φ ξ (fun _ ↦ 1) x - 1) 2
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono h_sub_dom le_rfl)
  have h_real := ENNReal.toReal_mono hm_err.eLpNorm_ne_top h_lower_enn
  rwa [ENNReal.toReal_ofReal (mul_nonneg hα_pos.le (Real.sqrt_nonneg _)),
    Real.sqrt_mul hδ_pos.le, ← mul_assoc] at h_real

/-- Second-order moment saturation on $\mathbb{R}$: there exists a nonzero compactly supported
smooth function $f \in C_c^\infty(\mathbb{R})$ such that for every scale $0 < \xi \le \frac{1}{2}$,
radial mollification against the positive even kernel `MeasureTheory.normalizedRadialBump` cannot
converge faster than $O(\xi^2)$ in $L^2(\mathbb{R})$, satisfying
$\|f^\xi - f\|_{L^2(\mathbb{R})} \ge c_1\,\xi^2$ with an explicit positive constant $c_1 > 0$. -/
theorem exists_moment_saturation_lower_bound :
    ∃ (f : ℝ → ℝ) (c₁ : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < c₁ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) (1 / 2),
        c₁ * ξ ^ 2 ≤
          (eLpNorm (fun x : ℝ ↦ radialMollification normalizedRadialBump ξ f x - f x) 2
            volume).toReal := by
  obtain ⟨χ, hχ_diff, -, hχ_one_int, hχ_cpt, -⟩ :=
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_contDiff_cutoff isOpen_Ioo
      (Icc_subset_Ioo (by norm_num) (by norm_num) : Icc (-2 : ℝ) 2 ⊆ Ioo (-3 : ℝ) 3)
  have hχ_one : ∀ x ∈ Icc (-2 : ℝ) 2, χ x = 1 := fun x hx ↦ interior_subset (hχ_one_int hx)
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * χ x
  have hf_diff : ContDiff ℝ ∞ f := (contDiff_id.pow 2).mul hχ_diff
  have hf_cpt : HasCompactSupport f := hχ_cpt.mul_left
  let φ : ℝ → ℝ := normalizedRadialBump
  have hφ_nn : ∀ y, 0 ≤ φ y := normalizedRadialBump_nonneg
  have hφ_supp : ∀ y : ℝ, 1 ≤ ‖y‖ → φ y = 0 := fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hφ_int : ∫ y : ℝ, φ y = 1 := integral_normalizedRadialBump
  have hφ_even : ∀ y : ℝ, φ (-y) = φ y := normalizedRadialBump_neg
  let M₂ : ℝ := mollifierSecondMoment φ
  have hM₂_pos : 0 < M₂ := mollifierSecondMoment_normalizedRadialBump_pos
  refine ⟨f, Real.sqrt 2 * M₂, hf_diff, hf_cpt, mul_pos (Real.sqrt_pos.mpr zero_lt_two) hM₂_pos, ?_⟩
  intro ξ ⟨hξ_pos, hξ_le⟩
  have h_pt : ∀ x ∈ Icc (-1 : ℝ) 1,
      radialMollification φ ξ f x - f x = M₂ * ξ ^ 2 := by
    intro x hx
    have hx_f : f x = x ^ 2 := by
      dsimp only [f]; rw [hχ_one x ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_one]
    have hk_int := integrable_rescaledMollifier hξ_pos (integrable_of_integral_eq_one hφ_int)
    have h_quad : ∀ y : ℝ, f (x - y) * rescaledMollifier φ ξ y =
        x ^ 2 * rescaledMollifier φ ξ y - 2 * x * (rescaledMollifier φ ξ y • y) +
          ‖y‖ ^ 2 * rescaledMollifier φ ξ y := fun y ↦ by
      by_cases hy : ‖y‖ < ξ
      · rw [Real.norm_eq_abs] at hy
        dsimp only [f]
        rw [hχ_one (x - y) ⟨by linarith [hx.1, (abs_lt.mp hy).2],
          by linarith [hx.2, (abs_lt.mp hy).1]⟩, mul_one, Real.norm_eq_abs, sq_abs, smul_eq_mul]
        ring
      · push Not at hy; rw [rescaledMollifier_eq_zero_of_le_norm hξ_pos hφ_supp hy]; simp
    have hint1 : Integrable (fun y : ℝ ↦ x ^ 2 * rescaledMollifier φ ξ y) volume :=
      hk_int.const_mul (x ^ 2)
    have hint2 : Integrable (fun y : ℝ ↦ 2 * x * (rescaledMollifier φ ξ y • y)) volume := by
      refine ((integrable_norm_pow_mul_rescaledMollifier 1 hξ_pos hφ_nn hφ_supp hφ_int).const_mul
        |2 * x|).mono' (continuous_const.aestronglyMeasurable.mul
          (hk_int.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable))
        (Eventually.of_forall fun y ↦ ?_)
      have h_eq : ‖2 * x * (rescaledMollifier φ ξ y • y)‖ =
          |2 * x| * (‖y‖ ^ 1 * rescaledMollifier φ ξ y) := by
        rw [Real.norm_eq_abs, smul_eq_mul, abs_mul (2 * x), abs_mul (rescaledMollifier φ ξ y),
          abs_of_nonneg (rescaledMollifier_nonneg hξ_pos.le hφ_nn y), Real.norm_eq_abs, pow_one,
          mul_comm (rescaledMollifier φ ξ y)]
      exact h_eq.le
    have hint3 := integrable_norm_pow_mul_rescaledMollifier 2 hξ_pos hφ_nn hφ_supp hφ_int
    have h_int_lin : ∫ y : ℝ, 2 * x * (rescaledMollifier φ ξ y • y) = 0 := by
      rw [integral_const_mul, integral_id_smul_rescaledMollifier_eq_zero hφ_even, mul_zero]
    rw [radialMollification_apply, integral_congr_ae (Eventually.of_forall h_quad)]
    have h_split1 := integral_add (hint1.sub hint2) hint3
    have h_split2 := integral_sub hint1 hint2
    dsimp only [Pi.add_apply, Pi.sub_apply] at h_split1 h_split2
    rw [h_split1, h_split2, h_int_lin, sub_zero, integral_const_mul,
      (integral_rescaledMollifier hξ_pos).trans hφ_int, mul_one,
      rescaledMollifier_secondMoment hξ_pos, hx_f]
    ring
  have hf_mem : MemLp f 2 volume := hf_diff.continuous.memLp_of_hasCompactSupport hf_cpt
  have hm_err : MemLp (fun x ↦ radialMollification φ ξ f x - f x) 2 volume :=
    (memLp_iff.mpr ((eLpNorm_radialMollification_le hξ_pos hφ_nn hφ_int f).trans_lt
      hf_mem.eLpNorm_lt_top)).sub hf_mem
  have h_lower_enn : ENNReal.ofReal (Real.sqrt 2 * M₂ * ξ ^ 2) ≤
      eLpNorm (fun x : ℝ ↦ radialMollification φ ξ f x - f x) 2 volume := by
    calc ENNReal.ofReal (Real.sqrt 2 * M₂ * ξ ^ 2)
        = ENNReal.ofReal (M₂ * ξ ^ 2) * ENNReal.ofReal (Real.sqrt 2) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hM₂_pos.le (sq_nonneg ξ))]; congr 1; ring
      _ = eLpNorm (fun _ : ℝ ↦ M₂ * ξ ^ 2) 2 (volume.restrict (Icc (-1 : ℝ) 1)) := by
          rw [eLpNorm_const' (M₂ * ξ ^ 2) (by norm_num) (by norm_num),
            Measure.restrict_apply_univ, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num,
            Real.eNorm_of_nonneg (mul_nonneg hM₂_pos.le (sq_nonneg ξ)), ENNReal.toReal_ofNat,
            Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity)]
      _ ≤ eLpNorm (fun x : ℝ ↦ radialMollification φ ξ f x - f x) 2
            (volume.restrict (Icc (-1 : ℝ) 1)) := by
          refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [h_pt x hx]
      _ ≤ eLpNorm (fun x : ℝ ↦ radialMollification φ ξ f x - f x) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  have h_real := ENNReal.toReal_mono hm_err.eLpNorm_ne_top h_lower_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at h_real

end Sharpness

end MeasureTheory
