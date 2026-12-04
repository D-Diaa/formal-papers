module

public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.Kernel
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.Process
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.RiemannLiouville
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.TwoSidedWiener

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Conditional Past–Middle–Future Decomposition of Mandelbrot–Van Ness fBM

This module constructs the conditional decomposition `B - a = X + Y + Z` (`v < u < s ≤ r ≤ t`)
into an everywhere-$C^2$ $\mathcal{F}_v$-measurable past component `mvnPast`, an everywhere-$C^2$
$\mathcal{F}_u$-measurable and $\mathcal{F}_v$-independent middle-band component `mvnMid`, and a
rough Riemann–Liouville future component `mvnFuture = B̃^u` independent of $\mathcal{F}_u$, along
with exact variances and $C^2$ derivative variances scaling as `(r - v)^(2H - 2)`,
`(r - u)^(2H - 2)`, and `(r - u)^(2H - 4)`.

## Main declarations

* `ProbabilityTheory.mvnPast`, `ProbabilityTheory.mvnMid`, `ProbabilityTheory.mvnFuture`,
  `ProbabilityTheory.mvnPastDeriv`, `ProbabilityTheory.mvnPastDeriv2`,
  `ProbabilityTheory.continuous_mvnPast`, `ProbabilityTheory.continuous_mvnMid`,
  `ProbabilityTheory.continuous_mvnPastDeriv`, `ProbabilityTheory.continuous_mvnPastDeriv2`,
  `ProbabilityTheory.measurable_mvnPastDeriv`, `ProbabilityTheory.measurable_mvnPastDeriv2`,
  `ProbabilityTheory.mvnPast_ae_eq`, `ProbabilityTheory.mvnMid_ae_eq`,
  `ProbabilityTheory.mvnPastDeriv_ae_eq`, `ProbabilityTheory.mvnPastDeriv2_ae_eq`,
  `ProbabilityTheory.mvnPast_add_mvnMid_eq`,
  `ProbabilityTheory.mvnFbm_sub_eq_past_add_mid_add_future`,
  `ProbabilityTheory.mvnMid_add_mvnFuture_ae_eq`,
  `ProbabilityTheory.aestronglyMeasurable_mvnPast`,
  `ProbabilityTheory.aestronglyMeasurable_mvnMid`,
  `ProbabilityTheory.indep_mvnMid_twoSidedFiltration`,
  `ProbabilityTheory.indep_mvnFuture_twoSidedFiltration`,
  `ProbabilityTheory.indep_mvnMid_add_mvnFuture_twoSidedFiltration`,
  `ProbabilityTheory.variance_mvnMid`, `ProbabilityTheory.variance_mvnMid_add_mvnFuture`,
  `ProbabilityTheory.hasDerivAt_mvnPast`, `ProbabilityTheory.hasDerivAt_mvnPastDeriv`,
  `ProbabilityTheory.hasDerivAt_mvnPast_add_mvnMid`,
  `ProbabilityTheory.hasDerivAt_mvnPast_add_mvnMid_deriv`,
  `ProbabilityTheory.variance_mvnPastDeriv`,
  `ProbabilityTheory.variance_mvnPastDeriv2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Shared private covariance and past-independence helpers -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ → Ω → ℝ}


private lemma cov_congr_ae' {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω h1 h2; rw [h1, h2]

private lemma indep_twoSidedFiltration_of_ae_wienerIntegral {ι : Type*}
    (hW : IsTwoSidedBrownianReal W P) {v : ℝ} {X : ι → Ω → ℝ}
    {k : ι → Lp ℝ 2 (volume : Measure ℝ)}
    (hX_ae : ∀ i, X i =ᵐ[P] hW.wienerIntegralReal (k i))
    (hk_zero : ∀ i, k i =ᵐ[volume.restrict (Iic v)] 0) :
    Indep (MeasurableSpace.comap (fun ω (i : ι) ↦ X i ω) inferInstance)
      (twoSidedFiltration W hW.measurable_eval v) P := by
  let S := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ p.2 ≤ v}
  let Y : S → Ω → ℝ := fun p ω ↦ W p.1.2 ω - W p.1.1 ω
  let K : ι ⊕ S → Lp ℝ 2 (volume : Measure ℝ) :=
    Sum.elim k fun p ↦
      indicatorConstLp 2 (s := Ioc p.1.1 p.1.2) measurableSet_Ioc measure_Ioc_lt_top.ne 1
  have hXY_gp : IsGaussianProcess (Sum.elim X Y) P :=
    (hW.isGaussianProcess_wienerIntegralReal K).congr fun x ↦ by
      rcases x with i | p
      · exact (hX_ae i).symm
      · exact hW.coeFn_wienerIntegralReal_indicatorConstLp_Ioc_of_le p.2.1
  have hcov0 (i : ι) (p : S) : cov[X i, Y p; P] = 0 := by
    rw [cov_congr_ae' (hX_ae i)
        (hW.coeFn_wienerIntegralReal_indicatorConstLp_Ioc_of_le p.2.1).symm,
      hW.covariance_wienerIntegralReal, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have hk_pt : ∀ᵐ θ ∂volume, θ ∈ Iic v → k i θ = 0 :=
      (ae_restrict_iff' measurableSet_Iic).mp (hk_zero i)
    filter_upwards [hk_pt,
      indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ))] with θ h1 h2
    rw [h2]; simp only [RCLike.inner_apply, conj_trivial]
    by_cases hm : θ ∈ Ioc p.1.1 p.1.2
    · rw [h1 (hm.2.trans p.2.2), mul_zero]; rfl
    · rw [Set.indicator_of_notMem hm, zero_mul]; rfl
  have hindFun := hXY_gp.indepFun_of_covariance_eq_zero
    (fun i ↦ (Lp.stronglyMeasurable _).aemeasurable.congr (hX_ae i).symm)
    (fun p ↦ ((hW.measurable_eval p.1.2).sub (hW.measurable_eval p.1.1)).aemeasurable)
    hcov0
  have hcomap_Y : MeasurableSpace.comap (fun ω (p : S) ↦ Y p ω) inferInstance =
      twoSidedFiltration W hW.measurable_eval v := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; simp_rw [MeasurableSpace.comap_comp]
    apply le_antisymm
    · refine iSup_le fun p ↦ ?_
      rw [← measurable_iff_comap_le]
      exact measurable_sub_twoSidedFiltration W hW.measurable_eval p.2.1 p.2.2
    · rw [twoSidedFiltration_apply]
      refine iSup₂_le fun a b ↦ iSup₂_le fun hab hbv ↦ le_iSup_of_le (⟨(a, b), hab, hbv⟩ : S) le_rfl
  rw [← hcomap_Y]
  exact hindFun

end Helpers

/-! ### Conditional decomposition `B - a = X + Y + Z` and smooth $C^2$ derivatives -/

section ConditionalDecomposition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ → Ω → ℝ}

private lemma exists_mvnPastDeriv2_mod (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH1 : H < 1) (v s : ℝ) (hvs : v < s) :
    ∃ D₂ : ℝ → Ω → ℝ,
      (∀ r, s ≤ r → D₂ r =ᵐ[P] hW.wienerIntegralReal (mvnPastDeriv2KernelLp H hH1 v r)) ∧
      (∀ ω, Continuous (D₂ · ω)) ∧ (∀ r, Measurable (D₂ r)) := by
  have := hW.isProbabilityMeasure
  let C : ℝ := |(H - 1 / 2) * (H - 3 / 2) * (H - 5 / 2)| / √(6 - 2 * H) * (s - v) ^ (H - 3)
  let k : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun r ↦ mvnPastDeriv2KernelLp H hH1 v (max r s)
  have hinc (r₁ r₂ : ℝ) : ‖k r₂ - k r₁‖ ^ 2 ≤ C ^ 2 * |r₂ - r₁| ^ (2 * (1 : ℝ)) := by
    have h1 := norm_mvnPastDeriv2KernelLp_sub_le hH1 hvs (le_max_right r₁ s) (le_max_right r₂ s)
    have hmax : |max r₂ s - max r₁ s| ≤ |r₂ - r₁| := abs_max_sub_max_le_abs r₂ r₁ s
    have hle : ‖k r₂ - k r₁‖ ≤ C * |r₂ - r₁| :=
      h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq ?_
    rw [mul_pow, mul_one, Real.rpow_two]
  obtain ⟨D₂, hD₂_ae, hD₂_cont, hD₂_meas, -, -⟩ :=
    exists_continuous_real_gaussian_modification hW (H := 1) (M := C ^ 2) zero_lt_one (sq_nonneg C)
      hinc (Good := fun _ ↦ True) trivial fun _ _ _ ↦ .of_forall fun _ ↦ trivial
  exact ⟨D₂, fun r hr ↦ by simpa only [k, max_eq_left hr] using hD₂_ae r, hD₂_cont, hD₂_meas⟩

/-- The **second derivative of the smooth past process** `X''_r = (H - 1/2)(H - 3/2)
∫_{-∞}^v (r - θ)^{H - 5/2} dW_θ` for `v < s ≤ r`, realized as an everywhere-continuous, strictly
measurable Gaussian process on `ℝ`. -/
def mvnPastDeriv2 (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1) {v s : ℝ}
    (hvs : v < s) : ℝ → Ω → ℝ :=
  (exists_mvnPastDeriv2_mod hW hH1 v s hvs).choose

/-- `P`-a.e. Wiener-integral representation of `mvnPastDeriv2` for `s ≤ r`. -/
theorem mvnPastDeriv2_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1) {v s r : ℝ}
    (hvs : v < s) (hsr : s ≤ r) :
    mvnPastDeriv2 hW hH1 hvs r =ᵐ[P] hW.wienerIntegralReal (mvnPastDeriv2KernelLp H hH1 v r) :=
  (exists_mvnPastDeriv2_mod hW hH1 v s hvs).choose_spec.1 r hsr

/-- Every sample path of `mvnPastDeriv2` is continuous on `ℝ`. -/
theorem continuous_mvnPastDeriv2 (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (ω : Ω) : Continuous (mvnPastDeriv2 hW hH1 hvs · ω) :=
  (exists_mvnPastDeriv2_mod hW hH1 v s hvs).choose_spec.2.1 ω

/-- Every coordinate `mvnPastDeriv2 hW hH1 hvs r` is measurable. -/
theorem measurable_mvnPastDeriv2 (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (r : ℝ) : Measurable (mvnPastDeriv2 hW hH1 hvs r) :=
  (exists_mvnPastDeriv2_mod hW hH1 v s hvs).choose_spec.2.2 r

/-- Exact variance of `mvnPastDeriv2`:
`Var[X''_r; P] = ((H - 1/2)(H - 3/2))^2 / (4 - 2 * H) * (r - v) ^ (2 * H - 4)`. -/
@[simp, grind =]
theorem variance_mvnPastDeriv2 (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s r : ℝ} (hvs : v < s) (hsr : s ≤ r) :
    Var[mvnPastDeriv2 hW hH1 hvs r; P] =
      ((H - 1 / 2) * (H - 3 / 2)) ^ 2 / (4 - 2 * H) * (r - v) ^ (2 * H - 4) := by
  rw [variance_congr (mvnPastDeriv2_ae_eq hW hH1 hvs hsr), hW.variance_wienerIntegralReal,
    norm_mvnPastDeriv2KernelLp_sq hH1 (hvs.trans_le hsr)]

/-- The **first derivative of the smooth past process** `X'_r`, defined by pathwise integration
of `mvnPastDeriv2` from its initial value at `s` so that `HasDerivAt (X' · ω) (X'' r ω) r` holds
everywhere on `ℝ`. -/
def mvnPastDeriv (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1) {v s : ℝ}
    (hvs : v < s) (r : ℝ) (ω : Ω) : ℝ :=
  hW.wienerIntegralReal (mvnPastDerivKernelLp H hH1 v s) ω +
    ∫ x in s..r, mvnPastDeriv2 hW hH1 hvs x ω

/-- Every sample path of `mvnPastDeriv` is differentiable with derivative `mvnPastDeriv2`. -/
theorem hasDerivAt_mvnPastDeriv (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (r : ℝ) (ω : Ω) :
    HasDerivAt (mvnPastDeriv hW hH1 hvs · ω) (mvnPastDeriv2 hW hH1 hvs r ω) r := by
  have h1 := intervalIntegral.integral_hasDerivAt_right
    ((continuous_mvnPastDeriv2 hW hH1 hvs ω).intervalIntegrable s r)
    ((continuous_mvnPastDeriv2 hW hH1 hvs ω).stronglyMeasurableAtFilter volume (𝓝 r))
    (continuous_mvnPastDeriv2 hW hH1 hvs ω).continuousAt
  exact (hasDerivAt_const r _).add h1 |>.congr_deriv (zero_add _)

/-- Every sample path of `mvnPastDeriv` is continuous on `ℝ`. -/
theorem continuous_mvnPastDeriv (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (ω : Ω) : Continuous (mvnPastDeriv hW hH1 hvs · ω) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_mvnPastDeriv hW hH1 hvs r ω).continuousAt

private lemma intervalIntegral_wienerIntegralReal_ae_eq (hW : IsTwoSidedBrownianReal W P)
    {s r : ℝ} (hsr : s ≤ r) {k : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {f : ℝ → Ω → ℝ} (hk_cont : ContinuousOn k (Icc s r))
    (hf_ae : ∀ x ∈ Icc s r, f x =ᵐ[P] hW.wienerIntegralReal (k x))
    (hf_cont : ∀ ω, Continuous (f · ω)) (hf_meas : ∀ x, Measurable (f x)) :
    (fun ω ↦ ∫ x in s..r, f x ω) =ᵐ[P] hW.wienerIntegralReal (∫ x in s..r, k x) := by
  have := hW.isProbabilityMeasure
  have hk_int : IntervalIntegrable k volume s r :=
    (hk_cont.mono (by rw [uIcc_of_le hsr])).intervalIntegrable
  have hcomm : hW.wienerIntegralReal (∫ x in s..r, k x) =
      ∫ x in s..r, hW.wienerIntegralReal (k x) :=
    (hW.wienerIntegralReal.toContinuousLinearMap.intervalIntegral_comp_comm hk_int).symm
  rw [hcomm]
  have hf_joint : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable hf_cont hf_meas
  have hIf_lp : MemLp (fun ω ↦ ∫ x in s..r, f x ω) 2 P := by
    have hIf_meas : AEStronglyMeasurable (fun ω ↦ ∫ x in s..r, f x ω) P := by
      simp_rw [intervalIntegral.integral_of_le hsr]
      exact hf_joint.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hIf_meas]
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hk_cont.norm).bddAbove
    have hprod_sq_m : AEStronglyMeasurable (Function.uncurry fun (x : ℝ) (ω : Ω) ↦ (f x ω) ^ 2)
        ((volume.restrict (Ioc s r)).prod P) := (hf_joint.pow_const 2).aestronglyMeasurable
    have hprod_sq : Integrable (Function.uncurry fun (x : ℝ) (ω : Ω) ↦ (f x ω) ^ 2)
        ((volume.restrict (Ioc s r)).prod P) := by
      rw [integrable_prod_iff hprod_sq_m]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hmem : MemLp (f x) 2 P := (Lp.memLp _).ae_eq (hf_ae x ⟨hx.1.le, hx.2⟩).symm
        exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
      · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M ^ 2)).mono'
          hprod_sq_m.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have h1 : ∫ ω, ‖(f x ω) ^ 2‖ ∂P = ‖hW.wienerIntegralReal (k x)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf_ae x ⟨hx.1.le, hx.2⟩] with ω hω
          rw [hω, Real.norm_of_nonneg (sq_nonneg _)]; simp [sq]
        dsimp only [Function.uncurry]
        rw [h1, hW.norm_wienerIntegralReal]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩) 2
    have hdom : Integrable (fun ω ↦ (r - s) * ∫ x in Ioc s r, (f x ω) ^ 2) P :=
      hprod_sq.integral_prod_right.const_mul (r - s)
    refine hdom.mono' (hIf_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), intervalIntegral.integral_of_le hsr]
    have : IsFiniteMeasure (volume.restrict (Ioc s r)) := ⟨by simp⟩
    obtain ⟨Bω, hBω⟩ := (isCompact_Icc.image_of_continuousOn (hf_cont ω).continuousOn.norm).bddAbove
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioc s r))
      Real.HolderConjugate.two_two
      (show MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioc s r)) by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]; exact memLp_const 1)
      (show MemLp (fun x : ℝ ↦ f x ω) (ENNReal.ofReal 2) (volume.restrict (Ioc s r)) by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
        refine MemLp.of_bound (hf_cont ω).aestronglyMeasurable Bω ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hBω ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩)
    simp only [norm_one, one_mul, Real.one_rpow, integral_const, MeasurableSet.univ,
      Measure.restrict_apply, univ_inter, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hsr), smul_eq_mul, mul_one] at hcs
    have habs : |∫ x in Ioc s r, f x ω| ≤ ∫ x in Ioc s r, ‖f x ω‖ :=
      abs_integral_le_integral_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (habs.trans hcs) 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((r - s) ^ _) 2, ← Real.rpow_mul (sub_nonneg.mpr hsr),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast ((∫ x in Ioc s r, ‖f x ω‖ ^ (2 : ℝ)) ^ _) 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    simpa [sq] using hsq
  have hlp_eq : hIf_lp.toLp (fun ω ↦ ∫ x in s..r, f x ω) =
      ∫ x in s..r, hW.wienerIntegralReal (k x) := by
    refine ext_inner_left ℝ fun g ↦ ?_
    have hint_lp : IntervalIntegrable (fun x ↦ hW.wienerIntegralReal (k x)) volume s r :=
      ((hW.wienerIntegralReal.continuous.comp_continuousOn hk_cont).mono
        (by rw [uIcc_of_le hsr])).intervalIntegrable
    have hcomm_g : ⟪g, ∫ x in s..r, hW.wienerIntegralReal (k x)⟫_ℝ =
        ∫ x in s..r, ⟪g, hW.wienerIntegralReal (k x)⟫_ℝ := by
      simpa only [innerSL_apply_apply] using ((innerSL ℝ g).intervalIntegral_comp_comm hint_lp).symm
    rw [hcomm_g, L2.inner_def, intervalIntegral.integral_of_le hsr]
    have h1 : (∫ ω, ⟪g ω, hIf_lp.toLp (fun ω ↦ ∫ x in s..r, f x ω) ω⟫_ℝ ∂P) =
        ∫ ω, (∫ x in Ioc s r, g ω * f x ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hIf_lp.coeFn_toLp] with ω hω
      rw [hω, intervalIntegral.integral_of_le hsr]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm, ← integral_const_mul]
    rw [h1]
    have hprod_g : Integrable (Function.uncurry fun (x : ℝ) (ω : Ω) ↦ g ω * f x ω)
        ((volume.restrict (Ioc s r)).prod P) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun (x : ℝ) (ω : Ω) ↦ g ω * f x ω)
          ((volume.restrict (Ioc s r)).prod P) :=
        ((Lp.aestronglyMeasurable g).comp_snd).mul hf_joint.aestronglyMeasurable
      rw [integrable_prod_iff hm]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (Lp.memLp g).integrable_mul ((Lp.memLp _).ae_eq (hf_ae x ⟨hx.1.le, hx.2⟩).symm)
      · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hk_cont.norm).bddAbove
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ‖g‖ * M)).mono'
          hm.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq_n : ∫ ω, ‖g ω * f x ω‖ ∂P = ∫ ω, ‖g ω‖ * ‖hW.wienerIntegralReal (k x) ω‖ ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hf_ae x ⟨hx.1.le, hx.2⟩] with ω hω; rw [hω, norm_mul]
        dsimp only [Function.uncurry]
        rw [heq_n]
        have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
          (show MemLp (⇑g) (ENNReal.ofReal 2) P by
            rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]; exact Lp.memLp g)
          (show MemLp (⇑(hW.wienerIntegralReal (k x))) (ENNReal.ofReal 2) P by
            rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]; exact Lp.memLp _)
        have hnorm (u : Lp ℝ 2 P) : (∫ ω, ‖u ω‖ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = ‖u‖ := by
          have hsq : ∫ ω, ‖u ω‖ ^ (2 : ℝ) ∂P = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae (.of_forall fun _ ↦ ?_); simp [sq]
          rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
        rw [hnorm g, hnorm _, hW.norm_wienerIntegralReal] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left (hM ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩) (norm_nonneg g))
    rw [← integral_integral_swap hprod_g]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae x ⟨hx.1.le, hx.2⟩] with ω hω
    rw [hω]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hlp_eq]
  exact hIf_lp.coeFn_toLp.symm

/-- `P`-a.e. Wiener-integral representation of `mvnPastDeriv` for `s ≤ r`. -/
theorem mvnPastDeriv_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1) {v s r : ℝ}
    (hvs : v < s) (hsr : s ≤ r) :
    mvnPastDeriv hW hH1 hvs r =ᵐ[P] hW.wienerIntegralReal (mvnPastDerivKernelLp H hH1 v r) := by
  have hint := intervalIntegral_wienerIntegralReal_ae_eq hW hsr
    (k := mvnPastDeriv2KernelLp H hH1 v) (f := mvnPastDeriv2 hW hH1 hvs)
    ((continuousOn_mvnPastDeriv2KernelLp hH1 v).mono fun x hx ↦ hvs.trans_le hx.1)
    (fun x hx ↦ mvnPastDeriv2_ae_eq hW hH1 hvs hx.1)
    (continuous_mvnPastDeriv2 hW hH1 hvs) (measurable_mvnPastDeriv2 hW hH1 hvs)
  rw [intervalIntegral_mvnPastDeriv2KernelLp hH1 hvs hsr, map_sub] at hint
  filter_upwards [hint, Lp.coeFn_sub (hW.wienerIntegralReal (mvnPastDerivKernelLp H hH1 v r))
    (hW.wienerIntegralReal (mvnPastDerivKernelLp H hH1 v s))] with ω h1 h2
  dsimp only [mvnPastDeriv]
  rw [h1, h2, Pi.sub_apply]; ring

/-- Exact variance of `mvnPastDeriv`:
`Var[X'_r; P] = (H - 1/2)^2 / (2 - 2 * H) * (r - v) ^ (2 * H - 2)`. -/
@[simp, grind =]
theorem variance_mvnPastDeriv (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s r : ℝ} (hvs : v < s) (hsr : s ≤ r) :
    Var[mvnPastDeriv hW hH1 hvs r; P] =
      (H - 1 / 2) ^ 2 / (2 - 2 * H) * (r - v) ^ (2 * H - 2) := by
  rw [variance_congr (mvnPastDeriv_ae_eq hW hH1 hvs hsr), hW.variance_wienerIntegralReal,
    norm_mvnPastDerivKernelLp_sq hH1 (hvs.trans_le hsr)]

/-- Every coordinate `mvnPastDeriv hW hH1 hvs r` is measurable. -/
theorem measurable_mvnPastDeriv (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (r : ℝ) : Measurable (mvnPastDeriv hW hH1 hvs r) := by
  unfold mvnPastDeriv
  refine (Lp.stronglyMeasurable _).measurable.add ?_
  have hf_joint : Measurable (Function.uncurry (mvnPastDeriv2 hW hH1 hvs)) :=
    measurable_uncurry_of_continuous_of_measurable (continuous_mvnPastDeriv2 hW hH1 hvs)
      (measurable_mvnPastDeriv2 hW hH1 hvs)
  rcases le_total s r with hsr | hrs
  · simp_rw [intervalIntegral.integral_of_le hsr]
    exact hf_joint.stronglyMeasurable.integral_prod_left.measurable
  · simp_rw [intervalIntegral.integral_of_ge hrs]
    exact hf_joint.stronglyMeasurable.integral_prod_left.measurable.neg

/-- The **smooth past process** `X_r = ∫_{-∞}^v K_H(r, θ) dW_θ - a` (`v < s ≤ r`), defined by
pathwise integration of `mvnPastDeriv` from its initial value at `s` so that `X` is everywhere
`C^2` on `ℝ` with `X' = mvnPastDeriv` and `X'' = mvnPastDeriv2`. -/
def mvnPast (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {v s : ℝ}
    (hvs : v < s) (a : ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 v s) ω - a +
    ∫ x in s..r, mvnPastDeriv hW hH1 hvs x ω

/-- Every sample path of `mvnPast` is differentiable with derivative `mvnPastDeriv`. -/
theorem hasDerivAt_mvnPast (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (a r : ℝ) (ω : Ω) :
    HasDerivAt (mvnPast hW hH0 hH1 hvs a · ω) (mvnPastDeriv hW hH1 hvs r ω) r := by
  have h1 := intervalIntegral.integral_hasDerivAt_right
    ((continuous_mvnPastDeriv hW hH1 hvs ω).intervalIntegrable s r)
    ((continuous_mvnPastDeriv hW hH1 hvs ω).stronglyMeasurableAtFilter volume (𝓝 r))
    (continuous_mvnPastDeriv hW hH1 hvs ω).continuousAt
  exact (hasDerivAt_const r _).add h1 |>.congr_deriv (zero_add _)

/-- Every sample path of `mvnPast` is continuous on `ℝ`. -/
theorem continuous_mvnPast (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v s : ℝ} (hvs : v < s) (a : ℝ) (ω : Ω) : Continuous (mvnPast hW hH0 hH1 hvs a · ω) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_mvnPast hW hH0 hH1 hvs a r ω).continuousAt

/-- `P`-a.e. Wiener-integral representation of `mvnPast` for `s ≤ r`:
`mvnPast hW hH0 hH1 hvs a r =ᵐ[P] I(mvnPastKernelLp H v r) - a`. -/
theorem mvnPast_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v s r : ℝ} (hvs : v < s) (hsr : s ≤ r) (a : ℝ) :
    mvnPast hW hH0 hH1 hvs a r =ᵐ[P]
      fun ω ↦ hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 v r) ω - a := by
  have hint := intervalIntegral_wienerIntegralReal_ae_eq hW hsr
    (k := mvnPastDerivKernelLp H hH1 v) (f := mvnPastDeriv hW hH1 hvs)
    ((continuousOn_mvnPastDerivKernelLp hH1 v).mono fun x hx ↦ hvs.trans_le hx.1)
    (fun x hx ↦ mvnPastDeriv_ae_eq hW hH1 hvs hx.1)
    (continuous_mvnPastDeriv hW hH1 hvs) (measurable_mvnPastDeriv hW hH1 hvs)
  rw [intervalIntegral_mvnPastDerivKernelLp hH0 hH1 hvs hsr, map_sub] at hint
  filter_upwards [hint, Lp.coeFn_sub (hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 v r))
    (hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 v s))] with ω h1 h2
  dsimp only [mvnPast]
  rw [h1, h2, Pi.sub_apply]; ring

/-- `mvnPast` is `AEStronglyMeasurable[twoSidedFiltration W _ v]` for `s ≤ r`. -/
theorem aestronglyMeasurable_mvnPast (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v s r : ℝ} (hvs : v < s) (hsr : s ≤ r) (a : ℝ) :
    AEStronglyMeasurable[twoSidedFiltration W hW.measurable_eval v]
      (mvnPast hW hH0 hH1 hvs a r) P :=
  ((hW.aestronglyMeasurable_wienerIntegralReal_of_zero_Ioi
    (mvnPastKernelLp_ae_eq_zero_Ioi hH0 hH1 v r)).sub aestronglyMeasurable_const).congr
    (mvnPast_ae_eq hW hH0 hH1 hvs hsr a).symm

/-- The **middle-band smooth process** `Y_r = ∫_v^u (r - θ)^{H - 1/2} dW_θ` (`v < u < s ≤ r`),
defined as `mvnPast u s 0 r - mvnPast v s 0 r` so that `Y` is everywhere `C^2` on `ℝ` and
`X + Y = mvnPast u s a` pointwise everywhere. -/
def mvnMid (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v u s : ℝ} (hvu : v < u) (hus : u < s) (r : ℝ) (ω : Ω) : ℝ :=
  mvnPast hW hH0 hH1 hus 0 r ω - mvnPast hW hH0 hH1 (hvu.trans hus) 0 r ω

/-- The **future rough process** `Z_r = ∫_u^r (r - θ)^{H - 1/2} dW_θ` (`riemannLiouvilleFbm u`). -/
def mvnFuture (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (u : ℝ) : ℝ → Ω → ℝ :=
  riemannLiouvilleFbm hW hH0 hH1 u

/-- Every sample path of `mvnMid` is continuous on `ℝ`. -/
theorem continuous_mvnMid (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v u s : ℝ} (hvu : v < u) (hus : u < s) (ω : Ω) :
    Continuous (mvnMid hW hH0 hH1 hvu hus · ω) :=
  (continuous_mvnPast hW hH0 hH1 hus 0 ω).sub (continuous_mvnPast hW hH0 hH1 (hvu.trans hus) 0 ω)

/-- Pointwise identity `X_r + Y_r = mvnPast u s a r` everywhere on `ℝ × Ω`. -/
theorem mvnPast_add_mvnMid_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v u s : ℝ} (hvu : v < u) (hus : u < s) (a r : ℝ) (ω : Ω) :
    mvnPast hW hH0 hH1 (hvu.trans hus) a r ω + mvnMid hW hH0 hH1 hvu hus r ω =
      mvnPast hW hH0 hH1 hus a r ω := by
  simp only [mvnMid, mvnPast]; ring

/-- Every sample path of `X + Y` is differentiable with derivative `mvnPastDeriv u s`. -/
theorem hasDerivAt_mvnPast_add_mvnMid (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v u s : ℝ} (hvu : v < u) (hus : u < s) (a r : ℝ) (ω : Ω) :
    HasDerivAt (fun x ↦ mvnPast hW hH0 hH1 (hvu.trans hus) a x ω +
        mvnMid hW hH0 hH1 hvu hus x ω)
      (mvnPastDeriv hW hH1 hus r ω) r := by
  simp_rw [mvnPast_add_mvnMid_eq hW hH0 hH1 hvu hus a]
  exact hasDerivAt_mvnPast hW hH0 hH1 hus a r ω

/-- Every sample path of `(X + Y)'` is differentiable with derivative `mvnPastDeriv2 u s`. -/
theorem hasDerivAt_mvnPast_add_mvnMid_deriv (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH1 : H < 1)
    {u s : ℝ} (hus : u < s) (r : ℝ) (ω : Ω) :
    HasDerivAt (mvnPastDeriv hW hH1 hus · ω) (mvnPastDeriv2 hW hH1 hus r ω) r :=
  hasDerivAt_mvnPastDeriv hW hH1 hus r ω

/-- `P`-a.e. Wiener-integral representation of `mvnMid` for `0 ≤ v < u < s ≤ r`. -/
theorem mvnMid_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v u s r : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) (hsr : s ≤ r) :
    mvnMid hW hH0 hH1 hvu hus r =ᵐ[P] hW.wienerIntegralReal (mvnMidKernelLp H hH0 v u r) := by
  have hkern : mvnPastKernelLp H hH0 hH1 u r - mvnPastKernelLp H hH0 hH1 v r =
      mvnMidKernelLp H hH0 v u r := by
    rw [← mvnPastKernelLp_add_mvnMidKernelLp hH0 hH1 hv0 hvu (hus.trans_le hsr)]; abel
  rw [← hkern, map_sub]
  filter_upwards [mvnPast_ae_eq hW hH0 hH1 hus hsr 0,
    mvnPast_ae_eq hW hH0 hH1 (hvu.trans hus) hsr 0,
    Lp.coeFn_sub (hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 u r))
      (hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 v r))] with ω hu hv hsub
  simp only [mvnMid, hu, hv, sub_zero, hsub, Pi.sub_apply]

/-- `mvnMid` is `AEStronglyMeasurable[twoSidedFiltration W _ u]` for `0 ≤ v < u < s ≤ r`. -/
theorem aestronglyMeasurable_mvnMid (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v u s r : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) (hsr : s ≤ r) :
    AEStronglyMeasurable[twoSidedFiltration W hW.measurable_eval u]
      (mvnMid hW hH0 hH1 hvu hus r) P :=
  (hW.aestronglyMeasurable_wienerIntegralReal_of_zero_Ioi
    (mvnMidKernelLp_ae_eq_zero_Ioi hH0 v u r)).congr
    (mvnMid_ae_eq hW hH0 hH1 hv0 hvu hus hsr).symm

/-- **Almost-sure decomposition `B_r - a = X_r + Y_r + Z_r` simultaneously for `r ∈ [s, t]`**. -/
theorem mvnFbm_sub_eq_past_add_mid_add_future (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) {v u s t : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s)
    (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc s t,
      mvnFbm hW hH0 hH1 r ω - a =
        mvnPast hW hH0 hH1 (hvu.trans hus) a r ω +
        mvnMid hW hH0 hH1 hvu hus r ω +
        mvnFuture hW hH0 hH1 u r ω := by
  have hu0 : 0 ≤ u := hv0.trans hvu.le
  have hmod : IsModification P
      (fun r : Icc s t ↦ fun ω ↦ mvnFbm hW hH0 hH1 r.1 ω - a)
      (fun r : Icc s t ↦ fun ω ↦
        mvnPast hW hH0 hH1 (hvu.trans hus) a r.1 ω + mvnMid hW hH0 hH1 hvu hus r.1 ω +
          mvnFuture hW hH0 hH1 u r.1 ω) := isModification_iff.mpr fun r ↦ by
    have hkern := mvnPastKernelLp_add_rlKernelLp hH0 hH1 (r := r.1) hu0
    have hsum_wiener : hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 r.1) =
        hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 u r.1) +
          hW.wienerIntegralReal (rlKernelLp H hH0 u r.1) := by
      rw [← map_add, hkern]
    filter_upwards [mvnFbm_ae_eq hW hH0 hH1 r.1, mvnPast_ae_eq hW hH0 hH1 hus r.2.1 a,
      riemannLiouvilleFbm_ae_eq hW hH0 hH1 u r.1,
      Lp.coeFn_add (hW.wienerIntegralReal (mvnPastKernelLp H hH0 hH1 u r.1))
        (hW.wienerIntegralReal (rlKernelLp H hH0 u r.1))] with ω hB hP hZ hadd
    rw [mvnPast_add_mvnMid_eq hW hH0 hH1 hvu hus a r.1 ω, hB, hsum_wiener, hadd, Pi.add_apply,
      hP, mvnFuture, hZ]; ring
  have hind := hmod.indistinguishable_of_continuous
    (.of_forall fun ω ↦ ((continuous_mvnFbm hW hH0 hH1 ω).comp continuous_subtype_val).sub
      continuous_const)
    (.of_forall fun ω ↦
      (((continuous_mvnPast hW hH0 hH1 (hvu.trans hus) a ω).comp continuous_subtype_val).add
        ((continuous_mvnMid hW hH0 hH1 hvu hus ω).comp continuous_subtype_val)).add
        ((continuous_riemannLiouvilleFbm hW hH0 hH1 u ω).comp continuous_subtype_val))
  filter_upwards [hind] with ω hω r hr
  exact hω ⟨r, hr⟩

/-- Almost-sure identity `Y_r + Z_r = B̃^v_r` simultaneously for all `r ∈ [s, t]`. -/
theorem mvnMid_add_mvnFuture_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v u s t : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc s t,
      mvnMid hW hH0 hH1 hvu hus r ω + mvnFuture hW hH0 hH1 u r ω =
        riemannLiouvilleFbm hW hH0 hH1 v r ω := by
  have hmod : IsModification P
      (fun r : Icc s t ↦ fun ω ↦ mvnMid hW hH0 hH1 hvu hus r.1 ω + mvnFuture hW hH0 hH1 u r.1 ω)
      (fun r : Icc s t ↦ riemannLiouvilleFbm hW hH0 hH1 v r.1) := isModification_iff.mpr fun r ↦ by
    have hkern := mvnMidKernelLp_add_rlKernelLp hH0 hvu.le (hus.trans_le r.2.1)
    have hsum : hW.wienerIntegralReal (rlKernelLp H hH0 v r.1) =
        hW.wienerIntegralReal (mvnMidKernelLp H hH0 v u r.1) +
          hW.wienerIntegralReal (rlKernelLp H hH0 u r.1) := by
      rw [← map_add, hkern]
    filter_upwards [mvnMid_ae_eq hW hH0 hH1 hv0 hvu hus r.2.1,
      riemannLiouvilleFbm_ae_eq hW hH0 hH1 u r.1, riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r.1,
      Lp.coeFn_add (hW.wienerIntegralReal (mvnMidKernelLp H hH0 v u r.1))
        (hW.wienerIntegralReal (rlKernelLp H hH0 u r.1))] with ω hY hZ hV hadd
    rw [mvnFuture, hY, hZ, hV, hsum, hadd, Pi.add_apply]
  have hind := hmod.indistinguishable_of_continuous
    (.of_forall fun ω ↦ ((continuous_mvnMid hW hH0 hH1 hvu hus ω).comp continuous_subtype_val).add
      ((continuous_riemannLiouvilleFbm hW hH0 hH1 u ω).comp continuous_subtype_val))
    (.of_forall fun ω ↦ (continuous_riemannLiouvilleFbm hW hH0 hH1 v ω).comp continuous_subtype_val)
  filter_upwards [hind] with ω hω r hr
  exact hω ⟨r, hr⟩

/-- Independence of `Y` (on `[s, t]`) from `twoSidedFiltration W _ v`. -/
theorem indep_mvnMid_twoSidedFiltration (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v u s t : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) :
    Indep (MeasurableSpace.comap (fun ω (r : Icc s t) ↦ mvnMid hW hH0 hH1 hvu hus r.1 ω)
        inferInstance)
      (twoSidedFiltration W hW.measurable_eval v) P :=
  indep_twoSidedFiltration_of_ae_wienerIntegral hW
    (fun r ↦ mvnMid_ae_eq hW hH0 hH1 hv0 hvu hus r.2.1)
    (fun r ↦ mvnMidKernelLp_ae_eq_zero_Iic hH0 v u r.1)

/-- Independence of `Z = B̃^u` (on `ℝ`) from `twoSidedFiltration W _ u`. -/
theorem indep_mvnFuture_twoSidedFiltration (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (u : ℝ) :
    Indep (MeasurableSpace.comap (fun ω (r : ℝ) ↦ mvnFuture hW hH0 hH1 u r ω) inferInstance)
      (twoSidedFiltration W hW.measurable_eval u) P :=
  indep_twoSidedFiltration_of_ae_wienerIntegral hW
    (fun r ↦ riemannLiouvilleFbm_ae_eq hW hH0 hH1 u r)
    (fun r ↦ rlKernelLp_ae_eq_zero_Iic hH0 u r)

/-- Independence of `Y + Z` (on `[s, t]`) from `twoSidedFiltration W _ v`. -/
theorem indep_mvnMid_add_mvnFuture_twoSidedFiltration (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) {v u s t : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) :
    Indep (MeasurableSpace.comap (fun ω (r : Icc s t) ↦
        mvnMid hW hH0 hH1 hvu hus r.1 ω + mvnFuture hW hH0 hH1 u r.1 ω) inferInstance)
      (twoSidedFiltration W hW.measurable_eval v) P :=
  indep_twoSidedFiltration_of_ae_wienerIntegral hW
    (fun r ↦ by
      filter_upwards [mvnMid_add_mvnFuture_ae_eq hW hH0 hH1 (t := t) hv0 hvu hus,
        riemannLiouvilleFbm_ae_eq hW hH0 hH1 v r.1] with ω h1 h2
      rw [h1 r.1 r.2, h2])
    (fun r ↦ rlKernelLp_ae_eq_zero_Iic hH0 v r.1)

/-- Exact variance of `Y_r`: `Var[Y_r; P] = ((r - v) ^ (2 * H) - (r - u) ^ (2 * H)) / (2 * H)`. -/
@[simp, grind =]
theorem variance_mvnMid (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {v u s r : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) (hsr : s ≤ r) :
    Var[mvnMid hW hH0 hH1 hvu hus r; P] =
      ((r - v) ^ (2 * H) - (r - u) ^ (2 * H)) / (2 * H) := by
  rw [variance_congr (mvnMid_ae_eq hW hH0 hH1 hv0 hvu hus hsr), hW.variance_wienerIntegralReal,
    norm_mvnMidKernelLp_sq hH0 hvu.le (hus.trans_le hsr)]

/-- Exact variance of `Y_s + Z_s`: `Var[Y_s + Z_s; P] = (s - v) ^ (2 * H) / (2 * H)`. -/
@[simp, grind =]
theorem variance_mvnMid_add_mvnFuture (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) {v u s r : ℝ} (hv0 : 0 ≤ v) (hvu : v < u) (hus : u < s) (hsr : s ≤ r) :
    Var[mvnMid hW hH0 hH1 hvu hus r + mvnFuture hW hH0 hH1 u r; P] =
      (r - v) ^ (2 * H) / (2 * H) := by
  have hae : mvnMid hW hH0 hH1 hvu hus r + mvnFuture hW hH0 hH1 u r =ᵐ[P]
      riemannLiouvilleFbm hW hH0 hH1 v r := by
    filter_upwards [mvnMid_add_mvnFuture_ae_eq hW hH0 hH1 (t := r) hv0 hvu hus] with ω hω
    exact hω r ⟨hsr, le_rfl⟩
  rw [variance_congr hae, variance_riemannLiouvilleFbm hW hH0 hH1 ((hvu.trans hus).le.trans hsr)]

end ConditionalDecomposition

end ProbabilityTheory
