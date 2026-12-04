module

public import PaperLib.Analysis.Complex.FiniteHilbert.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Kernel
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Exterior Cauchy Moments, Spectral-Edge Injectivity, and Ill-Posedness of `I - c H_s`

This module establishes the spectral-edge uniqueness and continuous-spectrum ill-posedness theory
of the bounded `L²` finite Hilbert transform `MeasureTheory.finiteHilbertCLM s` on `(-s, s)`:

* **Exterior singular-integral representation**:
  `MeasureTheory.ae_rieszTransform_finiteIntervalZeroExtendLI_eq_integral` identifies
  `TauCeti.rieszTransform ℂ (1 : ℝ) (finiteIntervalZeroExtendLI s u) x` with the Cauchy integral
  `π⁻¹ * ∫ y in (-s, s), u(y) / (x - y)` for almost every `x : ℝ` with `s < |x|`.
* **Exterior Cauchy moment vanishing**:
  `MeasureTheory.eq_zero_of_ae_cauchyIntegral_eq_zero` proves that if `0 < s` and
  `∫ y in (-s, s), u(y) / (x - y) = 0` for almost every `x > s`, then all polynomial moments vanish
  and `u = 0` in `L²(-s, s)`.
* **Koppelman–Pincus / Widom injectivity**:
  `MeasureTheory.isUnit_id_sub_smul_finiteHilbertCLM_of_norm_lt_one` (`‖c‖ < 1`),
  `MeasureTheory.injective_id_sub_smul_finiteHilbertCLM_of_re_ne_zero` (`c.re ≠ 0`), and
  `MeasureTheory.injective_id_sub_smul_finiteHilbertCLM_of_norm_le_one` (`0 < s`, `‖c‖ ≤ 1`),
  together with spectral-edge specializations at `c = Complex.I` (injectivity, dense range, unique
  solvability on the range, and continuous-representative pointwise uniqueness on `(-s, s)`).
* **Continuous-spectrum ill-posedness at `c = Complex.I`**:
  `MeasureTheory.exists_norm_eq_one_and_norm_id_sub_I_smul_finiteHilbertCLM_lt` constructs unit
  modulated wavepackets with arbitrarily small image under `I - i H_s`, and
  `MeasureTheory.not_surjective_id_sub_I_smul_finiteHilbertCLM` deduces via the Banach open mapping
  theorem that `I - i H_s` is not surjective for `0 < s`.

## Main declarations

* `MeasureTheory.ae_rieszTransform_finiteIntervalZeroExtendLI_eq_integral`
* `MeasureTheory.continuousOn_cauchyIntegral_Ioi`, `MeasureTheory.hasSum_cauchyIntegral_Ioi`,
  `MeasureTheory.integral_mul_pow_eq_zero_of_ae_cauchyIntegral_eq_zero`,
  `MeasureTheory.eq_zero_of_ae_cauchyIntegral_eq_zero`
* `MeasureTheory.isUnit_id_sub_smul_finiteHilbertCLM_of_norm_lt_one`,
  `MeasureTheory.injective_id_sub_smul_finiteHilbertCLM_of_re_ne_zero`,
  `MeasureTheory.injective_id_sub_smul_finiteHilbertCLM_of_norm_le_one`
* `MeasureTheory.injective_id_sub_I_smul_finiteHilbertCLM`,
  `MeasureTheory.denseRange_id_sub_I_smul_finiteHilbertCLM`,
  `MeasureTheory.existsUnique_id_sub_I_smul_finiteHilbertCLM_of_mem_range`,
  `MeasureTheory.eqOn_of_id_sub_I_smul_finiteHilbertCLM_eq`
* `MeasureTheory.exists_norm_eq_one_and_norm_id_sub_I_smul_finiteHilbertCLM_lt`,
  `MeasureTheory.not_surjective_id_sub_I_smul_finiteHilbertCLM`
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Polynomial Set Topology
open scoped ENNReal FourierTransform InnerProductSpace Polynomial Real

namespace MeasureTheory

/-! ### Exterior singular-integral representation -/

private lemma rieszConst_real : TauCeti.rieszConst ℝ = Real.pi⁻¹ := by
  rw [TauCeti.rieszConst_def, Module.finrank_self, Nat.cast_one]
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.Gamma_one, Real.rpow_one, one_div]

private lemma rieszKernel_one_real (z : ℝ) :
    TauCeti.rieszKernel (1 : ℝ) z = (Real.pi * z)⁻¹ := by
  rw [TauCeti.rieszKernel_apply, rieszConst_real, Module.finrank_self]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, one_mul, Real.norm_eq_abs, sq_abs]
    field_simp [Real.pi_ne_zero, hz]

/-- **Exterior kernel representation**: for every `s : ℝ` and `u ∈ L²(-s, s)`, at almost every
`x : ℝ` with `s < |x|`, `rieszTransform ℂ (1 : ℝ) (finiteIntervalZeroExtendLI s u) x` equals
`π⁻¹ * ∫ y in Set.Ioo (-s) s, u y / (x - y)`. -/
theorem ae_rieszTransform_finiteIntervalZeroExtendLI_eq_integral (s : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    ∀ᵐ x ∂(volume : Measure ℝ), s < |x| →
      TauCeti.rieszTransform ℂ (1 : ℝ) (finiteIntervalZeroExtendLI s u) x =
        (Real.pi : ℂ)⁻¹ * ∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ) := by
  have hae := TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) (finiteIntervalZeroExtendLI s u)
    (isCompact_Icc (a := -s) (b := s)) (ae_finiteIntervalZeroExtendLI_eq_zero_off_Icc s u)
  have hcoe := coeFn_finiteIntervalZeroExtendLI s u
  filter_upwards [hae] with x hx hsx
  have hnot_Icc : x ∉ Icc (-s) s := fun hmem ↦ (not_le.mpr hsx) (abs_le.mpr hmem)
  rw [hx hnot_Icc]
  have hcongr : (∫ y : ℝ, TauCeti.rieszKernel (1 : ℝ) (x - y) • finiteIntervalZeroExtendLI s u y) =
      ∫ y : ℝ, (Ioo (-s) s).indicator
        (fun y ↦ (Real.pi : ℂ)⁻¹ * (u y / ((x - y : ℝ) : ℂ))) y := by
    refine integral_congr_ae (hcoe.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, rieszKernel_one_real]
    by_cases hmem : y ∈ Ioo (-s) s
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, mul_inv]
      ring
    · simp [hmem]
  rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul]

/-! ### Exterior Cauchy moment vanishing -/

private lemma integrableOn_coeFn_Ioo (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    IntegrableOn u (Ioo (-s) s) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-s) s)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo, ENNReal.ofReal_ne_top])
  exact (Lp.memLp u).integrable one_le_two

private lemma integrableOn_ofReal_mul_Ioo {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} {u : ℝ → ℂ}
    (hu : IntegrableOn u (Ioo (-s) s)) :
    IntegrableOn (fun y : ℝ ↦ (g y : ℂ) * u y) (Ioo (-s) s) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (-s) s))
  refine (hu.norm.const_mul C).mono'
    (((Complex.continuous_ofReal.comp hg).aestronglyMeasurable).mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC y (Ioo_subset_Icc_self hy)) (norm_nonneg _)

private lemma integrableOn_and_integral_finset_sum {ι : Type*} (S : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun y : ℝ ↦ ∑ i ∈ S, f i y) μ ∧
      (∫ y, ∑ i ∈ S, f i y ∂μ) = ∑ i ∈ S, ∫ y, f i y ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨hint_S, hval_S⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y : ℝ ↦ ∑ i ∈ insert a S, f i y) =
        fun y : ℝ ↦ f a y + ∑ i ∈ S, f i y := by ext y; exact Finset.sum_insert ha
    have ha_int := hf a (Finset.mem_insert_self a S)
    rw [hfun]
    exact ⟨ha_int.add hint_S,
      (integral_add ha_int hint_S).trans (by rw [hval_S, Finset.sum_insert ha])⟩

private lemma norm_sq_Lp_two_eq_integral_local {μ : Measure ℝ} (w : Lp ℂ 2 μ) :
    ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := by
  have h1 : ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ w
  have hcongr : (∫ x, ⟪w x, w x⟫_ℂ ∂μ) = ((∫ x, ‖w x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.ofReal_pow])
  rw [h1, L2.inner_def, hcongr, RCLike.re_to_complex, Complex.ofReal_re]

/-- For `u ∈ L²(-s, s)`, the exterior Cauchy integral `x ↦ ∫ y in (-s, s), u(y) / (x - y)` is
continuous on `Set.Ioi s`. -/
theorem continuousOn_cauchyIntegral_Ioi (s : ℝ) (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) :
    ContinuousOn (fun x : ℝ ↦ ∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) (Ioi s) := by
  intro x₀ (hx₀ : s < x₀)
  refine ContinuousAt.continuousWithinAt ?_
  let δ : ℝ := (x₀ - s) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hu_int := integrableOn_coeFn_Ioo s u
  refine continuousAt_of_dominated
    (bound := fun y : ℝ ↦ δ⁻¹ * ‖u y‖) ?_ ?_ (hu_int.norm.const_mul δ⁻¹) ?_
  · filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)]
      with x hx
    have hcont : ContinuousOn (fun y : ℝ ↦ (((x - y : ℝ) : ℂ))⁻¹) (Ioo (-s) s) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
        fun y hy ↦ Complex.ofReal_ne_zero.mpr (by dsimp [δ] at hx ⊢; linarith [hx.1, hy.2])
    exact (hu_int.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioo)).congr
      (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm)
  · filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)]
      with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hxy : δ ≤ |x - y| := by
      rw [abs_of_pos (by dsimp [δ] at hx; linarith [hx.1, hy.2])]
      dsimp [δ] at hx ⊢; linarith [hx.1, hy.2]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hxy) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hne : ((x₀ - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.2])
    exact continuousAt_const.div
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt hne

/-- Laurent moment series of the exterior Cauchy integral on `Set.Ioi s` for `0 < s`. -/
theorem hasSum_cauchyIntegral_Ioi {s : ℝ} (hs : 0 < s)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s))) {x : ℝ} (hx : s < x) :
    HasSum (fun k : ℕ ↦ (∫ y in Ioo (-s) s, u y * (y : ℂ) ^ k) / (x : ℂ) ^ (k + 1))
      (∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) := by
  have hx_pos : 0 < x := hs.trans hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hu_int := integrableOn_coeFn_Ioo s u
  have hsum_r : Summable (fun k : ℕ ↦ (s / x) ^ k * x⁻¹) :=
    (summable_geometric_of_lt_one (div_nonneg hs.le hx_pos.le) ((div_lt_one hx_pos).2 hx)).mul_right
      x⁻¹
  have hterm_eq : ∀ k : ℕ,
      (∫ y in Ioo (-s) s, u y * (y : ℂ) ^ k) / (x : ℂ) ^ (k + 1) =
        ∫ y in Ioo (-s) s, (u y * (y : ℂ) ^ k) / (x : ℂ) ^ (k + 1) :=
    fun _ ↦ (integral_div _ _).symm
  simp_rw [hterm_eq]
  refine hasSum_integral_of_dominated_convergence
    (fun k y ↦ ‖u y‖ * ((s / x) ^ k * x⁻¹))
    (fun k ↦ (hu_int.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.pow k).aestronglyMeasurable).mul_const ((x : ℂ) ^ (k + 1))⁻¹
      |>.congr (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm))
    (fun k ↦ ?_)
    (ae_of_all _ fun y ↦ hsum_r.mul_left ‖u y‖)
    ((hu_int.norm.mul_const (∑' k : ℕ, (s / x) ^ k * x⁻¹)).congr
      (ae_of_all _ fun y ↦ tsum_mul_left.symm)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hys : |y| ≤ s := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx_pos.le, pow_succ, div_pow]
    have hpow : |y| ^ k ≤ s ^ k := pow_le_pow_left₀ (abs_nonneg y) hys k
    calc ‖u y‖ * |y| ^ k / (x ^ k * x)
        ≤ ‖u y‖ * s ^ k / (x ^ k * x) := by gcongr
      _ = ‖u y‖ * (s ^ k / x ^ k * x⁻¹) := by field_simp [hx_pos.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hys : |y| < s := abs_lt.mpr hy
    have hrat : ‖(y : ℂ) / (x : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg hx_pos.le, div_lt_one hx_pos]
      exact hys.trans hx
    have hgeom := (hasSum_geometric_of_norm_lt_one hrat).mul_left (u y * (x : ℂ)⁻¹)
    have hfun : (fun k : ℕ ↦ u y * (x : ℂ)⁻¹ * ((y : ℂ) / (x : ℂ)) ^ k) =
        fun k : ℕ ↦ (u y * (y : ℂ) ^ k) / (x : ℂ) ^ (k + 1) := by
      ext k; rw [div_pow, pow_succ]; ring
    have hval : u y * (x : ℂ)⁻¹ * (1 - (y : ℂ) / (x : ℂ))⁻¹ = u y / ((x - y : ℝ) : ℂ) := by
      have hxy : (x : ℂ) - (y : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr (hy.2.trans hx)).ne'
      rw [Complex.ofReal_sub]; field_simp [hx_ne, hxy]
    rwa [hfun, hval] at hgeom

private lemma eqOn_zero_open_of_ae_zero {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℂ}
    (hF : ContinuousOn F U) (hae : ∀ᵐ x ∂(volume.restrict U), F x = 0) :
    ∀ x ∈ U, F x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hcont : ContinuousAt F x₀ := hF.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hcont.eventually_ne hne).and (hU.mem_nhds hx₀))
  let J : Set ℝ := Ioo (x₀ - r / 2) (x₀ + r / 2)
  have hJ_sub_U : J ⊆ U := fun x hx ↦
    (hr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2
  have hJ_ne : J ⊆ {x : ℝ | F x ≠ 0} := fun x hx ↦
    (hr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1
  have hae_J : ∀ᵐ x ∂(volume.restrict J), F x = 0 :=
    hae.filter_mono (ae_mono (Measure.restrict_mono hJ_sub_U le_rfl))
  have hvol_zero : (volume.restrict J) {x : ℝ | F x ≠ 0} = 0 := ae_iff.mp hae_J
  rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_right.mpr hJ_ne, Real.volume_Ioo]
    at hvol_zero
  exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < x₀ + r / 2 - (x₀ - r / 2))).ne' hvol_zero

private lemma geom_sum_div_sub {w z : ℂ} (hwz : w - z ≠ 0) :
    ∀ n : ℕ, w ^ (n + 1) / (w - z) =
      (∑ j ∈ Finset.range (n + 1), w ^ (n - j) * z ^ j) + z ^ (n + 1) / (w - z)
  | 0 => by simp; field_simp [hwz]; ring
  | n + 1 => by
    have ih := geom_sum_div_sub hwz n
    have hstep : w ^ (n + 2) / (w - z) = w * (w ^ (n + 1) / (w - z)) := by
      rw [pow_succ']; ring
    have hrem : w * (z ^ (n + 1) / (w - z)) = z ^ (n + 1) + z ^ (n + 2) / (w - z) := by
      rw [pow_succ' z (n + 1)]; field_simp [hwz]; ring
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), w * (w ^ (n - j) * z ^ j) =
        ∑ j ∈ Finset.range (n + 1), w ^ (n + 1 - j) * z ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n + 1 := Finset.mem_range.mp hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ']; ring
    rw [hstep, ih, mul_add, hrem, Finset.mul_sum, hsum_eq,
      Finset.sum_range_succ _ (n + 1), Nat.sub_self, pow_zero, one_mul]
    ring

/-- If `0 < s` and `∫ y in (-s, s), u(y) / (x - y) = 0` for a.e. `x ∈ Set.Ioi s`, then every
polynomial moment `∫ y in (-s, s), u(y) * y ^ k` vanishes. -/
theorem integral_mul_pow_eq_zero_of_ae_cauchyIntegral_eq_zero {s : ℝ} (hs : 0 < s)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s)))
    (hzero : ∀ᵐ x ∂(volume.restrict (Ioi s)),
      (∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) = 0)
    (k : ℕ) :
    ∫ y in Ioo (-s) s, u y * (y : ℂ) ^ k = 0 := by
  have hF0 : ∀ x ∈ Ioi s, (∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) = 0 :=
    eqOn_zero_open_of_ae_zero isOpen_Ioi (continuousOn_cauchyIntegral_Ioi s u) hzero
  have hu_int := integrableOn_coeFn_Ioo s u
  let M : ℝ := ∫ y in Ioo (-s) s, ‖u y‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    suffices hnorm0 : ∀ ε > (0 : ℝ), ‖∫ y in Ioo (-s) s, u y * (y : ℂ) ^ n‖ ≤ ε by
      refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      simpa using hnorm0 ε hε
    intro ε hε
    let x : ℝ := s + (s ^ (n + 1) * M + 1) / ε
    have hsub_x : x - s = (s ^ (n + 1) * M + 1) / ε := by dsimp [x]; ring
    have hxs_pos : 0 < x - s := by rw [hsub_x]; positivity
    have hx : s < x := by linarith
    have hFx : (x : ℂ) ^ (n + 1) * ∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ) = 0 := by
      rw [hF0 x hx, mul_zero]
    have hint_pow : ∀ j : ℕ, IntegrableOn (fun y : ℝ ↦ u y * (y : ℂ) ^ j) (Ioo (-s) s) :=
      fun j ↦ (integrableOn_ofReal_mul_Ioo (continuous_pow j) hu_int).congr_fun
        (fun y _ ↦ by dsimp only; rw [Complex.ofReal_pow, mul_comm]) measurableSet_Ioo
    have hint_rem : IntegrableOn
        (fun y : ℝ ↦ u y * ((y : ℂ) ^ (n + 1) / ((x - y : ℝ) : ℂ))) (Ioo (-s) s) :=
      (hu_int.norm.mul_const (s ^ (n + 1) / (x - s))).mono'
        (hu_int.aestronglyMeasurable.mul
          (((by fun_prop : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (n + 1)) (Ioo (-s) s)).div
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
            fun y hy ↦ Complex.ofReal_ne_zero.mpr (by dsimp; linarith [hy.2])).aestronglyMeasurable
            measurableSet_Ioo))
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.2])]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity)
              (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (n + 1))
              hxs_pos (by linarith [hy.2]))
            (norm_nonneg _))
    obtain ⟨hsum_int, hsum_val⟩ := integrableOn_and_integral_finset_sum (Finset.range (n + 1))
      (μ := volume.restrict (Ioo (-s) s)) fun j _ ↦ (hint_pow j).const_mul ((x : ℂ) ^ (n - j))
    have hdecomp :
        ((x : ℂ) ^ (n + 1) * ∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) =
          (∑ j ∈ Finset.range (n + 1),
            (x : ℂ) ^ (n - j) * ∫ y in Ioo (-s) s, u y * (y : ℂ) ^ j) +
            ∫ y in Ioo (-s) s, u y * ((y : ℂ) ^ (n + 1) / ((x - y : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      have hpt : EqOn (fun y : ℝ ↦ (x : ℂ) ^ (n + 1) * (u y / ((x - y : ℝ) : ℂ)))
          (fun y : ℝ ↦ (∑ j ∈ Finset.range (n + 1), (x : ℂ) ^ (n - j) * (u y * (y : ℂ) ^ j)) +
            u y * ((y : ℂ) ^ (n + 1) / ((x - y : ℝ) : ℂ))) (Ioo (-s) s) := fun y hy ↦ by
        have hwz : (x : ℂ) - (y : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hy.2] : x - y ≠ 0)
        have hg := congrArg (u y * ·) (geom_sum_div_sub hwz n)
        dsimp only at hg ⊢
        rw [Complex.ofReal_sub, show (x : ℂ) ^ (n + 1) * (u y / ((x : ℂ) - (y : ℂ))) =
          u y * ((x : ℂ) ^ (n + 1) / ((x : ℂ) - (y : ℂ))) by ring, hg, mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_add hsum_int hint_rem, hsum_val]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    rw [hFx, Finset.sum_range_succ] at hdecomp
    have hprev : ∑ j ∈ Finset.range n,
        (x : ℂ) ^ (n - j) * (∫ y in Ioo (-s) s, u y * (y : ℂ) ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), mul_zero]
    rw [hprev, zero_add, Nat.sub_self, pow_zero, one_mul] at hdecomp
    have hmn_eq : (∫ y in Ioo (-s) s, u y * (y : ℂ) ^ n) =
        -∫ y in Ioo (-s) s, u y * ((y : ℂ) ^ (n + 1) / ((x - y : ℝ) : ℂ)) := by
      linear_combination -hdecomp
    rw [hmn_eq, norm_neg]
    calc ‖∫ y in Ioo (-s) s, u y * ((y : ℂ) ^ (n + 1) / ((x - y : ℝ) : ℂ))‖
        ≤ ∫ y in Ioo (-s) s, ‖u y * ((y : ℂ) ^ (n + 1) / ((x - y : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioo (-s) s, (s ^ (n + 1) / (x - s)) * ‖u y‖ := by
          refine setIntegral_mono_on hint_rem.norm (hu_int.norm.const_mul _) measurableSet_Ioo
            fun y hy ↦ ?_
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.2]), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity)
              (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (n + 1))
              hxs_pos (by linarith [hy.2]))
            (norm_nonneg _)
      _ = (s ^ (n + 1) / (x - s)) * M := integral_const_mul _ _
      _ = (s ^ (n + 1) * M / (s ^ (n + 1) * M + 1)) * ε := by
          rw [hsub_x]
          field_simp [hε.ne', (by positivity : s ^ (n + 1) * M + 1 ≠ 0)]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)) hε.le
      _ = ε := one_mul ε

/-- **Exterior Cauchy moment vanishing**: if `0 < s`, `u ∈ L²(-s, s)`, and
`∫ y in Set.Ioo (-s) s, u y / (x - y) = 0` for almost every `x ∈ Set.Ioi s`, then `u = 0`. -/
theorem eq_zero_of_ae_cauchyIntegral_eq_zero {s : ℝ} (hs : 0 < s)
    (u : Lp ℂ 2 (volume.restrict (Ioo (-s) s)))
    (hzero : ∀ᵐ x ∂(volume.restrict (Ioi s)),
      (∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) = 0) :
    u = 0 := by
  have hmom := integral_mul_pow_eq_zero_of_ae_cauchyIntegral_eq_zero hs u hzero
  have hu_int := integrableOn_coeFn_Ioo s u
  have hpoly : ∀ P : ℝ[X], ∫ y in Ioo (-s) s, ((P.eval y : ℝ) : ℂ) * u y = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      have hp_int := integrableOn_ofReal_mul_Ioo p.continuous hu_int
      have hq_int := integrableOn_ofReal_mul_Ioo q.continuous hu_int
      have hcongr : (fun y : ℝ ↦ (((p + q).eval y : ℝ) : ℂ) * u y) =
          fun y : ℝ ↦ ((p.eval y : ℝ) : ℂ) * u y + ((q.eval y : ℝ) : ℂ) * u y := by
        ext y; rw [eval_add, Complex.ofReal_add, add_mul]
      rw [hcongr, integral_add hp_int hq_int, hp, hq, add_zero]
    | monomial k a =>
      have hcongr : (fun y : ℝ ↦ (((monomial k a).eval y : ℝ) : ℂ) * u y) =
          fun y : ℝ ↦ (a : ℂ) * (u y * (y : ℂ) ^ k) := by
        ext y; rw [eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]; ring
      rw [hcongr, integral_const_mul, hmom k, mul_zero]
  have hreal_cont : ∀ g : ℝ → ℝ, Continuous g →
      ∫ y in Ioo (-s) s, (g y : ℂ) * u y = 0 := by
    intro g hg
    let g_c : C(Icc (-s) s, ℝ) := ⟨(Icc (-s) s).domRestrict g, hg.continuousOn.domRestrict⟩
    have hmem : g_c ∈ closure (polynomialFunctions (Icc (-s) s) : Set C(Icc (-s) s, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure (Icc (-s) s)]
      trivial
    rw [Metric.mem_closure_iff] at hmem
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    let M : ℝ := ∫ y in Ioo (-s) s, ‖u y‖
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    have hδ : 0 < ε / (M + 1) := div_pos hε (by positivity)
    obtain ⟨f_p, hf_p, hdist⟩ := hmem (ε / (M + 1)) hδ
    rw [polynomialFunctions_coe] at hf_p
    obtain ⟨P, rfl⟩ := hf_p
    have hg_int := integrableOn_ofReal_mul_Ioo hg hu_int
    have hP_int := integrableOn_ofReal_mul_Ioo P.continuous hu_int
    rw [zero_add, ← sub_zero (∫ y in Ioo (-s) s, (g y : ℂ) * u y), ← hpoly P,
      ← integral_sub hg_int hP_int]
    calc ‖∫ y in Ioo (-s) s, ((g y : ℂ) * u y - ((P.eval y : ℝ) : ℂ) * u y)‖
        ≤ ∫ y in Ioo (-s) s, ‖(g y : ℂ) * u y - ((P.eval y : ℝ) : ℂ) * u y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioo (-s) s, (ε / (M + 1)) * ‖u y‖ := by
          refine setIntegral_mono_on (hg_int.sub hP_int).norm (hu_int.norm.const_mul _)
            measurableSet_Ioo fun y hy ↦ ?_
          have hpt := (ContinuousMap.dist_lt_iff hδ).mp hdist ⟨y, Ioo_subset_Icc_self hy⟩
          have habs : |g y - P.eval y| ≤ ε / (M + 1) := by simpa [Real.dist_eq, g_c] using hpt.le
          rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = (ε / (M + 1)) * M := integral_const_mul _ _
      _ = ε * (M / (M + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)) hε.le
      _ = ε := mul_one ε
  let v := finiteIntervalZeroExtendLI s u
  have hv_orth : ∀ w : Lp ℂ 2 (volume : Measure ℝ), ⟪w, v⟫_ℂ = 0 := by
    refine (Lp.dense_setOf_continuous_hasCompactSupport (X := ℝ) (E := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction ?_ (isClosed_eq (by fun_prop) continuous_const)
    rintro w ⟨h, hh_cont, _, hwh⟩
    rw [L2.inner_def]
    have hcongr : (∫ y : ℝ, ⟪w y, v y⟫_ℂ) =
        ∫ y in Ioo (-s) s, starRingEnd ℂ (h y) * u y := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hwh, coeFn_finiteIntervalZeroExtendLI s u] with y hy1 hy2
      rw [hy1, hy2]
      by_cases hy : y ∈ Ioo (-s) s <;> simp [hy, RCLike.inner_apply, mul_comm]
    rw [hcongr]
    have hre_int : IntegrableOn (fun y : ℝ ↦ ((h y).re : ℂ) * u y) (Ioo (-s) s) :=
      integrableOn_ofReal_mul_Ioo (g := fun y ↦ (h y).re)
        (Complex.continuous_re.comp hh_cont) hu_int
    have him_int : IntegrableOn (fun y : ℝ ↦ Complex.I * (((h y).im : ℂ) * u y)) (Ioo (-s) s) :=
      (integrableOn_ofReal_mul_Ioo (g := fun y ↦ (h y).im)
        (Complex.continuous_im.comp hh_cont) hu_int).const_mul Complex.I
    have hsplit_conj : (fun y : ℝ ↦ starRingEnd ℂ (h y) * u y) =
        fun y : ℝ ↦ ((h y).re : ℂ) * u y - Complex.I * (((h y).im : ℂ) * u y) := by
      ext y
      have hh : starRingEnd ℂ (h y) = ((h y).re : ℂ) - Complex.I * ((h y).im : ℂ) := by
        apply Complex.ext <;> simp
      rw [hh]; ring
    rw [hsplit_conj, integral_sub hre_int him_int, integral_const_mul,
      hreal_cont (fun y ↦ (h y).re) (Complex.continuous_re.comp hh_cont),
      hreal_cont (fun y ↦ (h y).im) (Complex.continuous_im.comp hh_cont), mul_zero, sub_self]
  have hv0 : finiteIntervalZeroExtendLI s u = 0 := inner_self_eq_zero.mp (hv_orth v)
  rw [← finiteIntervalRestrictCLM_finiteIntervalZeroExtendLI s u, hv0, map_zero]

/-! ### Koppelman–Pincus / Widom injectivity and spectral-edge uniqueness -/

private lemma norm_rieszTransform_one_apply (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖TauCeti.rieszTransform ℂ (1 : ℝ) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.norm_fourier_eq (TauCeti.rieszTransform ℂ (1 : ℝ) v), TauCeti.fourier_rieszTransform,
    ← Lp.norm_fourier_eq v, norm_sq_Lp_two_eq_integral_local, norm_sq_Lp_two_eq_integral_local]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 v),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ), Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)]
    with ξ h1 h2 hξ
  rw [h1, Pi.smul_apply', smul_eq_mul, norm_mul, h2, TauCeti.rieszSymbol_apply, norm_mul,
    norm_neg, Complex.norm_I, one_mul, Complex.norm_real, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr hξ), one_mul]

/-- For every `s : ℝ` and `c : ℂ` with `‖c‖ < 1`, `I - c • finiteHilbertCLM s` is an invertible
bounded operator on `L²(-s, s)`. -/
theorem isUnit_id_sub_smul_finiteHilbertCLM_of_norm_lt_one (s : ℝ) {c : ℂ} (hc : ‖c‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
      c • finiteHilbertCLM s) := by
  have hnorm : ‖c • finiteHilbertCLM s‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg c) (norm_finiteHilbertCLM_le s)).trans_lt hc
  exact isUnit_one_sub_of_norm_lt_one hnorm

/-- For every `s : ℝ` and `c : ℂ` with `c.re ≠ 0`, `I - c • finiteHilbertCLM s` is injective on
`L²(-s, s)`. -/
theorem injective_id_sub_smul_finiteHilbertCLM_of_re_ne_zero (s : ℝ) {c : ℂ} (hc : c.re ≠ 0) :
    Function.Injective
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        c • finiteHilbertCLM s) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, sub_eq_zero] at hu
  let w := finiteHilbertCLM s u
  have hskew : (⟪w, u⟫_ℂ).re = 0 := by
    have h1 : ⟪w, u⟫_ℂ = -star ⟪w, u⟫_ℂ := by
      calc ⟪w, u⟫_ℂ = ⟪finiteHilbertCLM s u, u⟫_ℂ := rfl
        _ = ⟪u, ContinuousLinearMap.adjoint (finiteHilbertCLM s) u⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right _ u u).symm
        _ = -⟪u, w⟫_ℂ := by rw [adjoint_finiteHilbertCLM, neg_apply, inner_neg_right]
        _ = -star ⟪w, u⟫_ℂ := by rw [Complex.star_def, inner_conj_symm]
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
    linarith
  have hval : (⟪w, u⟫_ℂ).re = c.re * ‖w‖ ^ 2 := by
    conv_lhs => rw [hu]
    rw [inner_smul_right, @inner_self_eq_norm_sq_to_K ℂ]
    simp [Complex.mul_re, sq]
  rw [hskew] at hval
  have hw0 : w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hval.symm).resolve_left hc))
  rw [hu, show finiteHilbertCLM s u = w from rfl, hw0, smul_zero]

/-- **Koppelman–Pincus / Widom injectivity**: for `0 < s` and every `c : ℂ` with `‖c‖ ≤ 1`,
`I - c • finiteHilbertCLM s` is injective on `L²(-s, s)`. -/
theorem injective_id_sub_smul_finiteHilbertCLM_of_norm_le_one {s : ℝ} (hs : 0 < s) {c : ℂ}
    (hc : ‖c‖ ≤ 1) :
    Function.Injective
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        c • finiteHilbertCLM s) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, sub_eq_zero] at hu
  rcases hc.lt_or_eq with hlt | heq
  · have hnorm_u : ‖u‖ ≤ ‖c‖ * ‖u‖ := by
      conv_lhs => rw [hu]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (((ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right (norm_finiteHilbertCLM_le s) (norm_nonneg u))).trans_eq
          (one_mul _))
        (norm_nonneg c)
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u))
  · let v := finiteIntervalZeroExtendLI s u
    let Hv := TauCeti.rieszTransform ℂ (1 : ℝ) v
    have hHv_norm : ‖Hv‖ = ‖u‖ :=
      (norm_rieszTransform_one_apply v).trans ((finiteIntervalZeroExtendLI s).norm_map _)
    have hrest_norm : ‖finiteIntervalRestrictCLM s Hv‖ = ‖u‖ := by
      have h1 := congrArg norm hu
      rw [norm_smul, heq, one_mul, finiteHilbertCLM_apply] at h1
      exact h1.symm
    have hsplit := norm_sq_eq_norm_finiteIntervalRestrictCLM_sq_add s Hv
    rw [hHv_norm, hrest_norm] at hsplit
    have hext_int_zero : ∫ x in (Ioo (-s) s)ᶜ, ‖Hv x‖ ^ 2 = 0 := by linarith
    have hext_ae : ∀ᵐ x ∂(volume.restrict (Ioo (-s) s)ᶜ), ‖Hv x‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (((Lp.memLp Hv).integrable_norm_pow two_ne_zero).integrableOn)).mp hext_int_zero
    rw [ae_restrict_iff' measurableSet_Ioo.compl] at hext_ae
    have hae_Ioi : ∀ᵐ x ∂(volume.restrict (Ioi s)),
        (∫ y in Ioo (-s) s, u y / ((x - y : ℝ) : ℂ)) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hext_ae, ae_rieszTransform_finiteIntervalZeroExtendLI_eq_integral s u]
        with x hx1 hx2 (hxs : s < x)
      have hHv0 : Hv x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hx1 fun h ↦ hxs.not_gt h.2))
      have hker := hx2 (hxs.trans_le (le_abs_self x))
      change Hv x = _ at hker
      rw [hHv0] at hker
      exact (mul_eq_zero.mp hker.symm).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact eq_zero_of_ae_cauchyIntegral_eq_zero hs u hae_Ioi

/-- Spectral-edge injectivity at `c = Complex.I`: for `0 < s`,
`I - Complex.I • finiteHilbertCLM s` is injective on `L²(-s, s)`. -/
theorem injective_id_sub_I_smul_finiteHilbertCLM {s : ℝ} (hs : 0 < s) :
    Function.Injective
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s) :=
  injective_id_sub_smul_finiteHilbertCLM_of_norm_le_one hs (by simp)

/-- For `0 < s`, `I - Complex.I • finiteHilbertCLM s` has dense range in `L²(-s, s)`. -/
theorem denseRange_id_sub_I_smul_finiteHilbertCLM {s : ℝ} (hs : 0 < s) :
    DenseRange
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s) := by
  let T := ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
    Complex.I • finiteHilbertCLM s
  have hT_sa : ContinuousLinearMap.adjoint T = T := by
    have hsa := isSelfAdjoint_I_smul_finiteHilbertCLM s
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hsa
    rw [show T = ContinuousLinearMap.id ℂ _ - Complex.I • finiteHilbertCLM s from rfl,
      map_sub, ContinuousLinearMap.adjoint_id, hsa]
  have hrange : Set.range T = (LinearMap.range T.toLinearMap :
      Set (Lp ℂ 2 (volume.restrict (Ioo (-s) s)))) := rfl
  change Dense (Set.range T)
  rw [hrange, Submodule.dense_iff_topologicalClosure_eq_top]
  have horth_bot : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hTw0 : T w = 0 := by
      have h1 := hw (T (T w)) ⟨T w, rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_right, hT_sa] at h1
      exact inner_self_eq_zero.mp h1
    exact injective_id_sub_I_smul_finiteHilbertCLM hs (by simpa [T] using hTw0)
  rw [← (LinearMap.range T.toLinearMap).orthogonal_orthogonal_eq_closure, horth_bot,
    Submodule.eq_top_iff']
  intro x
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [Submodule.mem_bot] at hy
  subst hy
  simp

/-- Unique solvability of `(I - Complex.I • finiteHilbertCLM s) u = f` for `0 < s` and
`f ∈ Set.range (I - Complex.I • finiteHilbertCLM s)`. -/
theorem existsUnique_id_sub_I_smul_finiteHilbertCLM_of_mem_range {s : ℝ} (hs : 0 < s)
    {f : Lp ℂ 2 (volume.restrict (Ioo (-s) s))}
    (hf : f ∈ Set.range
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s)) :
    ∃! u : Lp ℂ 2 (volume.restrict (Ioo (-s) s)),
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s) u = f := by
  obtain ⟨u, rfl⟩ := hf
  exact ⟨u, rfl, fun v hv ↦ injective_id_sub_I_smul_finiteHilbertCLM hs hv⟩

/-- Pointwise uniqueness on `Set.Ioo (-s) s` for continuous representatives solving the same
equation `(I - Complex.I • finiteHilbertCLM s) u_lp = f`. -/
theorem eqOn_of_id_sub_I_smul_finiteHilbertCLM_eq {s : ℝ} (hs : 0 < s) {u₁ u₂ : ℝ → ℂ}
    (hu₁ : ContinuousOn u₁ (Ioo (-s) s)) (hu₂ : ContinuousOn u₂ (Ioo (-s) s))
    (u₁_lp u₂_lp : Lp ℂ 2 (volume.restrict (Ioo (-s) s)))
    (hu₁_lp : (u₁_lp : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)] u₁)
    (hu₂_lp : (u₂_lp : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-s) s)] u₂)
    (heq : (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s) u₁_lp =
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s) u₂_lp) :
    EqOn u₁ u₂ (Ioo (-s) s) := by
  have hlp : u₁_lp = u₂_lp := injective_id_sub_I_smul_finiteHilbertCLM hs heq
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo (-s) s)), (u₁ - u₂) x = 0 := by
    filter_upwards [hu₁_lp.symm.trans (hlp ▸ hu₂_lp)] with x hx
    exact sub_eq_zero.mpr hx
  intro x hx
  exact sub_eq_zero.mp (eqOn_zero_open_of_ae_zero isOpen_Ioo (hu₁.sub hu₂) hae x hx)

/-! ### Continuous-spectrum ill-posedness at `c = Complex.I` -/

private lemma integral_Iic_inv_sub_sq {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun ξ : ℝ ↦ ((ω - ξ) ^ 2)⁻¹) (Iic (0 : ℝ)) ∧
      (∫ ξ in Iic (0 : ℝ), ((ω - ξ) ^ 2)⁻¹) = ω⁻¹ := by
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi ω) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hω
  have hrpow_val : (∫ t in Ioi ω, t ^ (-2 : ℝ)) = ω⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hω]
    have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    ring
  have hcongr_Ioi : EqOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi ω) := by
    intro t (ht : ω < t)
    have ht0 : 0 < t := hω.trans ht
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hsq_Ioi_int : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi ω) :=
    hrpow_int.congr_fun (fun t ht ↦ (hcongr_Ioi ht).symm) measurableSet_Ioi
  have hsq_Ioi_val : (∫ t in Ioi ω, (t ^ 2)⁻¹) = ω⁻¹ :=
    (setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi).trans hrpow_val
  have hmp : MeasurePreserving (fun ξ : ℝ ↦ ω - ξ) volume volume :=
    Measure.measurePreserving_sub_left volume ω
  have hpre : (fun ξ : ℝ ↦ ω - ξ) ⁻¹' Ioi ω = Iio (0 : ℝ) := by
    ext ξ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hIio_int : IntegrableOn (fun ξ : ℝ ↦ ((ω - ξ) ^ 2)⁻¹) (Iio (0 : ℝ)) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft ω).measurableEmbedding).mpr
      hsq_Ioi_int
  refine ⟨hIio_int.congr_set_ae Iio_ae_eq_Iic.symm, ?_⟩
  rw [integral_Iic_eq_integral_Iio, ← hpre]
  exact (hmp.setIntegral_preimage_emb (Homeomorph.subLeft ω).measurableEmbedding
    (fun z : ℝ ↦ (z ^ 2)⁻¹) (Ioi ω)).trans hsq_Ioi_val

/-- **Continuous-spectrum ill-posedness**: for `0 < s` and every `ε > 0`, there exists a unit
vector `u ∈ L²(-s, s)` with `‖(I - Complex.I • finiteHilbertCLM s) u‖ < ε`. -/
theorem exists_norm_eq_one_and_norm_id_sub_I_smul_finiteHilbertCLM_lt {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Lp ℂ 2 (volume.restrict (Ioo (-s) s)),
      ‖u‖ = 1 ∧
        ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
          Complex.I • finiteHilbertCLM s) u‖ < ε := by
  let T := ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
    Complex.I • finiteHilbertCLM s
  let ω : ℝ := 2 / (Real.pi ^ 2 * s * ε ^ 2) + 1
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  let c : ℝ := (Real.sqrt (2 * s))⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = (2 * s)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  let f : ℝ → ℂ := fun x ↦ (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * x)
  have hf_cont : Continuous f := by fun_prop
  have hf_norm : ∀ x : ℝ, ‖f x‖ = c := fun x ↦ by
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  have : IsFiniteMeasure (volume.restrict (Ioo (-s) s)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo, ENNReal.ofReal_ne_top])
  have hf_memLp : MemLp f 2 (volume.restrict (Ioo (-s) s)) :=
    (memLp_top_of_bound hf_cont.aestronglyMeasurable c (.of_forall fun x ↦ (hf_norm x).le))
      |>.mono_exponent le_top
  let u : Lp ℂ 2 (volume.restrict (Ioo (-s) s)) := hf_memLp.toLp f
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_sq_Lp_two_eq_integral_local u]
    have hcongr : (∫ x in Ioo (-s) s, ‖u x‖ ^ 2) = ∫ _ in Ioo (-s) s, c ^ 2 :=
      integral_congr_ae (hf_memLp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, hf_norm])
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith), hc_sq]
    field_simp [hs.ne']; ring
  have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  refine ⟨u, hu_norm, ?_⟩
  let v := finiteIntervalZeroExtendLI s u
  let v₀ : ℝ → ℂ := (Ioo (-s) s).indicator f
  have hv_ae : (v : ℝ → ℂ) =ᵐ[volume] v₀ := by
    filter_upwards [coeFn_finiteIntervalZeroExtendLI s u,
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioo).mp hf_memLp.coeFn_toLp]
      with x hx1 hx2
    exact hx1.trans hx2
  have hv₀_int : Integrable v₀ volume :=
    IntegrableOn.integrable_indicator
      ((hf_cont.continuousOn (s := Icc (-s) s)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo
  have hv₀_l2 : MemLp v₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hf_memLp
  have hveq : v = hv₀_l2.toLp v₀ := Lp.ext (hv_ae.trans (MemLp.coeFn_toLp hv₀_l2).symm)
  have hFv : (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 v₀ := by
    rw [hveq]; exact hv₀_int.coeFn_fourier_toLp hv₀_l2
  have hFv₀_le : ∀ ξ ≤ (0 : ℝ), ‖𝓕 v₀ ξ‖ ^ 2 ≤ (c / Real.pi) ^ 2 * ((ω - ξ) ^ 2)⁻¹ := by
    intro ξ hξ
    have hωξ : 0 < ω - ξ := by linarith
    have hck : 2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hωξ.ne')
    have hFeq : 𝓕 v₀ ξ =
        (c : ℂ) * ∫ x in (-s)..s,
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * x) := by
      rw [Real.fourier_eq']
      have hcongr : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (inner ℝ x ξ : ℝ)) * Complex.I) •
          v₀ x) =
          (Ioo (-s) s).indicator (fun x : ℝ ↦ (c : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * x)) := by
        ext x
        by_cases hx : x ∈ Ioo (-s) s
        · simp only [v₀, f, indicator_of_mem hx, smul_eq_mul]
          rw [← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
        · simp [v₀, hx]
      rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -s ≤ s)]
    have hd : ∀ x ∈ uIcc (-s) s,
        HasDerivAt (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * t) /
            (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
        have hsl : (t⁻¹ : ℝ) • (((x + t : ℝ) : ℂ) - (x : ℂ)) = 1 := by
          rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, add_sub_cancel_left,
            inv_mul_cancel₀ ht_c]
        rw [hsl, dist_self]; exact hη
      have hlin : HasDerivAt
          (fun t : ℝ ↦ 2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * (t : ℂ))
          (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ)) x := by
        simpa using h1.const_mul (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ))
      exact (hlin.cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hck)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * x)).intervalIntegrable
        (μ := volume) _ _)
    rw [hFeq, hftc]
    have hnorm_bound : ‖(c : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * (s : ℂ)) /
            (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * ((-s : ℝ) : ℂ)) /
            (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ)))‖ ≤
        (c / Real.pi) * (ω - ξ)⁻¹ := by
      rw [← sub_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_div]
      have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * (s : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * ((-s : ℝ) : ℂ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp, Complex.norm_exp]
        have hre1 : (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * (s : ℂ)).re = 0 := by simp
        have hre2 : (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * ((-s : ℝ) : ℂ)).re = 0 := by
          simp
        rw [hre1, hre2, Real.exp_zero]; norm_num
      have hden : ‖2 * (Real.pi : ℂ) * Complex.I * ((ω - ξ : ℝ) : ℂ)‖ =
          2 * Real.pi * (ω - ξ) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hωξ.le]
      rw [hden]
      calc c * (‖Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * (s : ℂ)) -
              Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * ((-s : ℝ) : ℂ))‖ /
            (2 * Real.pi * (ω - ξ)))
          ≤ c * (2 / (2 * Real.pi * (ω - ξ))) := by gcongr
        _ = (c / Real.pi) * (ω - ξ)⁻¹ := by field_simp [Real.pi_ne_zero, hωξ.ne']
    calc ‖(c : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * (s : ℂ)) /
                (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ)) -
              Complex.exp (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ) * ((-s : ℝ) : ℂ)) /
                (2 * Real.pi * Complex.I * ((ω - ξ : ℝ) : ℂ)))‖ ^ 2
        ≤ ((c / Real.pi) * (ω - ξ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_bound 2
      _ = (c / Real.pi) ^ 2 * ((ω - ξ) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
  let Tv := v - Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) v
  have hTu_eq : T u = finiteIntervalRestrictCLM s Tv := by
    simp only [T, Tv, v, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      finiteHilbertCLM_apply, map_sub, map_smul,
      finiteIntervalRestrictCLM_finiteIntervalZeroExtendLI]
  have hTu_le_Tv : ‖T u‖ ≤ ‖Tv‖ := by
    rw [hTu_eq]
    exact (ContinuousLinearMap.le_opNorm _ Tv).trans
      ((mul_le_mul_of_nonneg_right (norm_finiteIntervalRestrictCLM_le s) (norm_nonneg Tv)).trans_eq
        (one_mul _))
  have hTv_sq : ‖Tv‖ ^ 2 ≤ 2 / (Real.pi ^ 2 * s * ω) := by
    rw [← Lp.norm_fourier_eq Tv, norm_sq_Lp_two_eq_integral_local (𝓕 Tv)]
    have hFTv_eq : 𝓕 Tv = 𝓕 v - Complex.I • (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 v :
        Lp ℂ 2 (volume : Measure ℝ)) := by
      have hTv_add : Tv = v + (-Complex.I) • TauCeti.rieszTransform ℂ (1 : ℝ) v := by
        simp [Tv, sub_eq_add_neg]
      rw [hTv_add, FourierTransform.fourier_add, FourierTransform.fourier_smul,
        TauCeti.fourier_rieszTransform, neg_smul, ← sub_eq_add_neg]
    rw [hFTv_eq]
    have hae_FTv : ∀ᵐ ξ ∂(volume : Measure ℝ),
        ‖((𝓕 v - Complex.I • (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 v :
          Lp ℂ 2 (volume : Measure ℝ))) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 =
          (Iic (0 : ℝ)).indicator (fun ξ ↦ 4 * ‖𝓕 v₀ ξ‖ ^ 2) ξ := by
      filter_upwards [Lp.coeFn_sub (𝓕 v)
          (Complex.I • (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 v : Lp ℂ 2 (volume : Measure ℝ))),
        Lp.coeFn_smul Complex.I
          (TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 v : Lp ℂ 2 (volume : Measure ℝ)),
        Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 v),
        TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hFv,
        Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with ξ h1 h2 h3 h4 h5 hξ0
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.smul_apply', h4, h5, smul_eq_mul,
        smul_eq_mul]
      rcases lt_or_gt_of_ne hξ0 with hneg | hpos
      · have hsym : TauCeti.rieszSymbol (1 : ℝ) ξ = Complex.I := by
          rw [TauCeti.rieszSymbol_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
            one_mul, Real.norm_eq_abs, abs_of_neg hneg, div_neg_self hneg.ne]
          simp
        rw [hsym, indicator_of_mem (mem_Iic.mpr hneg.le),
          show 𝓕 v₀ ξ - Complex.I * (Complex.I * 𝓕 v₀ ξ) = (2 : ℂ) * 𝓕 v₀ ξ by
            linear_combination -(𝓕 v₀ ξ) * Complex.I_sq,
          norm_mul, Complex.norm_ofNat, mul_pow]
        norm_num
      · have hsym : TauCeti.rieszSymbol (1 : ℝ) ξ = -Complex.I := by
          rw [TauCeti.rieszSymbol_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
            one_mul, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
          simp
        rw [hsym, indicator_of_notMem (not_le.mpr hpos),
          show 𝓕 v₀ ξ - Complex.I * (-Complex.I * 𝓕 v₀ ξ) = 0 by
            linear_combination (𝓕 v₀ ξ) * Complex.I_sq,
          norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae_FTv, integral_indicator measurableSet_Iic]
    obtain ⟨hinv_int, hinv_val⟩ := integral_Iic_inv_sub_sq hω_pos
    have h4_int : IntegrableOn (fun ξ : ℝ ↦ 4 * ‖𝓕 v₀ ξ‖ ^ 2) (Iic (0 : ℝ)) :=
      (((hv₀_int.memLp_fourier_two hv₀_l2).integrable_norm_pow two_ne_zero).const_mul 4)
        |>.integrableOn
    calc (∫ ξ in Iic (0 : ℝ), 4 * ‖𝓕 v₀ ξ‖ ^ 2)
        ≤ ∫ ξ in Iic (0 : ℝ), (4 * (c / Real.pi) ^ 2) * ((ω - ξ) ^ 2)⁻¹ := by
          refine setIntegral_mono_on h4_int (hinv_int.const_mul _) measurableSet_Iic fun ξ hξ ↦ ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hFv₀_le ξ hξ) (by norm_num)
      _ = (4 * (c / Real.pi) ^ 2) * ∫ ξ in Iic (0 : ℝ), ((ω - ξ) ^ 2)⁻¹ := integral_const_mul _ _
      _ = (4 * (c / Real.pi) ^ 2) * ω⁻¹ := by rw [hinv_val]
      _ = 2 / (Real.pi ^ 2 * s * ω) := by
          rw [div_pow, hc_sq]
          field_simp [Real.pi_ne_zero, hs.ne', hω_pos.ne']; ring
  have hlt_ε_sq : 2 / (Real.pi ^ 2 * s * ω) < ε ^ 2 := by
    have h1 : 2 < Real.pi ^ 2 * s * ε ^ 2 * ω := by
      have hden_pos : 0 < Real.pi ^ 2 * s * ε ^ 2 := by positivity
      calc (2 : ℝ) = (Real.pi ^ 2 * s * ε ^ 2) * (2 / (Real.pi ^ 2 * s * ε ^ 2)) := by
            field_simp [hden_pos.ne']
        _ < (Real.pi ^ 2 * s * ε ^ 2) * ω := by
            have : 2 / (Real.pi ^ 2 * s * ε ^ 2) < ω := by dsimp [ω]; linarith
            gcongr
    exact (div_lt_iff₀ (by positivity : 0 < Real.pi ^ 2 * s * ω)).mpr (by nlinarith)
  have hsq_lt : ‖T u‖ ^ 2 < ε ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hTu_le_Tv 2).trans_lt (hTv_sq.trans_lt hlt_ε_sq)
  change ‖T u‖ < ε
  nlinarith [norm_nonneg (T u)]

/-- For `0 < s`, `I - Complex.I • finiteHilbertCLM s` is **not** surjective on `L²(-s, s)`. -/
theorem not_surjective_id_sub_I_smul_finiteHilbertCLM {s : ℝ} (hs : 0 < s) :
    ¬ Function.Surjective
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
        Complex.I • finiteHilbertCLM s) := by
  intro hsurj
  let T := ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Ioo (-s) s))) -
    Complex.I • finiteHilbertCLM s
  obtain ⟨C, hC_pos, hC⟩ := T.exists_preimage_norm_le hsurj
  have hinj := injective_id_sub_I_smul_finiteHilbertCLM hs
  obtain ⟨u, hu_norm, hu_lt⟩ :=
    exists_norm_eq_one_and_norm_id_sub_I_smul_finiteHilbertCLM_lt hs
      (show 0 < (2 * C)⁻¹ by positivity)
  obtain ⟨x, hxT, hx_le⟩ := hC (T u)
  have hxu : x = u := hinj hxT
  rw [hxu, hu_norm] at hx_le
  have hcontra : (1 : ℝ) < 1 / 2 := by
    calc (1 : ℝ) ≤ C * ‖T u‖ := hx_le
      _ < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left hu_lt hC_pos
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  linarith

end MeasureTheory

end
