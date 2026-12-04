module

public import PaperLib.Probability.Distributions.Unimodal.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Gauss's Inequality and Symmetric Unimodal Tail and Quantile Bounds

This module establishes **Gauss's inequality (1823)** for unimodal probability measures on `ℝ`
together with sharp one-sided tail, cumulative distribution, and quantile bounds for symmetric
unimodal probability measures:

1. **Root-mean-square deviation about the mode (`modeRms`) and Gauss tail function
   (`gaussTailBound`)**: for any Borel measure `μ` on `ℝ` and `m : ℝ`,
   `modeRms μ m = √(∫ x, (x - m) ^ 2 ∂μ)` satisfies `modeRms μ m ^ 2 = ∫ x, (x - m) ^ 2 ∂μ` and
   is strictly positive whenever `IsUnimodalMeasure μ m` and `MemLp id 2 μ`; the piecewise bound
   `gaussTailBound k` equals `1` for `k ≤ 0`, `1 - k / √3` on `[0, 2 / √3]`, and `4 / (9 * k ^ 2)`
   for `k ≥ 2 / √3`, and is positive, continuous, and antitone on `ℝ`.
2. **Gauss's two-sided inequality (`gauss_measureReal_abs_sub_ge_le`)**: proved from first
   principles via elementary piecewise quadratic comparisons for nonnegative antitone densities on
   `[0, ∞)` in both the large-deviation regime `k > 0` (`4 / (9 * k ^ 2)`) and the moderate
   regime `0 ≤ k ≤ 2 / √3` (`1 - k / √3`), combined with affine standardization.
3. **Symmetric unimodal one-sided tail, CDF, and quantile bounds
   (`symmUnimodal_measureReal_ge_le`, `symmUnimodal_cdf_ge`, `symmUnimodalQuantileBound`,
   `symmUnimodal_quantile_le`)**: for `IsUnimodalMeasure μ 0` with `[μ.IsNegInvariant]` and unit
   second moment `∫ x, x ^ 2 ∂μ = 1`, one has `μ[id] = 0`, `variance id μ = 1`,
   `μ.real {x | k ≤ x} ≤ gaussTailBound k / 2`, `1 - gaussTailBound k / 2 ≤ cdf μ k` for `0 ≤ k`,
   and `μ.quantile (1 - γ) ≤ symmUnimodalQuantileBound γ` for `γ ∈ (0, 1)`.
4. **Sharpness on `TauCeti.Probability.uniformMeasure (-√3) √3`**: the centered uniform law with
   unit variance satisfies all symmetric unimodal hypotheses and attains equality
   `quantile (1 - γ) = symmUnimodalQuantileBound γ` for every `γ ∈ (1 / 6, 1 / 2]`.

## Main declarations

- `PaperLib.ProbabilityTheory.modeRms`, `modeRms_def`, `modeRms_nonneg`, `sq_modeRms`,
  `modeRms_pos`, `memLp_id_two_of_integral_sq_eq_one`.
- `PaperLib.ProbabilityTheory.gaussTailBound`, `gaussTailBound_def`, `gaussTailBound_of_nonpos`,
  `gaussTailBound_of_le`, `gaussTailBound_of_gt`, `gaussTailBound_of_ge`,
  `continuous_gaussTailBound`, `antitone_gaussTailBound`, `antitoneOn_gaussTailBound`.
- `PaperLib.ProbabilityTheory.setIntegral_Ici_antitone_le_mul_second_moment`,
  `PaperLib.ProbabilityTheory.setIntegral_Ici_antitone_le_linear_second_moment`,
  `PaperLib.ProbabilityTheory.gauss_measureReal_abs_ge_le`,
  `PaperLib.ProbabilityTheory.gauss_measureReal_abs_gt_le`,
  `PaperLib.ProbabilityTheory.gauss_measureReal_abs_sub_ge_le`,
  `PaperLib.ProbabilityTheory.gauss_measureReal_abs_sub_gt_le`.
- `PaperLib.ProbabilityTheory.IsSymmUnimodalPDF.isNegInvariant_withDensity`,
  `PaperLib.ProbabilityTheory.symmUnimodal_integral_id_eq_zero`,
  `PaperLib.ProbabilityTheory.symmUnimodal_variance_id_eq_one`,
  `PaperLib.ProbabilityTheory.symmUnimodal_measureReal_gt_le`,
  `PaperLib.ProbabilityTheory.symmUnimodal_measureReal_ge_le`,
  `PaperLib.ProbabilityTheory.symmUnimodal_cdf_ge`.
- `PaperLib.ProbabilityTheory.symmUnimodalQuantileBound`, `symmUnimodalQuantileBound_def`,
  `antitoneOn_symmUnimodalQuantileBound`, `symmUnimodal_quantile_le`,
  `quantile_uniformMeasure_neg_sqrt_three_eq_symmUnimodalQuantileBound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Root-mean-square deviation about the mode and Gauss tail function -/

/-- The **root-mean-square deviation** `√(∫ x, (x - m) ^ 2 ∂μ)` of a measure `μ` on `ℝ` about a
reference point (mode) `m : ℝ`. -/
def modeRms (μ : Measure ℝ) (m : ℝ) : ℝ :=
  √(∫ x, (x - m) ^ 2 ∂μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.modeRms`. -/
theorem modeRms_def (μ : Measure ℝ) (m : ℝ) :
    modeRms μ m = √(∫ x, (x - m) ^ 2 ∂μ) := by
  rfl

/-- Nonnegativity of `modeRms μ m`. -/
@[simp]
theorem modeRms_nonneg (μ : Measure ℝ) (m : ℝ) : 0 ≤ modeRms μ m := by
  rw [modeRms_def]
  exact Real.sqrt_nonneg _

/-- Squaring `modeRms μ m` recovers the second moment `∫ x, (x - m) ^ 2 ∂μ` about `m`. -/
@[simp, grind =]
theorem sq_modeRms (μ : Measure ℝ) (m : ℝ) :
    modeRms μ m ^ 2 = ∫ x, (x - m) ^ 2 ∂μ := by
  rw [modeRms_def]
  exact Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (x - m))

/-- When `∫ x, x ^ 2 ∂μ = 1`, the root-mean-square deviation about `0` equals `1`. -/
theorem modeRms_zero_eq_one {μ : Measure ℝ} (hsq : ∫ x, x ^ 2 ∂μ = 1) :
    modeRms μ 0 = 1 := by
  simp [modeRms_def, hsq]

/-- Unit second moment `∫ x, x ^ 2 ∂μ = 1` implies `MemLp id 2 μ` on `ℝ`. -/
theorem memLp_id_two_of_integral_sq_eq_one {μ : Measure ℝ} (hsq : ∫ x, x ^ 2 ∂μ = 1) :
    MemLp id 2 μ := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  by_contra hnot
  dsimp only [id_eq] at hnot
  rw [integral_undef hnot] at hsq
  exact zero_ne_one hsq

/-- For any unimodal probability measure `μ` with mode `m` and `MemLp id 2 μ`, the
root-mean-square deviation `modeRms μ m` is strictly positive. -/
theorem modeRms_pos {μ : Measure ℝ} {m : ℝ} (hμ : IsUnimodalMeasure μ m)
    (hLp : MemLp id 2 μ) : 0 < modeRms μ m := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hnoatom : NullSingletonClass μ := hμ.nullSingletonClass
  have hint : Integrable (fun x ↦ (x - m) ^ 2) μ :=
    (hLp.sub (memLp_const m)).integrable_sq
  rw [modeRms_def, Real.sqrt_pos]
  by_contra! hle
  have hzero : ∫ x, (x - m) ^ 2 ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun x ↦ sq_nonneg (x - m))
  have hae : (fun x ↦ (x - m) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (x - m)) hint).mp hzero
  have hae_eq : ∀ᵐ x ∂μ, x = m := by
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hcompl_zero : μ {x : ℝ | x ≠ m} = 0 := ae_iff.mp hae_eq
  have huniv : μ Set.univ ≤ μ {m} + μ {x : ℝ | x ≠ m} := by
    refine (measure_mono ?_).trans (measure_union_le {m} {x : ℝ | x ≠ m})
    intro x _
    by_cases hxm : x = m
    · exact Or.inl hxm
    · exact Or.inr hxm
  rw [measure_univ, measure_singleton, hcompl_zero, add_zero] at huniv
  exact absurd huniv (by simp)

/-- Dot-notation alias for `PaperLib.ProbabilityTheory.modeRms_pos`. -/
theorem IsUnimodalMeasure.modeRms_pos {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hLp : MemLp id 2 μ) : 0 < modeRms μ m :=
  PaperLib.ProbabilityTheory.modeRms_pos hμ hLp

/-- The normalized **Gauss tail bound** function on `ℝ`, equal to `1` for `k ≤ 0`,
`1 - k / √3` for `0 ≤ k ≤ 2 / √3`, and `4 / (9 * k ^ 2)` for `2 / √3 < k`. -/
def gaussTailBound (k : ℝ) : ℝ :=
  if k ≤ 0 then 1 else if k ≤ 2 / √3 then 1 - k / √3 else 4 / (9 * k ^ 2)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.gaussTailBound`. -/
theorem gaussTailBound_def :
    gaussTailBound = fun k ↦
      if k ≤ 0 then 1 else if k ≤ 2 / √3 then 1 - k / √3 else 4 / (9 * k ^ 2) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.gaussTailBound`. -/
theorem gaussTailBound_apply (k : ℝ) :
    gaussTailBound k =
      if k ≤ 0 then 1 else if k ≤ 2 / √3 then 1 - k / √3 else 4 / (9 * k ^ 2) := by
  rfl

/-- For `k ≤ 0`, `gaussTailBound k = 1`. -/
@[simp, grind =]
theorem gaussTailBound_of_nonpos {k : ℝ} (hk : k ≤ 0) : gaussTailBound k = 1 := by
  rw [gaussTailBound_apply, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

/-- For `0 ≤ k ≤ 2 / √3`, `gaussTailBound k = 1 - k / √3`. -/
theorem gaussTailBound_of_le {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 2 / √3) :
    gaussTailBound k = 1 - k / √3 := by
  rw [gaussTailBound_apply]
  split_ifs with h1
  · have hk_eq : k = 0 := le_antisymm h1 hk0
    simp [hk_eq]
  · rfl

/-- For `2 / √3 < k`, `gaussTailBound k = 4 / (9 * k ^ 2)`. -/
@[simp, grind =]
theorem gaussTailBound_of_gt {k : ℝ} (hk : 2 / √3 < k) :
    gaussTailBound k = 4 / (9 * k ^ 2) := by
  have hk0 : ¬ k ≤ 0 := not_le.mpr ((by positivity : (0 : ℝ) < 2 / √3).trans hk)
  have hkle : ¬ k ≤ 2 / √3 := not_le.mpr hk
  rw [gaussTailBound_apply, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hkle h).elim]

/-- For `2 / √3 ≤ k`, `gaussTailBound k = 4 / (9 * k ^ 2)` (including equality `1 / 3` at the
transition point `k = 2 / √3`). -/
theorem gaussTailBound_of_ge {k : ℝ} (hk : 2 / √3 ≤ k) :
    gaussTailBound k = 4 / (9 * k ^ 2) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have h0 : (0 : ℝ) ≤ 2 / √3 := by positivity
    rw [gaussTailBound_of_le h0 le_rfl]
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : (√3 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq3]
  · exact gaussTailBound_of_gt hlt

/-- Strict positivity of `gaussTailBound k` for all `k : ℝ`. -/
theorem gaussTailBound_pos (k : ℝ) : 0 < gaussTailBound k := by
  rcases le_or_gt k 0 with hk0 | hk0
  · simp [hk0]
  · rcases le_or_gt k (2 / √3) with hk | hk
    · rw [gaussTailBound_of_le hk0.le hk]
      have hdiv : k / √3 ≤ 2 / 3 := by
        calc k / √3 ≤ (2 / √3) / √3 := div_le_div_of_nonneg_right hk (by positivity)
          _ = 2 / ((√3 : ℝ) ^ 2) := by ring
          _ = 2 / 3 := by rw [Real.sq_sqrt (by norm_num)]
      linarith
    · rw [gaussTailBound_of_gt hk]
      positivity

/-- Nonnegativity of `gaussTailBound k` for all `k : ℝ`. -/
@[simp]
theorem gaussTailBound_nonneg (k : ℝ) : 0 ≤ gaussTailBound k :=
  (gaussTailBound_pos k).le

/-- Upper bound `gaussTailBound k ≤ 1` for all `k : ℝ`. -/
theorem gaussTailBound_le_one (k : ℝ) : gaussTailBound k ≤ 1 := by
  rcases le_or_gt k 0 with hk0 | hk0
  · simp [hk0]
  · rcases le_or_gt k (2 / √3) with hk | hk
    · rw [gaussTailBound_of_le hk0.le hk]
      have : 0 ≤ k / √3 := by positivity
      linarith
    · rw [gaussTailBound_of_gt hk]
      have hsq : 4 / 3 < k ^ 2 := by
        have h43 : (2 / √3) ^ 2 = (4 : ℝ) / 3 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        rw [← h43]
        exact pow_lt_pow_left₀ hk (by positivity) two_ne_zero
      rw [div_le_one (by positivity)]
      linarith

/-- Continuity of `gaussTailBound` on `ℝ`. -/
theorem continuous_gaussTailBound : Continuous gaussTailBound := by
  let g₂ : ℝ → ℝ := fun k ↦ 4 / (9 * max k (2 / √3) ^ 2)
  have hg₂_cont : Continuous g₂ := by
    refine Continuous.div continuous_const (by fun_prop) fun k ↦ ?_
    have hpos : 0 < max k (2 / √3) := lt_of_lt_of_le (by positivity) (le_max_right k (2 / √3))
    positivity
  let g₁ : ℝ → ℝ := fun k ↦ if k ≤ 2 / √3 then 1 - k / √3 else g₂ k
  have hg₁_cont : Continuous g₁ := by
    refine Continuous.if_le (by fun_prop) hg₂_cont continuous_id continuous_const fun k hk ↦ ?_
    dsimp [g₂]
    rw [hk, max_self]
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : (√3 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq3]
  have heq : gaussTailBound = fun k : ℝ ↦ if k ≤ 0 then 1 else g₁ k := by
    funext k
    rw [gaussTailBound_apply]
    split_ifs with h1 h2
    · rfl
    · dsimp [g₁]
      rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
    · dsimp [g₁, g₂]
      rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, max_eq_left (le_of_not_ge h2)]
  rw [heq]
  refine Continuous.if_le continuous_const hg₁_cont continuous_id continuous_const fun k hk ↦ ?_
  dsimp [g₁]
  rw [hk, ite_eq_left_iff.mpr fun h ↦ (h (by positivity)).elim]
  simp

/-- Continuity of `gaussTailBound` on `[0, ∞)`. -/
theorem continuousOn_gaussTailBound : ContinuousOn gaussTailBound (Set.Ici 0) :=
  continuous_gaussTailBound.continuousOn

/-- Global antitonicity of `gaussTailBound` on `ℝ`. -/
theorem antitone_gaussTailBound : Antitone gaussTailBound := by
  intro x y hxy
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [gaussTailBound_of_nonpos (hxy.trans hy0), gaussTailBound_of_nonpos hy0]
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [gaussTailBound_of_nonpos hx0]
      exact gaussTailBound_le_one y
    · rcases le_or_gt y (2 / √3) with hy | hy
      · rw [gaussTailBound_of_le hx0.le (hxy.trans hy), gaussTailBound_of_le hy0.le hy]
        have : x / √3 ≤ y / √3 := div_le_div_of_nonneg_right hxy (by positivity)
        linarith
      · rcases le_or_gt x (2 / √3) with hx | hx
        · calc gaussTailBound y
              ≤ gaussTailBound (2 / √3) := by
                rw [gaussTailBound_of_ge hy.le, gaussTailBound_of_ge le_rfl]
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hy.le 2) (by norm_num)
            _ ≤ gaussTailBound x := by
                rw [gaussTailBound_of_le (by positivity) le_rfl, gaussTailBound_of_le hx0.le hx]
                have : x / √3 ≤ (2 / √3) / √3 := div_le_div_of_nonneg_right hx (by positivity)
                linarith
        · rw [gaussTailBound_of_gt hx, gaussTailBound_of_gt hy]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxy 2) (by norm_num)

/-- Antitonicity of `gaussTailBound` on `[0, ∞)`. -/
theorem antitoneOn_gaussTailBound : AntitoneOn gaussTailBound (Set.Ici 0) :=
  fun _ _ _ _ hxy ↦ antitone_gaussTailBound hxy

/-! ### Elementary monotonicity proof of two-sided Gauss's inequality -/

private lemma integral_Icc_four_div_nine_sq {k : ℝ} (hk : 0 < k) :
    ∫ x in Set.Icc 0 (3 * k / 2), (4 / (9 * k ^ 2)) * x ^ 2 = k / 2 := by
  have hb : (0 : ℝ) ≤ 3 * k / 2 := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const_mul, integral_pow]
  have hkne : k ≠ 0 := hk.ne'
  field_simp
  ring

private lemma integral_Icc_psi_eq_sqrt_three_sub (k : ℝ) :
    ∫ x in Set.Icc 0 √3, ((1 - (√3 / 2) * k) + (k / (2 * √3)) * x ^ 2) = √3 - k := by
  have hb : (0 : ℝ) ≤ √3 := by positivity
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ 1 - (√3 / 2) * k) volume 0 √3 :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (k / (2 * √3)) * x ^ 2) volume 0 √3 :=
    Continuous.intervalIntegrable (by fun_prop) 0 √3
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow3 : (√3 : ℝ) ^ (2 + 1) = 3 * √3 := by
    calc (√3 : ℝ) ^ 3 = (√3 : ℝ) ^ 2 * √3 := by ring
      _ = 3 * √3 := by rw [hsq3]
  rw [hpow3]
  norm_num
  have hne : (√3 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination -k * hsq3

/-- **Large-deviation half-line comparison (Gauss, 1823)**: for any nonnegative function `g`
antitone on `[0, ∞)` with `IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici 0)` and any `k > 0`,
`∫ x in Set.Ici k, g x ≤ (4 / (9 * k ^ 2)) * ∫ x in Set.Ici 0, x ^ 2 * g x`. -/
theorem setIntegral_Ici_antitone_le_mul_second_moment {g : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x) (hanti : AntitoneOn g (Set.Ici 0))
    (hint2 : IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici 0)) {k : ℝ} (hk : 0 < k) :
    ∫ x in Set.Ici k, g x ≤ (4 / (9 * k ^ 2)) * ∫ x in Set.Ici 0, x ^ 2 * g x := by
  have hg_meas : Measurable (Set.Ici (0 : ℝ) |>.indicator g) := by
    refine measurable_of_monotoneOn_Iic_antitoneOn_Ici (m := 0) ?_ ?_
    · intro x hx y hy hxy
      by_cases hy0 : y = 0
      · subst hy0
        by_cases hx0 : x = 0
        · subst hx0; exact le_rfl
        · rw [indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from fun h ↦ hx0 (le_antisymm hx h)),
            indicator_of_mem (mem_Ici.mpr le_rfl)]
          exact hnn 0 (mem_Ici.mpr le_rfl)
      · have hxlt : x < 0 := lt_of_le_of_lt hxy (lt_of_le_of_ne hy hy0)
        have hylt : y < 0 := lt_of_le_of_ne hy hy0
        rw [indicator_of_notMem hxlt.not_ge, indicator_of_notMem hylt.not_ge]
    · intro x hx y hy hxy
      rw [indicator_of_mem hx, indicator_of_mem hy]
      exact hanti hx hy hxy
  have hg_aemeas : AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) := by
    have hcongr : (Set.Ici (0 : ℝ)).indicator g =ᵐ[volume.restrict (Set.Ici 0)] g :=
      ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ indicator_of_mem hx g
    exact hg_meas.aestronglyMeasurable.congr hcongr
  have hint_Ici_k : IntegrableOn g (Set.Ici k) := by
    have hsub : IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici k) :=
      hint2.mono_set (Ici_subset_Ici.mpr hk.le)
    refine (hsub.const_mul (k ^ 2)⁻¹).mono'
      (hg_aemeas.mono_set (Ici_subset_Ici.mpr hk.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hkx : k ≤ x := hx
    have hgx : 0 ≤ g x := hnn x (hk.le.trans hkx)
    rw [Real.norm_eq_abs, abs_of_nonneg hgx]
    have hsq : k ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hk.le hkx 2
    calc g x = (k ^ 2)⁻¹ * (k ^ 2 * g x) := by field_simp [hk.ne']
      _ ≤ (k ^ 2)⁻¹ * (x ^ 2 * g x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hgx) (by positivity)
  set b := 3 * k / 2
  let c1 : ℝ → ℝ := fun _ ↦ 1
  set φ : ℝ → ℝ := fun x ↦
    (Set.Icc 0 b).indicator (fun u ↦ (4 / (9 * k ^ 2)) * u ^ 2) x -
      (Set.Icc k b).indicator c1 x
  have hi1 : IntegrableOn ((Set.Icc 0 b).indicator fun u ↦ (4 / (9 * k ^ 2)) * u ^ 2)
      (Set.Ici 0) :=
    ((Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hi2 : IntegrableOn ((Set.Icc k b).indicator c1) (Set.Ici 0) :=
    ((Continuous.integrableOn_Icc continuous_const).integrable_indicator
      measurableSet_Icc).integrableOn
  have hφ_int : IntegrableOn φ (Set.Ici 0) := hi1.sub hi2
  have hφ_zero : ∫ x in Set.Ici 0, g k * φ x = 0 := by
    rw [integral_const_mul]
    have hsub1 : Set.Icc 0 b ⊆ Set.Ici 0 := fun x hx ↦ hx.1
    have hsub2 : Set.Icc k b ⊆ Set.Ici 0 := fun x hx ↦ hk.le.trans hx.1
    rw [integral_sub hi1 hi2, setIntegral_indicator measurableSet_Icc,
      setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub1,
      inter_eq_right.mpr hsub2, integral_Icc_four_div_nine_sq hk]
    dsimp [c1]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by dsimp [b]; linarith), smul_eq_mul,
      mul_one]
    dsimp [b]
    ring
  have h_ind_k : IntegrableOn ((Set.Ici k).indicator g) (Set.Ici 0) :=
    (hint_Ici_k.integrable_indicator measurableSet_Ici).integrableOn
  have h_ptwise : ∀ x ∈ Set.Ici (0 : ℝ),
      (Set.Ici k).indicator g x + g k * φ x ≤ (4 / (9 * k ^ 2)) * (x ^ 2 * g x) := by
    intro x hx0
    dsimp only [φ, c1]
    rcases lt_or_ge x k with hxk | hkx
    · have hxb : x ≤ b := by dsimp [b]; linarith
      have hx_Icc : x ∈ Set.Icc 0 b := ⟨hx0, hxb⟩
      have hx_not_k : x ∉ Set.Ici k := hxk.not_ge
      have hx_not_kb : x ∉ Set.Icc k b := fun h ↦ hxk.not_ge h.1
      rw [indicator_of_notMem hx_not_k, indicator_of_mem hx_Icc, indicator_of_notMem hx_not_kb,
        zero_add, sub_zero]
      have hgkx : g k ≤ g x := hanti hx0 hk.le hxk.le
      have hc_nn : 0 ≤ (4 / (9 * k ^ 2)) * x ^ 2 := by positivity
      calc g k * ((4 / (9 * k ^ 2)) * x ^ 2)
          ≤ g x * ((4 / (9 * k ^ 2)) * x ^ 2) := mul_le_mul_of_nonneg_right hgkx hc_nn
        _ = (4 / (9 * k ^ 2)) * (x ^ 2 * g x) := by ring
    · rcases le_or_gt x b with hxb | hbx
      · have hx_Icc : x ∈ Set.Icc 0 b := ⟨hx0, hxb⟩
        have hx_kb : x ∈ Set.Icc k b := ⟨hkx, hxb⟩
        rw [indicator_of_mem hkx, indicator_of_mem hx_Icc, indicator_of_mem hx_kb]
        have hgxk : g x ≤ g k := hanti hk.le hx0 hkx
        have hsqb : (4 / (9 * k ^ 2)) * x ^ 2 ≤ 1 := by
          have hxsq : x ^ 2 ≤ (3 * k / 2) ^ 2 := pow_le_pow_left₀ hx0 hxb 2
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          nlinarith
        nlinarith
      · have hx_not_0b : x ∉ Set.Icc 0 b := fun h ↦ hbx.not_ge h.2
        have hx_not_kb : x ∉ Set.Icc k b := fun h ↦ hbx.not_ge h.2
        rw [indicator_of_mem hkx, indicator_of_notMem hx_not_0b, indicator_of_notMem hx_not_kb,
          sub_zero, mul_zero, add_zero]
        have hsqb : 1 ≤ (4 / (9 * k ^ 2)) * x ^ 2 := by
          have hxsq : (3 * k / 2) ^ 2 ≤ x ^ 2 :=
            pow_le_pow_left₀ (by dsimp [b] at hbx; positivity) hbx.le 2
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          nlinarith
        nlinarith [hnn x hx0]
  have hint_lhs : IntegrableOn (fun x ↦ (Set.Ici k).indicator g x + g k * φ x) (Set.Ici 0) :=
    h_ind_k.add (hφ_int.const_mul (g k))
  have hint_rhs : IntegrableOn (fun x ↦ (4 / (9 * k ^ 2)) * (x ^ 2 * g x)) (Set.Ici 0) :=
    hint2.const_mul _
  have hle := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ici h_ptwise
  rw [integral_add h_ind_k (hφ_int.const_mul (g k)), hφ_zero, add_zero,
    setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (Ici_subset_Ici.mpr hk.le), integral_const_mul] at hle
  exact hle

/-- **Moderate-deviation half-line comparison (Gauss, 1823)**: for any nonnegative function `g`
antitone on `[0, ∞)` with `IntegrableOn g (Set.Ici 0)` and
`IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici 0)`, and any `0 ≤ k ≤ 2 / √3`,
`∫ x in Set.Ici k, g x ≤ (1 - (√3 / 2) * k) * (∫ x in Set.Ici 0, g x) +
  (k / (2 * √3)) * (∫ x in Set.Ici 0, x ^ 2 * g x)`. -/
theorem setIntegral_Ici_antitone_le_linear_second_moment {g : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x) (hanti : AntitoneOn g (Set.Ici 0))
    (hint0 : IntegrableOn g (Set.Ici 0))
    (hint2 : IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici 0))
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 2 / √3) :
    ∫ x in Set.Ici k, g x ≤
      (1 - (√3 / 2) * k) * (∫ x in Set.Ici 0, g x) +
        (k / (2 * √3)) * (∫ x in Set.Ici 0, x ^ 2 * g x) := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hksqrt : k ≤ √3 := by
    have hlt : (2 : ℝ) / √3 ≤ √3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hsq3]
    exact hk.trans hlt
  set ψ : ℝ → ℝ := fun x ↦ (1 - (√3 / 2) * k) + (k / (2 * √3)) * x ^ 2
  let c1 : ℝ → ℝ := fun _ ↦ 1
  set φ : ℝ → ℝ := fun x ↦ (Set.Icc 0 √3).indicator ψ x - (Set.Icc k √3).indicator c1 x
  have hψ_ident : ∀ x : ℝ, ψ x - 1 = (k / (2 * √3)) * (x ^ 2 - 3) := by
    intro x
    dsimp [ψ]
    have hne : (√3 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq3]
  have hi1 : IntegrableOn ((Set.Icc 0 √3).indicator ψ) (Set.Ici 0) :=
    ((Continuous.integrableOn_Icc (by dsimp [ψ]; fun_prop)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hi2 : IntegrableOn ((Set.Icc k √3).indicator c1) (Set.Ici 0) :=
    ((Continuous.integrableOn_Icc continuous_const).integrable_indicator
      measurableSet_Icc).integrableOn
  have hφ_int : IntegrableOn φ (Set.Ici 0) := hi1.sub hi2
  have hφ_zero : ∫ x in Set.Ici 0, g k * φ x = 0 := by
    rw [integral_const_mul]
    have hsub1 : Set.Icc (0 : ℝ) √3 ⊆ Set.Ici 0 := fun x hx ↦ hx.1
    have hsub2 : Set.Icc k √3 ⊆ Set.Ici 0 := fun x hx ↦ hk0.trans hx.1
    rw [integral_sub hi1 hi2, setIntegral_indicator measurableSet_Icc,
      setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub1,
      inter_eq_right.mpr hsub2, integral_Icc_psi_eq_sqrt_three_sub k]
    dsimp [c1]
    rw [setIntegral_const, Real.volume_real_Icc_of_le hksqrt, smul_eq_mul, mul_one,
      sub_self, mul_zero]
  have h_ind_k : IntegrableOn ((Set.Ici k).indicator g) (Set.Ici 0) :=
    ((hint0.mono_set (Ici_subset_Ici.mpr hk0)).integrable_indicator
      measurableSet_Ici).integrableOn
  have hc1_nn : 0 ≤ 1 - (√3 / 2) * k := by
    have hmul : (√3 / 2) * k ≤ (√3 / 2) * (2 / √3) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    have hcancel : (√3 / 2) * (2 / √3) = (1 : ℝ) := by
      have hne : (√3 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hc2_nn : 0 ≤ k / (2 * √3) := by positivity
  have h_ptwise : ∀ x ∈ Set.Ici (0 : ℝ),
      (Set.Ici k).indicator g x + g k * φ x ≤
        (1 - (√3 / 2) * k) * g x + (k / (2 * √3)) * (x ^ 2 * g x) := by
    intro x hx0
    have hrhs : (1 - (√3 / 2) * k) * g x + (k / (2 * √3)) * (x ^ 2 * g x) = ψ x * g x := by
      dsimp [ψ]; ring
    rw [hrhs]
    dsimp only [φ, c1]
    rcases lt_or_ge x k with hxk | hkx
    · have hx_Icc : x ∈ Set.Icc 0 √3 := ⟨hx0, hxk.le.trans hksqrt⟩
      rw [indicator_of_notMem hxk.not_ge, indicator_of_mem hx_Icc,
        indicator_of_notMem (fun h : x ∈ Set.Icc k √3 ↦ hxk.not_ge h.1), zero_add, sub_zero]
      have hψ_nn : 0 ≤ ψ x := by dsimp [ψ]; nlinarith [sq_nonneg x]
      calc g k * ψ x ≤ g x * ψ x := mul_le_mul_of_nonneg_right (hanti hx0 hk0 hxk.le) hψ_nn
        _ = ψ x * g x := mul_comm _ _
    · rcases le_or_gt x √3 with hx3 | h3x
      · rw [indicator_of_mem hkx, indicator_of_mem (⟨hx0, hx3⟩ : x ∈ Set.Icc 0 √3),
          indicator_of_mem (⟨hkx, hx3⟩ : x ∈ Set.Icc k √3)]
        have hgxk : g x ≤ g k := hanti hk0 hx0 hkx
        have hxsq : x ^ 2 ≤ 3 := (pow_le_pow_left₀ hx0 hx3 2).trans_eq hsq3
        have hψ_le : ψ x - 1 ≤ 0 :=
          (hψ_ident x).trans_le (mul_nonpos_of_nonneg_of_nonpos hc2_nn (by linarith))
        nlinarith
      · rw [indicator_of_mem hkx,
          indicator_of_notMem (fun h : x ∈ Set.Icc 0 √3 ↦ h3x.not_ge h.2),
          indicator_of_notMem (fun h : x ∈ Set.Icc k √3 ↦ h3x.not_ge h.2),
          sub_zero, mul_zero, add_zero]
        have hxsq : 3 ≤ x ^ 2 := hsq3.symm.trans_le (pow_le_pow_left₀ (by positivity) h3x.le 2)
        have hψ_ge : 0 ≤ ψ x - 1 := (mul_nonneg hc2_nn (by linarith)).trans_eq (hψ_ident x).symm
        nlinarith [hnn x hx0]
  have hint_lhs : IntegrableOn (fun x ↦ (Set.Ici k).indicator g x + g k * φ x) (Set.Ici 0) :=
    h_ind_k.add (hφ_int.const_mul (g k))
  have hint_rhs : IntegrableOn
      (fun x ↦ (1 - (√3 / 2) * k) * g x + (k / (2 * √3)) * (x ^ 2 * g x)) (Set.Ici 0) :=
    (hint0.const_mul _).add (hint2.const_mul _)
  have hle := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ici h_ptwise
  rw [integral_add h_ind_k (hφ_int.const_mul (g k)), hφ_zero, add_zero,
    setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr hk0),
    integral_add (hint0.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  exact hle

private lemma withDensity_measureReal_eq_setIntegral {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf.nonneg)
      hf.measurable.aestronglyMeasurable]

private lemma setIntegral_Iic_neg_eq_Ici {h : ℝ → ℝ} {c : ℝ} :
    ∫ x in Set.Iic (-c), h x = ∫ x in Set.Ici c, h (-x) := by
  have hpre : Neg.neg ⁻¹' Set.Iic (-c) = Set.Ici c := by ext x; simp
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]

/-- **Standardized two-sided Gauss's inequality (closed tail)**: for any unimodal probability
measure `μ` on `ℝ` with mode `0` and unit second moment `∫ x, x ^ 2 ∂μ = 1`,
`μ.real {x | k ≤ |x|} ≤ gaussTailBound k` for all `k : ℝ`. -/
theorem gauss_measureReal_abs_ge_le {μ : Measure ℝ} (hμ : IsUnimodalMeasure μ 0)
    (hsq : ∫ x, x ^ 2 ∂μ = 1) (k : ℝ) :
    μ.real {x | k ≤ |x|} ≤ gaussTailBound k := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases le_or_gt k 0 with hk0 | hk0
  · rw [gaussTailBound_of_nonpos hk0]
    exact measureReal_le_one
  · have hint_sq_μ : Integrable (fun x ↦ x ^ 2) μ :=
      (memLp_id_two_of_integral_sq_eq_one hsq).integrable_sq
    obtain ⟨f, hf, rfl⟩ := isUnimodalMeasure_iff.mp hμ
    set g : ℝ → ℝ := fun x ↦ f x + f (-x)
    have hg_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x := fun x _ ↦
      add_nonneg (hf.nonneg x) (hf.nonneg (-x))
    have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
      add_le_add (hf.antitoneOn hx hy hxy)
        (hf.monotoneOn (neg_nonpos.mpr hy) (neg_nonpos.mpr hx) (neg_le_neg hxy))
    have hg_int0 : IntegrableOn g (Set.Ici 0) :=
      (hf.integrable.add hf.integrable.comp_neg).integrableOn
    have hg_sum1 : ∫ x in Set.Ici 0, g x = 1 := by
      rw [integral_add hf.integrable.integrableOn hf.integrable.comp_neg.integrableOn,
        ← setIntegral_Iic_neg_eq_Ici (c := 0), neg_zero, setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have htot := integral_add_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici hf.integrable
      rw [compl_Ici] at htot
      exact htot.trans hf.integral_eq_one
    have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
      hf.measurable.ennreal_ofReal.aemeasurable
    have hlt_top : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul₀' haemeas hlt_top] at hint_sq_μ
    have hfx2_int : Integrable (fun x ↦ x ^ 2 * f x) := by
      simpa only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul, mul_comm] using hint_sq_μ
    have hneg_int : Integrable (fun x ↦ x ^ 2 * f (-x)) := by
      simpa only [neg_sq] using hfx2_int.comp_neg
    have heq_x2g : (fun x ↦ x ^ 2 * g x) = fun x ↦ x ^ 2 * f x + x ^ 2 * f (-x) := by
      funext x; dsimp [g]; ring
    have hg_int2 : IntegrableOn (fun x ↦ x ^ 2 * g x) (Set.Ici 0) := by
      rw [heq_x2g]; exact (hfx2_int.add hneg_int).integrableOn
    have hg_mom2 : ∫ x in Set.Ici 0, x ^ 2 * g x = 1 := by
      rw [heq_x2g, integral_add hfx2_int.integrableOn hneg_int.integrableOn]
      have h1 := setIntegral_Iic_neg_eq_Ici (h := fun x ↦ x ^ 2 * f x) (c := 0)
      simp only [neg_zero, neg_sq] at h1
      rw [← h1, setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have htot := integral_add_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici hfx2_int
      rw [compl_Ici] at htot
      rw [htot, ← hsq, integral_withDensity_eq_integral_toReal_smul₀ haemeas hlt_top]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [ENNReal.toReal_ofReal (hf.nonneg x), mul_comm])
    have htail_eq :
        (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).real {x | k ≤ |x|} =
          ∫ x in Set.Ici k, g x := by
      have hset : {x : ℝ | k ≤ |x|} = Set.Ici k ∪ Set.Iic (-k) := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
        exact ⟨fun h ↦ h.imp id fun h2 ↦ by linarith, fun h ↦ h.imp id fun h2 ↦ by linarith⟩
      have hdisj : Disjoint (Set.Ici k) (Set.Iic (-k)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [mem_Ici.mp h1, mem_Iic.mp h2]
      rw [hset, withDensity_measureReal_eq_setIntegral hf
        (measurableSet_Ici.union measurableSet_Iic),
        setIntegral_union hdisj measurableSet_Iic hf.integrable.integrableOn
          hf.integrable.integrableOn,
        setIntegral_Iic_neg_eq_Ici, ← integral_add hf.integrable.integrableOn
          hf.integrable.comp_neg.integrableOn]
    rw [htail_eq]
    rcases le_or_gt k (2 / √3) with hk | hk
    · rw [gaussTailBound_of_le hk0.le hk]
      have hle := setIntegral_Ici_antitone_le_linear_second_moment hg_nn hg_anti hg_int0
        hg_int2 hk0.le hk
      rw [hg_sum1, hg_mom2, mul_one, mul_one] at hle
      refine hle.trans_eq ?_
      have hne : (√3 : ℝ) ≠ 0 := by positivity
      have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith [hsq3]
    · rw [gaussTailBound_of_gt hk]
      have hle := setIntegral_Ici_antitone_le_mul_second_moment hg_nn hg_anti hg_int2 hk0
      rwa [hg_mom2, mul_one] at hle

/-- **Standardized two-sided Gauss's inequality (strict tail)**: for any unimodal probability
measure `μ` on `ℝ` with mode `0` and `∫ x, x ^ 2 ∂μ = 1`,
`μ.real {x | k < |x|} ≤ gaussTailBound k` for all `k : ℝ`. -/
theorem gauss_measureReal_abs_gt_le {μ : Measure ℝ} (hμ : IsUnimodalMeasure μ 0)
    (hsq : ∫ x, x ^ 2 ∂μ = 1) (k : ℝ) :
    μ.real {x | k < |x|} ≤ gaussTailBound k := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hsub : {x : ℝ | k < |x|} ⊆ {x : ℝ | k ≤ |x|} := fun _ hx ↦ le_of_lt (mem_ofPred_eq.mp hx)
  exact (measureReal_mono hsub).trans (gauss_measureReal_abs_ge_le hμ hsq k)

/-- **Gauss's inequality (1823)** for an arbitrary unimodal probability measure `μ` on `ℝ` with
mode `m` and finite second moment `MemLp id 2 μ`: for every `k : ℝ`,
`μ.real {x | k * modeRms μ m ≤ |x - m|} ≤ gaussTailBound k`. -/
theorem gauss_measureReal_abs_sub_ge_le {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hLp : MemLp id 2 μ) (k : ℝ) :
    μ.real {x | k * modeRms μ m ≤ |x - m|} ≤ gaussTailBound k := by
  set τ := modeRms μ m
  have hτ : 0 < τ := modeRms_pos hμ hLp
  set T : ℝ → ℝ := fun x ↦ -m / τ + τ⁻¹ * x
  have hT_eq : ∀ x, T x = (x - m) / τ := fun x ↦ by dsimp [T]; ring
  have hT_meas : Measurable T := by dsimp [T]; fun_prop
  have hν_unimodal : IsUnimodalMeasure (μ.map T) 0 := by
    have hm0 : -m / τ + τ⁻¹ * m = 0 := by field_simp [hτ.ne']; ring
    simpa only [hm0] using hμ.map_affine (-m / τ) (inv_ne_zero hτ.ne')
  have hν_sq : ∫ y, y ^ 2 ∂μ.map T = 1 := by
    rw [integral_map hT_meas.aemeasurable (by fun_prop)]
    have heq : (fun x ↦ T x ^ 2) = fun x ↦ (τ ^ 2)⁻¹ * (x - m) ^ 2 := by
      funext x
      rw [hT_eq x, div_pow, div_eq_inv_mul]
    rw [heq, integral_const_mul, ← sq_modeRms μ m]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hτ.ne')
  have hpre : T ⁻¹' {y : ℝ | k ≤ |y|} = {x : ℝ | k * τ ≤ |x - m|} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hT_eq x, abs_div, abs_of_pos hτ, le_div_iff₀ hτ]
  have hmeas_y : MeasurableSet {y : ℝ | k ≤ |y|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [← hpre, ← map_measureReal_apply hT_meas hmeas_y]
  exact gauss_measureReal_abs_ge_le hν_unimodal hν_sq k

/-- Strict-tail version of **Gauss's inequality (1823)**: for every `k : ℝ`,
`μ.real {x | k * modeRms μ m < |x - m|} ≤ gaussTailBound k`. -/
theorem gauss_measureReal_abs_sub_gt_le {μ : Measure ℝ} {m : ℝ}
    (hμ : IsUnimodalMeasure μ m) (hLp : MemLp id 2 μ) (k : ℝ) :
    μ.real {x | k * modeRms μ m < |x - m|} ≤ gaussTailBound k := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hsub : {x : ℝ | k * modeRms μ m < |x - m|} ⊆
      {x : ℝ | k * modeRms μ m ≤ |x - m|} := fun _ hx ↦ le_of_lt (mem_ofPred_eq.mp hx)
  exact (measureReal_mono hsub).trans (gauss_measureReal_abs_sub_ge_le hμ hLp k)

/-! ### Symmetric unimodal one-sided tail, CDF, and quantile bounds -/

/-- Every symmetric unimodal probability density `f` induces a negation-invariant probability
measure `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem IsSymmUnimodalPDF.isNegInvariant_withDensity {f : ℝ → ℝ}
    (hf : IsSymmUnimodalPDF f) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).IsNegInvariant :=
  Measure.isNegInvariant_withDensity fun x ↦ by rw [hf.even]

/-- Every negation-invariant Borel measure on `ℝ` has zero first moment `μ[id] = 0`. -/
theorem symmUnimodal_integral_id_eq_zero {μ : Measure ℝ} [μ.IsNegInvariant] :
    μ[id] = 0 := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) μ μ := Measure.measurePreserving_neg μ
  have hneg : ∫ x, (-x) ∂μ = ∫ x, x ∂μ :=
    hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding id
  rw [integral_neg] at hneg
  dsimp only [id_eq]
  linarith

/-- For a negation-invariant unimodal probability measure `μ` with mode `0` and `MemLp id 2 μ`,
the variance equals `modeRms μ 0 ^ 2`. -/
theorem symmUnimodal_variance_id_eq_sq_modeRms {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hLp : MemLp id 2 μ) :
    variance id μ = modeRms μ 0 ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [variance_eq_sub hLp, symmUnimodal_integral_id_eq_zero, sq_modeRms]
  simp

/-- For a negation-invariant unimodal probability measure `μ` with mode `0` and unit second moment
`∫ x, x ^ 2 ∂μ = 1`, the variance `variance id μ` equals `1`. -/
theorem symmUnimodal_variance_id_eq_one {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1) :
    variance id μ = 1 := by
  rw [symmUnimodal_variance_id_eq_sq_modeRms hμ (memLp_id_two_of_integral_sq_eq_one hsq),
    modeRms_zero_eq_one hsq, one_pow]

/-- **One-sided strict-tail Gauss bound for symmetric unimodal laws**: for `IsUnimodalMeasure μ 0`
with `[μ.IsNegInvariant]`, `∫ x, x ^ 2 ∂μ = 1`, and `0 ≤ k`,
`μ.real {x | k < x} ≤ gaussTailBound k / 2`. -/
theorem symmUnimodal_measureReal_gt_le {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {k : ℝ} (hk : 0 ≤ k) :
    μ.real {x | k < x} ≤ gaussTailBound k / 2 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hset : {x : ℝ | k < |x|} = Set.Ioi k ∪ Set.Iio (-k) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi k) (Set.Iio (-k)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [mem_Ioi.mp h1, mem_Iio.mp h2]
  have hsymm : μ.real (Set.Iio (-k)) = μ.real (Set.Ioi k) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi k = Set.Iio (-k) := by
      ext x
      simp
    rw [measureReal_def, measureReal_def, ← hpre,
      (Measure.measurePreserving_neg μ).measure_preimage measurableSet_Ioi.nullMeasurableSet]
  have htwo : 2 * μ.real {x | k < x} = μ.real {x | k < |x|} := by
    change 2 * μ.real (Set.Ioi k) = μ.real {x | k < |x|}
    rw [hset, measureReal_union hdisj measurableSet_Iio, hsymm, two_mul]
  linarith [gauss_measureReal_abs_gt_le hμ hsq k]

/-- **One-sided closed-tail Gauss bound for symmetric unimodal laws**: for `IsUnimodalMeasure μ 0`
with `[μ.IsNegInvariant]`, `∫ x, x ^ 2 ∂μ = 1`, and `0 ≤ k`,
`μ.real {x | k ≤ x} ≤ gaussTailBound k / 2`. -/
theorem symmUnimodal_measureReal_ge_le {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {k : ℝ} (hk : 0 ≤ k) :
    μ.real {x | k ≤ x} ≤ gaussTailBound k / 2 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hnoatom : NullSingletonClass μ := hμ.nullSingletonClass
  have heq : μ.real {x | k ≤ x} = μ.real {x | k < x} := by
    change μ.real (Set.Ici k) = μ.real (Set.Ioi k)
    rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici.symm]
  rw [heq]
  exact symmUnimodal_measureReal_gt_le hμ hsq hk

/-- Moderate-deviation specialization (`0 ≤ k ≤ 2 / √3`) of the symmetric unimodal one-sided tail
bound: `μ.real {x | k ≤ x} ≤ 1 / 2 - k / (2 * √3)`. -/
theorem symmUnimodal_measureReal_ge_le_of_le {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 2 / √3) :
    μ.real {x | k ≤ x} ≤ 1 / 2 - k / (2 * √3) := by
  refine (symmUnimodal_measureReal_ge_le hμ hsq hk0).trans_eq ?_
  rw [gaussTailBound_of_le hk0 hk]
  ring

/-- Large-deviation specialization (`2 / √3 ≤ k`) of the symmetric unimodal one-sided tail bound:
`μ.real {x | k ≤ x} ≤ 2 / (9 * k ^ 2)`. -/
theorem symmUnimodal_measureReal_ge_le_of_ge {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {k : ℝ} (hk : 2 / √3 ≤ k) :
    μ.real {x | k ≤ x} ≤ 2 / (9 * k ^ 2) := by
  have hk0 : 0 ≤ k := (by positivity : (0 : ℝ) ≤ 2 / √3).trans hk
  refine (symmUnimodal_measureReal_ge_le hμ hsq hk0).trans_eq ?_
  rw [gaussTailBound_of_ge hk]
  ring

/-- **CDF lower bound for symmetric unimodal laws**: for `IsUnimodalMeasure μ 0` with
`[μ.IsNegInvariant]`, `∫ x, x ^ 2 ∂μ = 1`, and `0 ≤ k`,
`1 - gaussTailBound k / 2 ≤ cdf μ k`. -/
theorem symmUnimodal_cdf_ge {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {k : ℝ} (hk : 0 ≤ k) :
    1 - gaussTailBound k / 2 ≤ cdf μ k := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have htail : μ.real (Set.Ioi k) ≤ gaussTailBound k / 2 :=
    symmUnimodal_measureReal_gt_le hμ hsq hk
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf μ k] at htail
  linarith

/-- Sharp upper bound on the `(1 - γ)`-quantile of a standardized symmetric unimodal probability
measure on `ℝ`: equal to `√(2 / (9 * γ))` for `0 < γ ≤ 1 / 6`, `√3 * (1 - 2 * γ)` for
`1 / 6 < γ ≤ 1 / 2`, and `0` otherwise. -/
def symmUnimodalQuantileBound (γ : ℝ) : ℝ :=
  if γ ≤ 0 then 0
  else if γ ≤ 1 / 6 then √(2 / (9 * γ))
  else if γ ≤ 1 / 2 then √3 * (1 - 2 * γ)
  else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.symmUnimodalQuantileBound`. -/
theorem symmUnimodalQuantileBound_def :
    symmUnimodalQuantileBound = fun γ ↦
      if γ ≤ 0 then 0
      else if γ ≤ 1 / 6 then √(2 / (9 * γ))
      else if γ ≤ 1 / 2 then √3 * (1 - 2 * γ)
      else 0 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.symmUnimodalQuantileBound`. -/
theorem symmUnimodalQuantileBound_apply (γ : ℝ) :
    symmUnimodalQuantileBound γ =
      if γ ≤ 0 then 0
      else if γ ≤ 1 / 6 then √(2 / (9 * γ))
      else if γ ≤ 1 / 2 then √3 * (1 - 2 * γ)
      else 0 := by
  rfl

/-- For `γ ≤ 0`, `symmUnimodalQuantileBound γ = 0`. -/
@[simp, grind =]
theorem symmUnimodalQuantileBound_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) :
    symmUnimodalQuantileBound γ = 0 := by
  rw [symmUnimodalQuantileBound_apply, ite_eq_left_iff.mpr fun h ↦ (h hγ).elim]

/-- For `0 < γ ≤ 1 / 6`, `symmUnimodalQuantileBound γ = √(2 / (9 * γ))`. -/
theorem symmUnimodalQuantileBound_of_le_one_sixth {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 6) :
    symmUnimodalQuantileBound γ = √(2 / (9 * γ)) := by
  rw [symmUnimodalQuantileBound_apply, ite_eq_right_iff.mpr fun h ↦ (hγ0.not_ge h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hγ).elim]

/-- For `1 / 6 < γ ≤ 1 / 2`, `symmUnimodalQuantileBound γ = √3 * (1 - 2 * γ)`. -/
theorem symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half {γ : ℝ}
    (hγ1 : 1 / 6 < γ) (hγ2 : γ ≤ 1 / 2) :
    symmUnimodalQuantileBound γ = √3 * (1 - 2 * γ) := by
  have hγ0 : ¬ γ ≤ 0 := not_le.mpr (by linarith)
  rw [symmUnimodalQuantileBound_apply, ite_eq_right_iff.mpr fun h ↦ (hγ0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hγ1.not_ge h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hγ2).elim]

/-- For `1 / 6 ≤ γ ≤ 1 / 2`, `symmUnimodalQuantileBound γ = √3 * (1 - 2 * γ)` (including equality
`2 / √3` at the transition level `γ = 1 / 6`). -/
theorem symmUnimodalQuantileBound_of_mem_Icc_one_sixth_one_half {γ : ℝ}
    (hγ1 : 1 / 6 ≤ γ) (hγ2 : γ ≤ 1 / 2) :
    symmUnimodalQuantileBound γ = √3 * (1 - 2 * γ) := by
  rcases eq_or_lt_of_le hγ1 with rfl | hlt
  · rw [symmUnimodalQuantileBound_of_le_one_sixth (by norm_num) le_rfl]
    have h43 : (2 : ℝ) / (9 * (1 / 6)) = (2 / √3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h43, Real.sqrt_sq (by positivity)]
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : (√3 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq3]
  · exact symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half hlt hγ2

/-- For `1 / 2 < γ`, `symmUnimodalQuantileBound γ = 0`. -/
@[grind =]
theorem symmUnimodalQuantileBound_of_gt_one_half {γ : ℝ} (hγ : 1 / 2 < γ) :
    symmUnimodalQuantileBound γ = 0 := by
  have hγ0 : ¬ γ ≤ 0 := not_le.mpr (by linarith)
  have hγ6 : ¬ γ ≤ 1 / 6 := not_le.mpr (by linarith)
  rw [symmUnimodalQuantileBound_apply, ite_eq_right_iff.mpr fun h ↦ (hγ0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hγ6 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hγ.not_ge h).elim]

/-- For `1 / 2 ≤ γ`, `symmUnimodalQuantileBound γ = 0` (including `γ = 1 / 2`). -/
theorem symmUnimodalQuantileBound_of_ge_one_half {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    symmUnimodalQuantileBound γ = 0 := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · rw [symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half (by norm_num) le_rfl]
    ring
  · exact symmUnimodalQuantileBound_of_gt_one_half hlt

/-- Nonnegativity of `symmUnimodalQuantileBound γ` for all `γ : ℝ`. -/
@[simp]
theorem symmUnimodalQuantileBound_nonneg (γ : ℝ) :
    0 ≤ symmUnimodalQuantileBound γ := by
  rw [symmUnimodalQuantileBound_apply]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · positivity
  · exact mul_nonneg (by positivity) (by linarith)
  · exact le_rfl

/-- Antitonicity of `symmUnimodalQuantileBound` on `(0, 1)`. -/
theorem antitoneOn_symmUnimodalQuantileBound :
    AntitoneOn symmUnimodalQuantileBound (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 6) with hy6 | hy6
  · rw [symmUnimodalQuantileBound_of_le_one_sixth hx.1 (hxy.trans hy6),
      symmUnimodalQuantileBound_of_le_one_sixth hy.1 hy6]
    refine Real.sqrt_le_sqrt ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith [hx.1]) (by linarith)
  · rcases le_or_gt x (1 / 6) with hx6 | hx6
    · calc symmUnimodalQuantileBound y
          ≤ symmUnimodalQuantileBound (1 / 6) := by
            rcases le_or_gt y (1 / 2) with hy2 | hy2
            · rw [symmUnimodalQuantileBound_of_mem_Icc_one_sixth_one_half hy6.le hy2,
                symmUnimodalQuantileBound_of_mem_Icc_one_sixth_one_half le_rfl (by norm_num)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            · rw [symmUnimodalQuantileBound_of_gt_one_half hy2]
              exact symmUnimodalQuantileBound_nonneg (1 / 6)
        _ ≤ symmUnimodalQuantileBound x := by
            rw [symmUnimodalQuantileBound_of_le_one_sixth (by norm_num) le_rfl,
              symmUnimodalQuantileBound_of_le_one_sixth hx.1 hx6]
            refine Real.sqrt_le_sqrt ?_
            exact div_le_div_of_nonneg_left (by norm_num) (by linarith [hx.1]) (by linarith)
    · rcases le_or_gt y (1 / 2) with hy2 | hy2
      · rw [symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half hx6 (hxy.trans hy2),
          symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half hy6 hy2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · rw [symmUnimodalQuantileBound_of_gt_one_half hy2]
        exact symmUnimodalQuantileBound_nonneg x

private lemma gaussTailBound_symmUnimodalQuantileBound_div_two_le {γ : ℝ} (hγ0 : 0 < γ) :
    gaussTailBound (symmUnimodalQuantileBound γ) / 2 ≤ γ := by
  rcases le_or_gt γ (1 / 6) with hγ6 | hγ6
  · rw [symmUnimodalQuantileBound_of_le_one_sixth hγ0 hγ6]
    have hge : 2 / √3 ≤ √(2 / (9 * γ)) := by
      have h43 : 2 / √3 = √((4 : ℝ) / 3) := by
        have h : (2 / √3) ^ 2 = (4 : ℝ) / 3 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        rw [← h, Real.sqrt_sq (by positivity)]
      rw [h43]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [gaussTailBound_of_ge hge, Real.sq_sqrt (by positivity)]
    refine le_of_eq ?_
    field_simp [hγ0.ne']
    ring
  · rcases le_or_gt γ (1 / 2) with hγ2 | hγ2
    · rw [symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half hγ6 hγ2]
      have h0 : 0 ≤ √3 * (1 - 2 * γ) := mul_nonneg (by positivity) (by linarith)
      have hle : √3 * (1 - 2 * γ) ≤ 2 / √3 := by
        rw [le_div_iff₀ (by positivity)]
        have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq3]
      rw [gaussTailBound_of_le h0 hle]
      refine le_of_eq ?_
      have hne : (√3 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [symmUnimodalQuantileBound_of_gt_one_half hγ2, gaussTailBound_of_nonpos le_rfl]
      linarith

/-- **Symmetric unimodal quantile upper bound**: for any unimodal probability measure `μ` on `ℝ`
with mode `0`, `[μ.IsNegInvariant]`, unit second moment `∫ x, x ^ 2 ∂μ = 1`, and any
`γ ∈ Set.Ioo 0 1`, `μ.quantile (1 - γ) ≤ symmUnimodalQuantileBound γ`. -/
theorem symmUnimodal_quantile_le {μ : Measure ℝ}
    (hμ : IsUnimodalMeasure μ 0) [μ.IsNegInvariant] (hsq : ∫ x, x ^ 2 ∂μ = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    μ.quantile (1 - γ) ≤ symmUnimodalQuantileBound γ := by
  have h0 : 0 < 1 - γ := by linarith [hγ.2]
  have h1 : 1 - γ < 1 := by linarith [hγ.1]
  rw [Measure.quantile_le_iff μ h0 h1]
  have hcdf := symmUnimodal_cdf_ge hμ hsq (symmUnimodalQuantileBound_nonneg γ)
  have hbound := gaussTailBound_symmUnimodalQuantileBound_div_two_le hγ.1
  linarith

/-! ### Sharpness witness on the standardized symmetric uniform distribution -/

/-- The centered uniform measure `TauCeti.Probability.uniformMeasure (-√3) √3` is unimodal with
mode `0`. -/
theorem isUnimodalMeasure_uniformMeasure_neg_sqrt_three :
    IsUnimodalMeasure (TauCeti.Probability.uniformMeasure (-√3) √3) 0 := by
  have hpos : (0 : ℝ) < √3 := by positivity
  exact isUnimodalMeasure_uniformMeasure (by linarith) ⟨by linarith, by linarith⟩

/-- Every symmetric uniform measure `TauCeti.Probability.uniformMeasure (-a) a` on `ℝ` is
negation-invariant. -/
theorem isNegInvariant_uniformMeasure_symm (a : ℝ) :
    (TauCeti.Probability.uniformMeasure (-a) a).IsNegInvariant := by
  rcases le_or_gt a 0 with ha | ha
  · rw [TauCeti.Probability.uniformMeasure_eq_zero_of_le (by linarith)]
    exact ⟨Measure.ext fun s _ ↦ by simp [Measure.neg_apply]⟩
  · have hsymm : IsSymmUnimodalPDF
        ((Set.Icc (-a) a).indicator (fun _ : ℝ ↦ (a - -a)⁻¹)) := by
      rw [isSymmUnimodalPDF_iff]
      refine ⟨isUnimodalPDF_indicator_Icc_uniform (by linarith) ⟨by linarith, by linarith⟩,
        fun x ↦ ?_⟩
      have hmem : -x ∈ Set.Icc (-a) a ↔ x ∈ Set.Icc (-a) a := by
        simp only [mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      by_cases hx : x ∈ Set.Icc (-a) a
      · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
    have heq : TauCeti.Probability.uniformMeasure (-a) a =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal ((Set.Icc (-a) a).indicator (fun _ : ℝ ↦ (a - -a)⁻¹) x)) := by
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      refine withDensity_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (-a)] with x hxa
      rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
      congr 1
      by_cases hx : x ∈ Set.Ioc (-a) a
      · have hx_cc : x ∈ Set.Icc (-a) a := ⟨hx.1.le, hx.2⟩
        rw [TauCeti.Probability.uniformPDFReal_of_mem hx, indicator_of_mem hx_cc]
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, indicator_of_notMem]
        rintro (⟨h1, h2⟩ : x ∈ Set.Icc (-a) a)
        exact hx ⟨lt_of_le_of_ne h1 (Ne.symm hxa), h2⟩
    rw [heq]
    exact hsymm.isNegInvariant_withDensity

/-- `TauCeti.Probability.uniformMeasure (-√3) √3` has unit second moment `∫ x, x ^ 2 ∂... = 1`. -/
theorem integral_sq_uniformMeasure_neg_sqrt_three :
    ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-√3) √3 = 1 := by
  have hpos : (0 : ℝ) < √3 := by positivity
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -√3 ≤ (√3 : ℝ)),
    integral_pow, smul_eq_mul]
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow3 : (√3 : ℝ) ^ (2 + 1) = 3 * √3 := by
    calc (√3 : ℝ) ^ 3 = (√3 : ℝ) ^ 2 * √3 := by ring
      _ = 3 * √3 := by rw [hsq3]
  have hneg3 : (-√3 : ℝ) ^ (2 + 1) = -(3 * √3) := by
    calc (-√3 : ℝ) ^ 3 = -((√3 : ℝ) ^ 3) := by ring
      _ = -(3 * √3) := by rw [hpow3]
  rw [hpow3, hneg3]
  have hne : (√3 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `TauCeti.Probability.uniformMeasure (-√3) √3` satisfies `MemLp id 2`. -/
theorem memLp_id_two_uniformMeasure_neg_sqrt_three :
    MemLp id 2 (TauCeti.Probability.uniformMeasure (-√3) √3) :=
  memLp_id_two_of_integral_sq_eq_one integral_sq_uniformMeasure_neg_sqrt_three

/-- **Sharpness of `symmUnimodalQuantileBound` on `(1 / 6, 1 / 2]`**: the standardized uniform
measure `TauCeti.Probability.uniformMeasure (-√3) √3` attains equality
`quantile (1 - γ) = symmUnimodalQuantileBound γ` for every `γ ∈ Set.Ioc (1 / 6) (1 / 2)`. -/
theorem quantile_uniformMeasure_neg_sqrt_three_eq_symmUnimodalQuantileBound
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (1 / 6) (1 / 2)) :
    (TauCeti.Probability.uniformMeasure (-√3) √3).quantile (1 - γ) =
      symmUnimodalQuantileBound γ := by
  have hpos : (0 : ℝ) < √3 := by positivity
  have hu : 1 - γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  rw [TauCeti.Probability.quantile_uniformMeasure (by linarith : -√3 < (√3 : ℝ)) hu,
    symmUnimodalQuantileBound_of_mem_Ioc_one_sixth_one_half hγ.1 hγ.2]
  ring

end PaperLib.ProbabilityTheory
