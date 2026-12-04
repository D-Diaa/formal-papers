module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StatisticalMechanics.DeformedPolynuclearGrowth.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# KPZ Fluctuation Tightness and Hydrodynamic Limit for Deformed $t$-PNG

This module records the KPZ fluctuation tightness of the continuous-space deformed polynuclear
growth ($t$-PNG) height function as a published megatheorem following Aggarwal, Borodin, and
Wheeler (IMRN 2022, Theorem 1.2), and derives the hydrodynamic law of large numbers in probability
together with base-case and hypothesis-sharpness results under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.aggarwal_borodin_wheeler_tpng_fluctuation_tightness`: KPZ
  fluctuation tightness of the rescaled $t$-PNG droplet height for every $t \in [0, 1)$ (published
  megatheorem).
- `PaperLib.ProbabilityTheory.tendsto_tpngMeasure_abs_div_sqrt_ge` and
  `PaperLib.ProbabilityTheory.tendsto_tpngMeasure_abs_div_sqrt_lt`: convergence in probability of
  $N_t(\lambda) / \sqrt{\lambda}$ to $2 / \sqrt{1 - t}$ as $\lambda \to \infty$
  (`@[megatheorem_corollary]`).
- `PaperLib.ProbabilityTheory.tpngMeasure_zero_lam_fluctuation`,
  `PaperLib.ProbabilityTheory.not_tpng_fluctuation_tightness_of_one_le`, and
  `PaperLib.ProbabilityTheory.not_tpng_fluctuation_tightness_zero_delta`: zero-intensity base case
  and hypothesis-sharpness counterexamples proved under standard Lean axioms.

## References

- A. Aggarwal, A. Borodin, and M. Wheeler, *Deformed Polynuclear Growth in $(1+1)$ Dimensions*,
  *Int. Math. Res. Not. IMRN* (2022), Theorem 1.2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Published KPZ fluctuation tightness pillar -/

/-- **Aggarwal–Borodin–Wheeler (2022) KPZ fluctuation tightness for deformed $t$-PNG**:
for every deformation parameter $t \in [0, 1)$, the rescaled $t$-PNG height fluctuations
$(N_t(\lambda) - 2\sqrt{\lambda}/\sqrt{1-t}) / ((1-t)^{-1/6} \lambda^{1/6})$ are tight as
$\lambda \to \infty$ (consequence of weak convergence to the GUE Tracy–Widom distribution $F_2$,
A. Aggarwal, A. Borodin, and M. Wheeler, *Deformed Polynuclear Growth in $(1+1)$ Dimensions*,
*Int. Math. Res. Not. IMRN* (2022), Theorem 1.2). -/
megatheorem aggarwal_borodin_wheeler_tpng_fluctuation_tightness
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ lam : ℝ in Filter.atTop,
      1 - δ ≤ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
            ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R}

/-! ### Private helper lemmas -/

private theorem measurableSet_tpng_fluctuation (lam t R : ℝ) :
    MeasurableSet
      {cfg : TPNGConfig |
        |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
          ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R} := by
  have hmeas : Measurable (fun cfg : TPNGConfig ↦
      |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
        ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))|) :=
    continuous_abs.measurable.comp
      (((measurable_from_top.comp measurable_tpngHeight).sub_const _).div_const _)
  exact hmeas measurableSet_Iic

private theorem measurableSet_tpng_abs_div_sqrt_ge (lam t ε : ℝ) :
    MeasurableSet
      {cfg : TPNGConfig |
        ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|} := by
  have hmeas : Measurable (fun cfg : TPNGConfig ↦
      |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|) :=
    continuous_abs.measurable.comp
      (((measurable_from_top.comp measurable_tpngHeight).div_const _).sub_const _)
  exact hmeas measurableSet_Ici

private theorem rpow_third_mul_rpow_sixth {lam : ℝ} (hlam : 0 < lam) :
    lam ^ ((1 : ℝ) / 3) * lam ^ ((1 : ℝ) / 6) = Real.sqrt lam := by
  rw [← Real.rpow_add hlam, Real.sqrt_eq_rpow]
  norm_num

private theorem lt_rpow_third_of_pow_three_lt {c lam : ℝ} (hc : 0 ≤ c) (hlt : c ^ (3 : ℕ) < lam) :
    c < lam ^ ((1 : ℝ) / 3) := by
  have h1 : (c ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < lam ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow (pow_nonneg hc 3) hlt (by norm_num)
  have h2 : (c ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    norm_num
  rwa [h2] at h1

/-! ### Hydrodynamic law of large numbers (megatheorem corollaries) -/

/-- Hydrodynamic law of large numbers for the deformed $t$-PNG height function (upper tail form):
for every $t \in [0, 1)$ and $\varepsilon > 0$, the probability that
$|N_t(\lambda) / \sqrt{\lambda} - 2 / \sqrt{1 - t}| \ge \varepsilon$ vanishes as
$\lambda \to \infty$. -/
@[megatheorem_corollary] theorem tendsto_tpngMeasure_abs_div_sqrt_ge
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun lam : ℝ ↦ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|})
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨R, hR, hTight⟩ :=
    aggarwal_borodin_wheeler_tpng_fluctuation_tightness ht0 ht1 (half_pos hδ)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hpowt : 0 < (1 - t) ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos h1t _
  let c : ℝ := R * (1 - t) ^ (-(1 : ℝ) / 6) / ε
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hR.le hpowt.le) hε.le
  have hLarge : ∀ᶠ lam : ℝ in Filter.atTop, max 0 (c ^ (3 : ℕ)) < lam :=
    Filter.eventually_gt_atTop (max 0 (c ^ (3 : ℕ)))
  filter_upwards [hTight, hLarge] with lam hlamTight hlamLarge
  have hlam : 0 < lam := lt_of_le_of_lt (le_max_left _ _) hlamLarge
  have hc3 : c ^ (3 : ℕ) < lam := lt_of_le_of_lt (le_max_right _ _) hlamLarge
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hscale_pos : 0 < (1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6) :=
    mul_pos hpowt (Real.rpow_pos_of_pos hlam _)
  have hscale_lt :
      R * ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6)) < ε * Real.sqrt lam := by
    have hlt3 : c < lam ^ ((1 : ℝ) / 3) := lt_rpow_third_of_pow_three_lt hc hc3
    have hmul :
        c * lam ^ ((1 : ℝ) / 6) < lam ^ ((1 : ℝ) / 3) * lam ^ ((1 : ℝ) / 6) :=
      mul_lt_mul_of_pos_right hlt3 (Real.rpow_pos_of_pos hlam _)
    rw [rpow_third_mul_rpow_sixth hlam] at hmul
    have hmul' := mul_lt_mul_of_pos_left hmul hε
    have hsimp :
        ε * (c * lam ^ ((1 : ℝ) / 6)) =
          R * ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6)) := by
      dsimp only [c]
      field_simp [hε.ne']
    rwa [hsimp] at hmul'
  have hsub :
      {cfg : TPNGConfig |
        ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|} ⊆
        {cfg : TPNGConfig |
          |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
            ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R}ᶜ := by
    intro cfg hcfg hle
    simp only [Set.mem_ofPred_eq] at hcfg hle
    have hmul_eq :
        ((tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)) * Real.sqrt lam =
          (tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t) := by
      field_simp [hsqrt.ne']
    have habs_mul :
        |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)| * Real.sqrt lam =
          |(tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)| := by
      rw [← hmul_eq, abs_mul, abs_of_pos hsqrt]
    have hlower :
        ε * Real.sqrt lam ≤ |(tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)| := by
      rw [← habs_mul]
      exact mul_le_mul_of_nonneg_right hcfg hsqrt.le
    have hupper :
        |(tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)| ≤
          R * ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6)) := by
      rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos] at hle
      exact hle
    linarith
  have : IsProbabilityMeasure (tpngMeasure lam t) :=
    isProbabilityMeasure_tpngMeasure hlam.le ht0 ht1
  have hmono :
      (tpngMeasure lam t).real
          {cfg : TPNGConfig |
            ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|} ≤
        (tpngMeasure lam t).real
          {cfg : TPNGConfig |
            |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
              ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R}ᶜ :=
    measureReal_mono hsub
  rw [probReal_compl_eq_one_sub (measurableSet_tpng_fluctuation lam t R)] at hmono
  have hnonneg :
      0 ≤ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|} :=
    measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Hydrodynamic law of large numbers for the deformed $t$-PNG height function (concentration form):
for every $t \in [0, 1)$ and $\varepsilon > 0$, the probability that
$|N_t(\lambda) / \sqrt{\lambda} - 2 / \sqrt{1 - t}| < \varepsilon$ converges to $1$ as
$\lambda \to \infty$. -/
@[megatheorem_corollary] theorem tendsto_tpngMeasure_abs_div_sqrt_lt
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun lam : ℝ ↦ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)| < ε})
      Filter.atTop (nhds 1) := by
  have hge := tendsto_tpngMeasure_abs_div_sqrt_ge ht0 ht1 hε
  have hsub :
      Filter.Tendsto
        (fun lam : ℝ ↦
          1 - (tpngMeasure lam t).real
            {cfg : TPNGConfig |
              ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|})
        Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hge
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
  have : IsProbabilityMeasure (tpngMeasure lam t) :=
    isProbabilityMeasure_tpngMeasure hlam ht0 ht1
  have hcompl :
      {cfg : TPNGConfig |
        |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)| < ε} =
        {cfg : TPNGConfig |
          ε ≤ |(tpngHeight cfg : ℝ) / Real.sqrt lam - 2 / Real.sqrt (1 - t)|}ᶜ := by
    ext cfg
    simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_tpng_abs_div_sqrt_ge lam t ε)]

/-! ### Base case and hypothesis-sharpness counterexamples (standard Lean axioms) -/

/-- Base case at zero intensity $\lambda = 0$ (multiplicative form, avoiding division by $0$):
for every $t \in [0, 1)$ and $R \in \mathbb{R}$, the zero-intensity fluctuation event
$|H(\omega) - 2\sqrt{0}/\sqrt{1-t}| \le R (1 - t)^{-1/6} 0^{1/6}$ equals $\{H(\omega) = 0\}$
and has probability $1$. -/
theorem tpngMeasure_zero_lam_fluctuation
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (R : ℝ) :
    (tpngMeasure 0 t).real
      {cfg : TPNGConfig |
        |(tpngHeight cfg : ℝ) - 2 * Real.sqrt 0 / Real.sqrt (1 - t)| ≤
          R * ((1 - t) ^ (-(1 : ℝ) / 6) * (0 : ℝ) ^ ((1 : ℝ) / 6))} = 1 := by
  have : IsProbabilityMeasure (tpngMeasure 0 t) :=
    isProbabilityMeasure_tpngMeasure le_rfl ht0 ht1
  have heq :
      {cfg : TPNGConfig |
        |(tpngHeight cfg : ℝ) - 2 * Real.sqrt 0 / Real.sqrt (1 - t)| ≤
          R * ((1 - t) ^ (-(1 : ℝ) / 6) * (0 : ℝ) ^ ((1 : ℝ) / 6))} =
        {cfg : TPNGConfig | tpngHeight cfg = 0} := by
    ext cfg
    simp
  rw [heq, tpngMeasure_real_height_eq_zero, neg_zero, Real.exp_zero]

/-- Sharpness of the condition $t < 1$: for every $t \ge 1$, the fluctuation tightness bound fails
because the total real-valued mass of `tpngMeasure lam t` collapses to $e^{-\lambda} \to 0$. -/
theorem not_tpng_fluctuation_tightness_of_one_le {t : ℝ} (ht1 : 1 ≤ t) :
    ¬ ∀ {δ : ℝ}, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ᶠ lam : ℝ in Filter.atTop,
      1 - δ ≤ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
            ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R} := by
  intro h
  obtain ⟨R, _hR, hTight⟩ := h (δ := (1 : ℝ) / 2) (by norm_num)
  have hLarge : ∀ᶠ lam : ℝ in Filter.atTop, (2 : ℝ) ≤ lam := Filter.eventually_ge_atTop 2
  obtain ⟨lam, hlamTight, hlam2⟩ := (hTight.and hLarge).exists
  have huniv_real : (tpngMeasure lam t).real Set.univ = Real.exp (-lam) :=
    tpngMeasure_real_univ_of_one_le lam ht1
  have hne_top : tpngMeasure lam t Set.univ ≠ ⊤ := by
    intro htop
    have h0 : (tpngMeasure lam t).real Set.univ = 0 := by
      simp [Measure.real, htop]
    linarith [Real.exp_pos (-lam)]
  have hmono :
      (tpngMeasure lam t).real
          {cfg : TPNGConfig |
            |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
              ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R} ≤
        (tpngMeasure lam t).real Set.univ :=
    measureReal_mono (Set.subset_univ _) hne_top
  rw [huniv_real] at hmono
  have hexp_ge : (3 : ℝ) ≤ Real.exp lam := by
    linarith [Real.add_one_le_exp lam]
  have hexp_lt : Real.exp (-lam) < (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp lam)⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_ge
    linarith
  linarith

/-- Sharpness of the condition $\delta > 0$: for every $t \in [0, 1)$, fluctuation tightness fails
at $\delta = 0$ because the zero-height event has positive probability $e^{-\lambda}$ and lies
outside any fixed $[-R, R]$ fluctuation window for sufficiently large $\lambda$. -/
theorem not_tpng_fluctuation_tightness_zero_delta {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ¬ ∃ R : ℝ, 0 < R ∧ ∀ᶠ lam : ℝ in Filter.atTop,
      1 - (0 : ℝ) ≤ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
            ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R} := by
  rintro ⟨R, hR, hTight⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
  have hpowt : 0 < (1 - t) ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos h1t _
  let c : ℝ := R * (1 - t) ^ (-(1 : ℝ) / 6) * Real.sqrt (1 - t) / 2
  have hc : 0 ≤ c := by positivity
  have hLarge : ∀ᶠ lam : ℝ in Filter.atTop, max 0 (c ^ (3 : ℕ)) < lam :=
    Filter.eventually_gt_atTop (max 0 (c ^ (3 : ℕ)))
  obtain ⟨lam, hlamTight, hlamLarge⟩ := (hTight.and hLarge).exists
  have hlam : 0 < lam := lt_of_le_of_lt (le_max_left _ _) hlamLarge
  have hc3 : c ^ (3 : ℕ) < lam := lt_of_le_of_lt (le_max_right _ _) hlamLarge
  have hscale_pos : 0 < (1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6) :=
    mul_pos hpowt (Real.rpow_pos_of_pos hlam _)
  have hR_lt :
      R < (2 * Real.sqrt lam / Real.sqrt (1 - t)) /
        ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6)) := by
    have hlt3 : c < lam ^ ((1 : ℝ) / 3) := lt_rpow_third_of_pow_three_lt hc hc3
    have hmul :
        c * lam ^ ((1 : ℝ) / 6) < lam ^ ((1 : ℝ) / 3) * lam ^ ((1 : ℝ) / 6) :=
      mul_lt_mul_of_pos_right hlt3 (Real.rpow_pos_of_pos hlam _)
    rw [rpow_third_mul_rpow_sixth hlam] at hmul
    rw [lt_div_iff₀ hscale_pos, lt_div_iff₀ hsq1t]
    have h2 := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 2)
    have hsimp :
        2 * (c * lam ^ ((1 : ℝ) / 6)) =
          R * ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6)) * Real.sqrt (1 - t) := by
      dsimp only [c]
      ring
    linarith
  have hsub :
      {cfg : TPNGConfig |
        |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
          ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R} ⊆
        {cfg : TPNGConfig | tpngHeight cfg = 0}ᶜ := by
    intro cfg hcfg hzero
    simp only [Set.mem_ofPred_eq] at hcfg hzero
    rw [hzero, Nat.cast_zero, zero_sub, neg_div, abs_neg,
      abs_of_pos (div_pos (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hlam)) hsq1t)
        hscale_pos)] at hcfg
    linarith
  have : IsProbabilityMeasure (tpngMeasure lam t) :=
    isProbabilityMeasure_tpngMeasure hlam.le ht0 ht1
  have hmeas0 : MeasurableSet {cfg : TPNGConfig | tpngHeight cfg = 0} :=
    measurable_tpngHeight (measurableSet_singleton 0)
  have hmono :
      (tpngMeasure lam t).real
          {cfg : TPNGConfig |
            |((tpngHeight cfg : ℝ) - 2 * Real.sqrt lam / Real.sqrt (1 - t)) /
              ((1 - t) ^ (-(1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 6))| ≤ R} ≤
        (tpngMeasure lam t).real {cfg : TPNGConfig | tpngHeight cfg = 0}ᶜ :=
    measureReal_mono hsub
  rw [probReal_compl_eq_one_sub hmeas0, tpngMeasure_real_height_eq_zero lam t] at hmono
  linarith [Real.exp_pos (-lam)]

end PaperLib.ProbabilityTheory
