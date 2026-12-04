module

public import PaperLib.Probability.RegularVariation.Basic

/-!
# Embrechts–Goldie Product Closure and Breiman's Lemma for Regularly Varying Laws

This module proves multiplicative product closure (the Embrechts–Goldie theorem) and Breiman's
asymptotic moment theorem for positive regularly varying probability laws on $\mathbb{R}$ and
independent almost surely positive real-valued random variables.

## Main declarations

- **Embrechts–Goldie product closure (measure level)**:
  `MeasureTheory.Measure.HasRegularlyVaryingTail.map_mul_of_tendsto_div_eq_zero`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.map_mul_of_lt`,
  `MeasureTheory.Measure.HasRegularlyVaryingTail.map_mul`: if $\mu \in \mathrm{RV}(\alpha; 1, 0)$
  is supported on $(0, \infty)$ and $\nu$ is a probability law supported on $(0, \infty)$ satisfying
  either $\nu((x, \infty)) / \mu((x, \infty)) \to 0$ (in particular, $\nu \in \mathrm{RV}(\beta;
  1, 0)$ with $\beta > \alpha$) or $\nu \in \mathrm{RV}(\alpha; 1, 0)$, then the multiplicative
  convolution $(\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1}$ belongs to
  $\mathrm{RV}(\alpha; 1, 0)$.
- **Embrechts–Goldie product closure (random-variable level)**:
  `ProbabilityTheory.HasRegularlyVaryingTail.mul_of_tendsto_div_eq_zero`,
  `ProbabilityTheory.HasRegularlyVaryingTail.mul_of_lt`,
  `ProbabilityTheory.HasRegularlyVaryingTail.mul`: corresponding product closure theorems for
  independent almost surely positive random variables $X, Y$ with $X \in \mathrm{RV}(\alpha; 1, 0)$.
- **Breiman's lemma**:
  `MeasureTheory.Measure.HasRegularlyVaryingTail.tendsto_map_mul_Ioi_div_Ioi` and
  `ProbabilityTheory.HasRegularlyVaryingTail.tendsto_measureReal_mul_gt_div`: if $X \in
  \mathrm{RV}(\alpha; 1, 0)$ and $Y$ are independent and almost surely positive with
  $\mathbb{E}[Y^{\alpha + \varepsilon}] < \infty$ for some $\varepsilon > 0$, then
  $\mathbb{P}(X Y > x) / \mathbb{P}(X > x) \to \mathbb{E}[Y^\alpha]$ as $x \to +\infty$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal

namespace MeasureTheory.Measure

/-! ### 1. Product-Measure Slice Formulas and Positive-Support Plumbing -/

private lemma measurable_measureReal_Ioi (μ : Measure ℝ) :
    Measurable (fun x : ℝ ↦ μ.real (Set.Ioi x)) :=
  ENNReal.measurable_toReal.comp
    (Antitone.measurable fun _ _ hxy ↦ measure_mono (Set.Ioi_subset_Ioi hxy))

private lemma ae_pos_of_measure_Iic_zero {μ : Measure ℝ} (h0 : μ (Set.Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext x; simp]; exact h0

private lemma ae_prod_pos {μ ν : Measure ℝ}
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) :
    ∀ᵐ p ∂(μ.prod ν), 0 < p.1 ∧ 0 < p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_pos_of_measure_Iic_zero hμ0)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_of_measure_Iic_zero hν0))

private lemma map_mul_measure_Iic_zero {μ ν : Measure ℝ}
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) (Set.Iic 0) = 0 := by
  rw [Measure.map_apply continuous_mul.measurable measurableSet_Iic,
    show (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Set.Iic 0 = {p : ℝ × ℝ | ¬ 0 < p.1 * p.2} by
      ext p; simp, ← ae_iff]
  exact (ae_prod_pos hμ0 hν0).mono fun _ ⟨hx, hy⟩ ↦ mul_pos hx hy

private lemma integrable_measureReal_Ioi_div (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : ℝ) :
    Integrable (fun y : ℝ ↦ μ.real (Set.Ioi (r / y))) ν := by
  refine Integrable.of_bound
    ((measurable_measureReal_Ioi μ).comp (measurable_const.div measurable_id)).aestronglyMeasurable
    (μ.real Set.univ) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

private lemma map_mul_measureReal_Ioi_eq_integral (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν0 : ν (Set.Iic 0) = 0) (t : ℝ) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t) =
      ∫ y, μ.real (Set.Ioi (t / y)) ∂ν := by
  have hs : MeasurableSet {p : ℝ × ℝ | t < p.1 * p.2} :=
    measurableSet_lt measurable_const continuous_mul.measurable
  have hmap : ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) (Set.Ioi t) =
      ∫⁻ y, ENNReal.ofReal (μ.real (Set.Ioi (t / y))) ∂ν := by
    rw [Measure.map_apply continuous_mul.measurable measurableSet_Ioi]
    change (μ.prod ν) {p : ℝ × ℝ | t < p.1 * p.2} = _
    rw [Measure.prod_apply_symm hs]
    refine lintegral_congr_ae ((ae_pos_of_measure_Iic_zero hν0).mono fun y hy ↦ ?_)
    have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | t < p.1 * p.2} = Set.Ioi (t / y) := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact (div_lt_iff₀ hy).symm
    dsimp only; rw [hpre, ofReal_measureReal]
  have hofReal := ofReal_integral_eq_lintegral_ofReal (integrable_measureReal_Ioi_div μ ν t)
    (ae_of_all _ fun _ ↦ measureReal_nonneg)
  rw [measureReal_def, hmap, ← hofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma measureReal_prod_slice_Ioc_left (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a r : ℝ) :
    (μ.prod ν).real {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 a ∧ r / p.2 < p.1} =
      ∫ y in Set.Ioc 0 a, μ.real (Set.Ioi (r / y)) ∂ν := by
  let s : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 a ∧ r / p.2 < p.1}
  have hs : MeasurableSet s :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      (measurableSet_lt (measurable_const.div measurable_snd) measurable_fst)
  have hmeas : (μ.prod ν) s =
      ∫⁻ y in Set.Ioc 0 a, ENNReal.ofReal (μ.real (Set.Ioi (r / y))) ∂ν := by
    rw [Measure.prod_apply_symm hs, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Set.Ioc 0 a
    · have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' s = Set.Ioi (r / y) := by
        ext x; simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, hy, true_and]
      rw [Set.indicator_of_mem hy, hpre, ofReal_measureReal]
    · have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' s = ∅ := by
        ext x; simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun hmem ↦ (hy hmem).elim
      rw [Set.indicator_of_notMem hy, hpre, measure_empty]
  have hofReal := ofReal_integral_eq_lintegral_ofReal
    ((integrable_measureReal_Ioi_div μ ν r).integrableOn (s := Set.Ioc 0 a))
    (ae_of_all _ fun _ ↦ measureReal_nonneg)
  rw [measureReal_def, hmeas, ← hofReal,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg)]

private lemma measureReal_prod_slice_Ioc_right (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a r : ℝ) :
    (μ.prod ν).real {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 a ∧ r / p.1 < p.2} =
      ∫ x in Set.Ioc 0 a, ν.real (Set.Ioi (r / x)) ∂μ := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 a ∧ r / p.1 < p.2} :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_lt (measurable_const.div measurable_fst) measurable_snd)
  rw [← Measure.prod_swap, map_measureReal_apply measurable_swap hs]
  have hpre : Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 a ∧ r / p.1 < p.2} =
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 a ∧ r / p.2 < p.1} := by ext ⟨x, y⟩; simp
  rw [hpre]
  exact measureReal_prod_slice_Ioc_left ν μ a r

private lemma hasRegularlyVaryingTail_one_zero_of_isRegularlyVarying_Ioi
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) (h0 : μ (Set.Iic 0) = 0)
    (hrv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ μ.real (Set.Ioi t)) (-α)) :
    μ.HasRegularlyVaryingTail α 1 0 := by
  have hL : Asymptotics.IsSlowlyVarying (fun t : ℝ ↦ t ^ α * μ.real (Set.Ioi t)) := by
    simpa only [neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv
  refine (show μ.HasRegularlyVaryingRightTail α (fun t : ℝ ↦ t ^ α * μ.real (Set.Ioi t)) from
    Measure.hasRegularlyVaryingRightTail_iff.mpr ⟨‹_›, h0, hL, fun t ht ↦ ?_⟩)
    |>.hasRegularlyVaryingTail hα
  rw [mul_right_comm, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma exists_pos_measureReal_Ici_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) : ∃ y₀ > 0, 0 < ν.real (Set.Ici y₀) := by
  have hIoi_eq : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)) := by
    ext y; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (one_div_pos.mpr (by positivity)) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy; exact ⟨n, hn.le⟩
  have hIoi_one : ν (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, prob_compl_eq_one_iff measurableSet_Iic]; exact hν0
  by_contra h_all; push Not at h_all
  have h_zero : ∀ n : ℕ, ν (Set.Ici (1 / ((n : ℝ) + 1))) = 0 := fun n ↦
    (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (le_antisymm
      (h_all (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by positivity))) measureReal_nonneg)
  have h_null : ν (Set.Ioi 0) = 0 := by rw [hIoi_eq, measure_iUnion_null h_zero]
  rw [hIoi_one] at h_null; exact one_ne_zero h_null

private lemma measureReal_Ioi_mul_le_map_mul {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {y₀ t : ℝ} (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    μ.real (Set.Ioi (t / y₀)) * ν.real (Set.Ici y₀) ≤
      ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t) := by
  rw [map_measureReal_apply continuous_mul.measurable measurableSet_Ioi, ← measureReal_prod_prod]
  refine measureReal_mono ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Set.mem_Ioi] at hx; simp only [Set.mem_Ici] at hy
  simp only [Set.mem_preimage, Set.mem_Ioi]
  exact ((div_lt_iff₀ hy₀).mp hx).trans_le
    (mul_le_mul_of_nonneg_left hy ((div_nonneg ht hy₀.le).trans_lt hx).le)

private lemma isRegularlyVarying_of_tendsto_div_gt_one {f : ℝ → ℝ} {ρ : ℝ}
    (hf_pos : ∀ᶠ t in atTop, 0 < f t)
    (hf_gt : ∀ c > 1, Tendsto (fun t : ℝ ↦ f (c * t) / f t) atTop (𝓝 (c ^ ρ))) :
    Asymptotics.IsRegularlyVarying f ρ := by
  refine Asymptotics.isRegularlyVarying_iff.mpr ⟨hf_pos, fun c hc ↦ ?_⟩
  rcases lt_trichotomy c 1 with hc_lt | rfl | hc_gt
  · have hlim := ((hf_gt c⁻¹ ((one_lt_inv₀ hc).mpr hc_lt)).comp
        (tendsto_id.const_mul_atTop hc)).inv₀
      (Real.rpow_pos_of_pos (inv_pos.mpr hc) ρ).ne'
    rw [Real.inv_rpow hc.le, inv_inv] at hlim
    refine hlim.congr' ?_
    filter_upwards [hf_pos, (tendsto_id.const_mul_atTop hc).eventually hf_pos] with t _ _
    dsimp only [Function.comp_apply, id_eq]
    rw [inv_div, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · simp only [one_mul, Real.one_rpow]
    exact tendsto_const_nhds.congr' (hf_pos.mono fun _ ht ↦ (div_self ht.ne').symm)
  · exact hf_gt c hc_gt

private lemma eventually_rpow_band_of_isRegularlyVarying {S : ℝ → ℝ} {α c ε : ℝ}
    (hS : Asymptotics.IsRegularlyVarying S (-α)) (hS_pos : ∀ u > 0, 0 < S u)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ M > 0, ∀ u ≥ M,
      (c ^ (-α) - ε) * S u ≤ S (c * u) ∧ S (c * u) ≤ (c ^ (-α) + ε) * S u := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((hS.tendsto_div hc).eventually (Metric.ball_mem_nhds (c ^ (-α)) hε))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨M, hM_pos, fun u hu ↦ ?_⟩
  have hdist := hM₀ u ((le_max_left _ _).trans hu)
  rw [Real.dist_eq, abs_lt] at hdist
  have hSu : 0 < S u := hS_pos u (hM_pos.trans_le hu)
  rw [lt_sub_iff_add_lt, sub_lt_iff_lt_add, div_lt_iff₀ hSu, lt_div_iff₀ hSu] at hdist
  exact ⟨by linarith, by linarith⟩

private lemma slice_band (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set ℝ} {c ε M α t : ℝ} (h_ge : ∀ᵐ y ∂(ν.restrict s), M ≤ t / y)
    (hband : ∀ u ≥ M, (c ^ (-α) - ε) * μ.real (Set.Ioi u) ≤ μ.real (Set.Ioi (c * u)) ∧
      μ.real (Set.Ioi (c * u)) ≤ (c ^ (-α) + ε) * μ.real (Set.Ioi u)) :
    (c ^ (-α) - ε) * ∫ y in s, μ.real (Set.Ioi (t / y)) ∂ν ≤
        ∫ y in s, μ.real (Set.Ioi (c * t / y)) ∂ν ∧
      ∫ y in s, μ.real (Set.Ioi (c * t / y)) ∂ν ≤
        (c ^ (-α) + ε) * ∫ y in s, μ.real (Set.Ioi (t / y)) ∂ν := by
  have hint1 := (integrable_measureReal_Ioi_div μ ν t).integrableOn (s := s)
  have hint2 := (integrable_measureReal_Ioi_div μ ν (c * t)).integrableOn (s := s)
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    refine integral_mono_ae (hint1.const_mul _) hint2 (h_ge.mono fun y hy ↦ ?_)
    dsimp only; rw [show c * t / y = c * (t / y) by ring]; exact (hband (t / y) hy).1
  · rw [← integral_const_mul]
    refine integral_mono_ae hint2 (hint1.const_mul _) (h_ge.mono fun y hy ↦ ?_)
    dsimp only; rw [show c * t / y = c * (t / y) by ring]; exact (hband (t / y) hy).2

/-! ### 2. Embrechts–Goldie Product Closure -/

private lemma map_mul_tail_div_eq_zero {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {α M : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0) (hμ0 : μ (Set.Iic 0) = 0)
    (hν0 : ν (Set.Iic 0) = 0) (hM : 0 < M)
    (htail : Tendsto (fun x : ℝ ↦ ν.real (Set.Ioi x) / μ.real (Set.Ioi x)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ν.real (Set.Ioi (t / M)) /
        ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t)) atTop (𝓝 0) := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let S : ℝ → ℝ := fun x ↦ μ.real (Set.Ioi x)
  have hS_rv : Asymptotics.IsRegularlyVarying S (-α) := hμ.isRegularlyVarying_Ioi zero_lt_one
  have hS_pos : ∀ t > 0, 0 < S t :=
    fun t ht ↦ (hμ.hasRegularlyVaryingRightTail hμ0).measureReal_Ioi_pos ht
  obtain ⟨y₀, hy₀, hν_y₀⟩ := exists_pos_measureReal_Ici_pos hν0
  have hratio_y₀ : Tendsto (fun t : ℝ ↦ S (t / M) / S (t / y₀)) atTop (𝓝 ((y₀ / M) ^ (-α))) := by
    refine ((hS_rv.tendsto_div (div_pos hy₀ hM)).comp
      (tendsto_id.const_mul_atTop (inv_pos.mpr hy₀))).congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [show y₀ / M * (y₀⁻¹ * t) = t / M by field_simp [hy₀.ne', hM.ne'],
      show y₀⁻¹ * t = t / y₀ by field_simp [hy₀.ne']]
  have htail_comp : Tendsto (fun t : ℝ ↦ ν.real (Set.Ioi (t / M)) / S (t / M)) atTop (𝓝 0) :=
    (htail.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hM))).congr fun t ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [inv_mul_eq_div]
  have h_rhs : Tendsto (fun t : ℝ ↦
      (ν.real (Set.Ici y₀))⁻¹ * (ν.real (Set.Ioi (t / M)) / S (t / M)) *
        (S (t / M) / S (t / y₀))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (ν.real (Set.Ici y₀))⁻¹)).mul htail_comp).mul hratio_y₀
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) ?_ h_rhs
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hSM_pos : 0 < S (t / M) := hS_pos _ (div_pos ht hM)
  have hSy₀_pos : 0 < S (t / y₀) := hS_pos _ (div_pos ht hy₀)
  calc ν.real (Set.Ioi (t / M)) /
        ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t)
      ≤ ν.real (Set.Ioi (t / M)) / (S (t / y₀) * ν.real (Set.Ici y₀)) :=
        div_le_div_of_nonneg_left measureReal_nonneg (mul_pos hSy₀_pos hν_y₀)
          (measureReal_Ioi_mul_le_map_mul hy₀ ht.le)
    _ = (ν.real (Set.Ici y₀))⁻¹ * (ν.real (Set.Ioi (t / M)) / S (t / M)) *
          (S (t / M) / S (t / y₀)) := by
        field_simp [hν_y₀.ne', hSM_pos.ne', hSy₀_pos.ne']

/-- **Embrechts–Goldie product closure, tail-dominated case (measure level)**:
if $\mu \in \mathrm{RV}(\alpha; 1, 0)$ is supported on $(0, \infty)$ and $\nu$ is a probability
measure supported on $(0, \infty)$ with $\nu((x, \infty)) / \mu((x, \infty)) \to 0$ as
$x \to +\infty$, then the product law $(\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1}$
belongs to $\mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.map_mul_of_tendsto_div_eq_zero
    {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {α : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0)
    (htail : Tendsto (fun x : ℝ ↦ ν.real (Set.Ioi x) / μ.real (Set.Ioi x)) atTop (𝓝 0)) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).HasRegularlyVaryingTail α 1 0 := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let π : Measure ℝ := (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  have _hprob_π : IsProbabilityMeasure π := inferInstance
  let S : ℝ → ℝ := fun x ↦ μ.real (Set.Ioi x)
  let H : ℝ → ℝ := fun t ↦ π.real (Set.Ioi t)
  have hS_rv : Asymptotics.IsRegularlyVarying S (-α) := hμ.isRegularlyVarying_Ioi zero_lt_one
  have hS_pos : ∀ t > 0, 0 < S t :=
    fun t ht ↦ (hμ.hasRegularlyVaryingRightTail hμ0).measureReal_Ioi_pos ht
  obtain ⟨y₀, hy₀, hν_y₀⟩ := exists_pos_measureReal_Ici_pos hν0
  have hH_pos : ∀ t > 0, 0 < H t := fun t ht ↦
    (mul_pos (hS_pos (t / y₀) (div_pos ht hy₀)) hν_y₀).trans_le
      (measureReal_Ioi_mul_le_map_mul hy₀ ht.le)
  have hrv : Asymptotics.IsRegularlyVarying H (-α) := by
    refine Asymptotics.isRegularlyVarying_iff.mpr
      ⟨(eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ hH_pos _ ht, fun c hc ↦ ?_⟩
    rw [Metric.tendsto_nhds]; intro η hη; let ε : ℝ := η / 2
    obtain ⟨M, hM_pos, hS_band⟩ :=
      eventually_rpow_band_of_isRegularlyVarying hS_rv hS_pos hc (half_pos hη)
    have h_tail_lim := map_mul_tail_div_eq_zero hμ hμ0 hν0 hM_pos htail
    let I₁ : ℝ → ℝ := fun t ↦ ∫ y in Set.Iic (t / M), S (t / y) ∂ν
    let I₂ : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioi (t / M), S (t / y) ∂ν
    let I₂' : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioi (t / M), S (c * t / y) ∂ν
    have hsplit (r t : ℝ) : H (r * t) = (∫ y in Set.Iic (t / M), S (r * t / y) ∂ν) +
        ∫ y in Set.Ioi (t / M), S (r * t / y) ∂ν := by
      change π.real (Set.Ioi (r * t)) = _
      rw [map_mul_measureReal_Ioi_eq_integral μ ν hν0 (r * t)]
      have hcomp := integral_add_compl (s := Set.Iic (t / M)) measurableSet_Iic
        (integrable_measureReal_Ioi_div μ ν (r * t))
      rw [compl_Iic] at hcomp; exact hcomp.symm
    have hI₂_le (r t : ℝ) : 0 ≤ ∫ y in Set.Ioi (t / M), S (r * t / y) ∂ν ∧
        ∫ y in Set.Ioi (t / M), S (r * t / y) ∂ν ≤ ν.real (Set.Ioi (t / M)) := by
      refine ⟨setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg, ?_⟩
      calc ∫ y in Set.Ioi (t / M), S (r * t / y) ∂ν ≤ ∫ _ in Set.Ioi (t / M), (1 : ℝ) ∂ν :=
            setIntegral_mono_on ((integrable_measureReal_Ioi_div μ ν (r * t)).integrableOn)
              (integrableOn_const (hs := measure_ne_top ν _)) measurableSet_Ioi
              fun y _ ↦ show S (r * t / y) ≤ 1 from
                probReal_univ (μ := μ) ▸ measureReal_mono (Set.subset_univ _)
        _ = ν.real (Set.Ioi (t / M)) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hI₂_lim : Tendsto (fun t : ℝ ↦ I₂ t / H t) atTop (𝓝 0) :=
      squeeze_zero'
        (Eventually.of_forall fun t ↦ div_nonneg
          (by simpa only [one_mul] using (hI₂_le 1 t).1) measureReal_nonneg)
        (Eventually.of_forall fun t ↦ div_le_div_of_nonneg_right
          (by simpa only [one_mul] using (hI₂_le 1 t).2) measureReal_nonneg) h_tail_lim
    have hI₂'_lim : Tendsto (fun t : ℝ ↦ I₂' t / H t) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t ↦ div_nonneg (hI₂_le c t).1 measureReal_nonneg)
        (Eventually.of_forall fun t ↦ div_le_div_of_nonneg_right
          (hI₂_le c t).2 measureReal_nonneg) h_tail_lim
    have hI₁_lim : Tendsto (fun t : ℝ ↦ I₁ t / H t) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hI₂_lim; rw [sub_zero] at h1
      refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      have hsum : H t = I₁ t + I₂ t := by simpa only [one_mul] using hsplit 1 t
      calc 1 - I₂ t / H t = (H t - I₂ t) / H t := one_sub_div (hH_pos t ht).ne'
        _ = I₁ t / H t := by rw [hsum, add_sub_cancel_right]
    have h_up_lim : Tendsto (fun t : ℝ ↦ (c ^ (-α) + ε) * (I₁ t / H t) + I₂' t / H t)
        atTop (𝓝 (c ^ (-α) + ε)) := by
      simpa only [mul_one, add_zero] using (tendsto_const_nhds.mul hI₁_lim).add hI₂'_lim
    have h_lo_lim : Tendsto (fun t : ℝ ↦ (c ^ (-α) - ε) * (I₁ t / H t))
        atTop (𝓝 (c ^ (-α) - ε)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hI₁_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      h_up_lim.eventually (eventually_lt_nhds (show c ^ (-α) + ε < c ^ (-α) + η by
        dsimp only [ε]; linarith)),
      h_lo_lim.eventually (eventually_gt_nhds (show c ^ (-α) - η < c ^ (-α) - ε by
        dsimp only [ε]; linarith))] with t ht h_up h_lo
    have h_ge_M : ∀ᵐ y ∂(ν.restrict (Set.Iic (t / M))), M ≤ t / y :=
      ((ae_restrict_of_ae (ae_pos_of_measure_Iic_zero hν0)).and
        (ae_restrict_mem measurableSet_Iic)).mono fun y ⟨hy_pos, hy_le⟩ ↦
          (le_div_iff₀ hy_pos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hM_pos).mp hy_le)
    have hI₁_band := slice_band μ ν h_ge_M hS_band
    have hH_pos_t : 0 < H t := hH_pos t ht
    have h_div_lo : (c ^ (-α) - ε) * (I₁ t / H t) ≤ H (c * t) / H t := by
      have h1 : (c ^ (-α) - ε) * I₁ t ≤ H (c * t) := by
        rw [hsplit c t]; dsimp only [I₁, S, ε]; linarith [hI₁_band.1, (hI₂_le c t).1]
      calc (c ^ (-α) - ε) * (I₁ t / H t) = ((c ^ (-α) - ε) * I₁ t) / H t := by ring
        _ ≤ H (c * t) / H t := div_le_div_of_nonneg_right h1 hH_pos_t.le
    have h_div_hi : H (c * t) / H t ≤ (c ^ (-α) + ε) * (I₁ t / H t) + I₂' t / H t := by
      have h1 : H (c * t) ≤ (c ^ (-α) + ε) * I₁ t + I₂' t := by
        rw [hsplit c t]; dsimp only [I₁, I₂', S, ε]; linarith [hI₁_band.2]
      calc H (c * t) / H t ≤ ((c ^ (-α) + ε) * I₁ t + I₂' t) / H t :=
            div_le_div_of_nonneg_right h1 hH_pos_t.le
        _ = (c ^ (-α) + ε) * (I₁ t / H t) + I₂' t / H t := by ring
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact hasRegularlyVaryingTail_one_zero_of_isRegularlyVarying_Ioi hμ.alpha_pos
    (map_mul_measure_Iic_zero hμ0 hν0) hrv

/-- **Embrechts–Goldie product closure, heavier-index corollary (measure level)**:
if $\mu \in \mathrm{RV}(\alpha; 1, 0)$ and $\nu \in \mathrm{RV}(\beta; 1, 0)$ with $\alpha < \beta$
are supported on $(0, \infty)$, then $(\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1}$ belongs
to $\mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.map_mul_of_lt
    {μ ν : Measure ℝ} {α β : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0) (hν : ν.HasRegularlyVaryingTail β 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) (hαβ : α < β) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).HasRegularlyVaryingTail α 1 0 := by
  have _hprob_ν : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let L_X : ℝ → ℝ := fun x ↦ x ^ α * μ.real (Set.Ioi x)
  let L_Y : ℝ → ℝ := fun x ↦ x ^ β * ν.real (Set.Ioi x)
  have hLX : Asymptotics.IsSlowlyVarying L_X := by
    simpa only [neg_neg] using Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (hμ.isRegularlyVarying_Ioi zero_lt_one)
  have hLY : Asymptotics.IsSlowlyVarying L_Y := by
    simpa only [neg_neg] using Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (hν.isRegularlyVarying_Ioi zero_lt_one)
  have hL_meas : Measurable (fun x : ℝ ↦ L_Y x / L_X x) :=
    ((measurable_id.pow_const β).mul (measurable_measureReal_Ioi ν)).div
      ((measurable_id.pow_const α).mul (measurable_measureReal_Ioi μ))
  have h_decay := (hLY.div hLX).tendsto_rpow_neg_mul_nhds_zero hL_meas (sub_pos.mpr hαβ)
  have htail : Tendsto (fun x : ℝ ↦ ν.real (Set.Ioi x) / μ.real (Set.Ioi x)) atTop (𝓝 0) := by
    refine h_decay.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [L_X, L_Y]
    have hpow : x ^ (-(β - α)) * x ^ β / x ^ α = 1 := by
      rw [← Real.rpow_add hx, show -(β - α) + β = α by ring,
        div_self (Real.rpow_pos_of_pos hx α).ne']
    calc x ^ (-(β - α)) * ((x ^ β * ν.real (Set.Ioi x)) / (x ^ α * μ.real (Set.Ioi x)))
        = (x ^ (-(β - α)) * x ^ β / x ^ α) * (ν.real (Set.Ioi x) / μ.real (Set.Ioi x)) := by
          ring
      _ = ν.real (Set.Ioi x) / μ.real (Set.Ioi x) := by rw [hpow, one_mul]
  exact hμ.map_mul_of_tendsto_div_eq_zero hμ0 hν0 htail

private lemma map_mul_dyadic_strip_tendsto {μ ν : Measure ℝ} {α : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0) (hν : ν.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) (j : ℕ) :
    Tendsto (fun t : ℝ ↦
      (μ.prod ν).real (Set.Ioi (((2 : ℝ) ^ j)⁻¹ * Real.sqrt t) ×ˢ
        Set.Ioc ((2 : ℝ) ^ j * Real.sqrt t) ((2 : ℝ) ^ (j + 1) * Real.sqrt t)) /
      (μ.real (Set.Ioi (Real.sqrt t)) * ν.real (Set.Ioi (Real.sqrt t))))
      atTop (𝓝 (1 - (2 : ℝ) ^ (-α))) := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _hprob_ν : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun _ hx ↦
      (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
  have hprod_lim :=
    (((hμ.isRegularlyVarying_Ioi zero_lt_one).tendsto_div (inv_pos.mpr h2j_pos)).comp hsqrt_top).mul
      ((((hν.isRegularlyVarying_Ioi zero_lt_one).tendsto_div h2j_pos).comp hsqrt_top).sub
        (((hν.isRegularlyVarying_Ioi zero_lt_one).tendsto_div
          (pow_pos two_pos (j + 1))).comp hsqrt_top))
  have h1 : (((2 : ℝ) ^ j)⁻¹) ^ (-α) * ((2 : ℝ) ^ j) ^ (-α) = 1 := by
    rw [← Real.mul_rpow (inv_nonneg.mpr h2j_pos.le) h2j_pos.le, inv_mul_cancel₀ h2j_pos.ne',
      Real.one_rpow]
  have hlim_val : (((2 : ℝ) ^ j)⁻¹) ^ (-α) *
      (((2 : ℝ) ^ j) ^ (-α) - ((2 : ℝ) ^ (j + 1)) ^ (-α)) = 1 - (2 : ℝ) ^ (-α) := by
    rw [mul_sub, h1, pow_succ, Real.mul_rpow h2j_pos.le zero_le_two, ← mul_assoc, h1, one_mul]
  rw [hlim_val] at hprod_lim
  refine hprod_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only [Function.comp_apply]
  have hIoc_eq : ν.real (Set.Ioc ((2 : ℝ) ^ j * Real.sqrt t) ((2 : ℝ) ^ (j + 1) * Real.sqrt t)) =
      ν.real (Set.Ioi ((2 : ℝ) ^ j * Real.sqrt t)) -
        ν.real (Set.Ioi ((2 : ℝ) ^ (j + 1) * Real.sqrt t)) := by
    have hsub_le : (2 : ℝ) ^ j * Real.sqrt t ≤ (2 : ℝ) ^ (j + 1) * Real.sqrt t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j))
        (Real.sqrt_nonneg t)
    have hadd := measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (μ := ν)
      (s₁ := Set.Ioc ((2 : ℝ) ^ j * Real.sqrt t) ((2 : ℝ) ^ (j + 1) * Real.sqrt t))
      (s₂ := Set.Ioi ((2 : ℝ) ^ (j + 1) * Real.sqrt t))
    rw [Set.Ioc_union_Ioi_eq_Ioi hsub_le] at hadd
    linarith
  rw [measureReal_prod_prod, hIoc_eq]
  have hSx : μ.real (Set.Ioi (Real.sqrt t)) ≠ 0 :=
    ((hμ.hasRegularlyVaryingRightTail hμ0).measureReal_Ioi_pos (Real.sqrt_pos.mpr ht)).ne'
  have hSy : ν.real (Set.Ioi (Real.sqrt t)) ≠ 0 :=
    ((hν.hasRegularlyVaryingRightTail hν0).measureReal_Ioi_pos (Real.sqrt_pos.mpr ht)).ne'
  field_simp [hSx, hSy]

private lemma map_mul_sqrt_prod_o {μ ν : Measure ℝ} {α : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0) (hν : ν.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) :
    Tendsto (fun t : ℝ ↦
      (μ.real (Set.Ioi (Real.sqrt t)) * ν.real (Set.Ioi (Real.sqrt t))) /
        ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t)) atTop (𝓝 0) := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _hprob_ν : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let H : ℝ → ℝ := fun t ↦ ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t)
  let B₃ : ℝ → ℝ := fun t ↦ μ.real (Set.Ioi (Real.sqrt t)) * ν.real (Set.Ioi (Real.sqrt t))
  have hgap : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hμ.alpha_pos)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (ε * (1 - (2 : ℝ) ^ (-α))))
  have hK_pos : 0 < K := by
    by_contra hK0; rw [Nat.eq_zero_of_not_pos hK0, Nat.cast_zero] at hK
    linarith [div_pos two_pos (mul_pos hε hgap)]
  let R (t : ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
    Set.Ioi (((2 : ℝ) ^ j)⁻¹ * Real.sqrt t) ×ˢ
      Set.Ioc ((2 : ℝ) ^ j * Real.sqrt t) ((2 : ℝ) ^ (j + 1) * Real.sqrt t)
  have hR_disj (t : ℝ) : Pairwise (fun j₁ j₂ ↦ Disjoint (R t j₁) (R t j₂)) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, hy₁⟩ ⟨_, hy₂⟩
    simp only [Set.mem_Ioc] at hy₁ hy₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
    · have hmid : (2 : ℝ) ^ (j₁ + 1) * Real.sqrt t ≤ (2 : ℝ) ^ j₂ * Real.sqrt t :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two hlt) (Real.sqrt_nonneg t)
      linarith [hy₁.2, hy₂.1]
    · exact (hne rfl).elim
    · have hmid : (2 : ℝ) ^ (j₂ + 1) * Real.sqrt t ≤ (2 : ℝ) ^ j₁ * Real.sqrt t :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two hlt) (Real.sqrt_nonneg t)
      linarith [hy₁.1, hy₂.2]
  have hR_sub (t : ℝ) (ht : 0 < t) (j : ℕ) : R t j ⊆ {p : ℝ × ℝ | t < p.1 * p.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_Ioi] at hx; simp only [Set.mem_Ioc] at hy; simp only [Set.mem_ofPred_eq]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
      _ = (((2 : ℝ) ^ j)⁻¹ * Real.sqrt t) * ((2 : ℝ) ^ j * Real.sqrt t) := by
          field_simp [hpow_pos.ne']
      _ < x * y := mul_lt_mul'' hx hy.1
          (mul_nonneg (inv_nonneg.mpr hpow_pos.le) (Real.sqrt_nonneg t))
          (mul_nonneg hpow_pos.le (Real.sqrt_nonneg t))
  have hsum_lim : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range K, (μ.prod ν).real (R t j) / B₃ t)
      atTop (𝓝 ((K : ℝ) * (1 - (2 : ℝ) ^ (-α)))) := by
    clear hK hK_pos; induction K with
    | zero => simp
    | succ k ih => simpa only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul] using ih.add (map_mul_dyadic_strip_tendsto hμ hν hμ0 hν0 k)
  have hK_half : (K : ℝ) * (1 - (2 : ℝ) ^ (-α)) / 2 < (K : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
    have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos; nlinarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hsum_lim.eventually (eventually_gt_nhds hK_half)] with t ht hsum_gt
  have hsum_le : ∑ j ∈ Finset.range K, (μ.prod ν).real (R t j) ≤ H t := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hR_disj t hne)
      (fun _ _ ↦ measurableSet_Ioi.prod measurableSet_Ioc)]
    change (μ.prod ν).real (⋃ j ∈ Finset.range K, R t j) ≤
      ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t)
    rw [map_measureReal_apply continuous_mul.measurable measurableSet_Ioi]
    exact measureReal_mono (Set.iUnion₂_subset fun j _ ↦ hR_sub t ht j)
  have hB₃_pos : 0 < B₃ t :=
    mul_pos ((hμ.hasRegularlyVaryingRightTail hμ0).measureReal_Ioi_pos (Real.sqrt_pos.mpr ht))
      ((hν.hasRegularlyVaryingRightTail hν0).measureReal_Ioi_pos (Real.sqrt_pos.mpr ht))
  have hratio_ge : (K : ℝ) * (1 - (2 : ℝ) ^ (-α)) / 2 < H t / B₃ t :=
    hsum_gt.trans_le (by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hsum_le hB₃_pos.le)
  have hH_pos_t : 0 < H t := (div_pos_iff_of_pos_right hB₃_pos).mp
    (lt_trans (by positivity : (0 : ℝ) < (K : ℝ) * (1 - (2 : ℝ) ^ (-α)) / 2) hratio_ge)
  have hdiv_lt : B₃ t / H t < ε := by
    rw [show B₃ t / H t = (H t / B₃ t)⁻¹ by rw [inv_div]]
    refine lt_trans (inv_strictAnti₀ (by positivity) hratio_ge) ?_
    rw [inv_div, div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hK_pos) hgap)]
    rw [div_lt_iff₀ (mul_pos hε hgap)] at hK; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB₃_pos.le hH_pos_t.le)]; exact hdiv_lt

private lemma prod_gt_inter_pos_subset_slices (r s : ℝ) :
    {p : ℝ × ℝ | r < p.1 * p.2} ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0) ⊆
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 s ∧ r / p.2 < p.1} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 s ∧ r / p.1 < p.2} ∪ (Set.Ioi s ×ˢ Set.Ioi s) := by
  rintro ⟨x, y⟩ ⟨hxy, hx_pos, hy_pos⟩
  simp only [Set.mem_Ioi] at hx_pos hy_pos; simp only [Set.mem_ofPred_eq] at hxy
  simp only [Set.mem_union, Set.mem_Ioc, Set.mem_prod, Set.mem_Ioi]
  by_cases hy : y ≤ s
  · exact Or.inl (Or.inl ⟨⟨hy_pos, hy⟩, (div_lt_iff₀ hy_pos).mpr hxy⟩)
  · by_cases hx : x ≤ s
    · exact Or.inl (Or.inr ⟨⟨hx_pos, hx⟩, (div_lt_iff₀ hx_pos).mpr (by linarith)⟩)
    · exact Or.inr ⟨not_le.mp hx, not_le.mp hy⟩

private lemma map_mul_split_sqrt {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) {t : ℝ} (ht : 0 < t) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t) =
      (∫ y in Set.Ioc 0 (Real.sqrt t), μ.real (Set.Ioi (t / y)) ∂ν) +
        (∫ x in Set.Ioc 0 (Real.sqrt t), ν.real (Set.Ioi (t / x)) ∂μ) +
        μ.real (Set.Ioi (Real.sqrt t)) * ν.real (Set.Ioi (Real.sqrt t)) := by
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 (Real.sqrt t) ∧ t / p.2 < p.1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 (Real.sqrt t) ∧ t / p.1 < p.2}
  let S₃ : Set (ℝ × ℝ) := Set.Ioi (Real.sqrt t) ×ˢ Set.Ioi (Real.sqrt t)
  have hS₂_meas : MeasurableSet S₂ := (measurableSet_Ioc.preimage measurable_fst).inter
    (measurableSet_lt (measurable_const.div measurable_fst) measurable_snd)
  have hd₁₂ : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hy, hx⟩ ⟨hx_mem, _⟩
    have hsqrt_le : Real.sqrt t ≤ t / y := (le_div_iff₀ hy.1).mpr
      ((mul_le_mul_of_nonneg_left hy.2 (Real.sqrt_nonneg t)).trans_eq (Real.mul_self_sqrt ht.le))
    linarith [hx_mem.2, hsqrt_le.trans_lt hx]
  have hd₁₃ : Disjoint S₁ S₃ := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hy, _⟩ ⟨_, hy₃⟩; exact hy₃.not_ge hy.2
  have hd₂₃ : Disjoint S₂ S₃ := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx₃, _⟩; exact hx₃.not_ge hx.2
  have hae_pos : ({p : ℝ × ℝ | t < p.1 * p.2} : Set (ℝ × ℝ)) =ᵐ[μ.prod ν] (S₁ ∪ S₂ ∪ S₃) := by
    filter_upwards [ae_prod_pos hμ0 hν0] with ⟨x, y⟩ ⟨hx_pos, hy_pos⟩
    refine ⟨fun hxy ↦ prod_gt_inter_pos_subset_slices t (Real.sqrt t)
      ⟨hxy, hx_pos, hy_pos⟩, ?_⟩
    rintro ((⟨⟨hy0, _⟩, hx⟩ | ⟨⟨hx0, _⟩, hy⟩) | ⟨hx, hy⟩)
    · exact (div_lt_iff₀ hy0).mp hx
    · change t < x * y; rw [mul_comm x y]; exact (div_lt_iff₀ hx0).mp hy
    · exact (Real.mul_self_sqrt ht.le).symm.trans_lt
        (mul_lt_mul'' hx hy (Real.sqrt_nonneg t) (Real.sqrt_nonneg t))
  have hpre : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Set.Ioi t = {p : ℝ × ℝ | t < p.1 * p.2} := rfl
  rw [map_measureReal_apply continuous_mul.measurable measurableSet_Ioi, hpre,
    measureReal_congr hae_pos,
    measureReal_union (hd₁₃.union_left hd₂₃) (measurableSet_Ioi.prod measurableSet_Ioi),
    measureReal_union hd₁₂ hS₂_meas,
    measureReal_prod_slice_Ioc_left μ ν (Real.sqrt t) t,
    measureReal_prod_slice_Ioc_right μ ν (Real.sqrt t) t, measureReal_prod_prod]

private lemma map_mul_ge_slice_sum_of_one_le {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c t : ℝ} (hc : 1 ≤ c) (ht : 0 < t) :
    (∫ y in Set.Ioc 0 (Real.sqrt t), μ.real (Set.Ioi (c * t / y)) ∂ν) +
        (∫ x in Set.Ioc 0 (Real.sqrt t), ν.real (Set.Ioi (c * t / x)) ∂μ) ≤
      ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi (c * t)) := by
  let T₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 (Real.sqrt t) ∧ c * t / p.2 < p.1}
  let T₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 (Real.sqrt t) ∧ c * t / p.1 < p.2}
  have hT₂_meas : MeasurableSet T₂ := (measurableSet_Ioc.preimage measurable_fst).inter
    (measurableSet_lt (measurable_const.div measurable_fst) measurable_snd)
  have hd₁₂ : Disjoint T₁ T₂ := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hy, hx⟩ ⟨hx_mem, _⟩
    have hsqrt_le : Real.sqrt t ≤ c * t / y := (le_div_iff₀ hy.1).mpr
      (((mul_le_mul_of_nonneg_left hy.2 (Real.sqrt_nonneg t)).trans_eq
        (Real.mul_self_sqrt ht.le)).trans (le_mul_of_one_le_left ht.le hc))
    linarith [hx_mem.2, hsqrt_le.trans_lt hx]
  have hsub : T₁ ∪ T₂ ⊆ {p : ℝ × ℝ | c * t < p.1 * p.2} := by
    rintro ⟨x, y⟩ (⟨hy, hx⟩ | ⟨hx, hy⟩)
    · exact (div_lt_iff₀ hy.1).mp hx
    · change c * t < x * y; rw [mul_comm x y]; exact (div_lt_iff₀ hx.1).mp hy
  have hpre : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Set.Ioi (c * t) =
      {p : ℝ × ℝ | c * t < p.1 * p.2} := rfl
  rw [map_measureReal_apply continuous_mul.measurable measurableSet_Ioi, hpre,
    ← measureReal_prod_slice_Ioc_left μ ν (Real.sqrt t) (c * t),
    ← measureReal_prod_slice_Ioc_right μ ν (Real.sqrt t) (c * t),
    ← measureReal_union hd₁₂ hT₂_meas]
  exact measureReal_mono hsub

private lemma map_mul_le_slice_sum_add {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) (c t : ℝ) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi (c * t)) ≤
      (∫ y in Set.Ioc 0 (Real.sqrt t), μ.real (Set.Ioi (c * t / y)) ∂ν) +
        (∫ x in Set.Ioc 0 (Real.sqrt t), ν.real (Set.Ioi (c * t / x)) ∂μ) +
        μ.real (Set.Ioi (Real.sqrt t)) * ν.real (Set.Ioi (Real.sqrt t)) := by
  have hae_sub : ({p : ℝ × ℝ | c * t < p.1 * p.2} : Set (ℝ × ℝ)) =ᵐ[μ.prod ν]
      ({p : ℝ × ℝ | c * t < p.1 * p.2} ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0)) := by
    filter_upwards [ae_prod_pos hμ0 hν0] with ⟨x, y⟩ ⟨hx, hy⟩; simp [hx, hy]
  have hpre : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Set.Ioi (c * t) =
      {p : ℝ × ℝ | c * t < p.1 * p.2} := rfl
  rw [map_measureReal_apply continuous_mul.measurable measurableSet_Ioi, hpre,
    measureReal_congr hae_sub]
  calc (μ.prod ν).real ({p : ℝ × ℝ | c * t < p.1 * p.2} ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0))
      ≤ (μ.prod ν).real _ :=
        measureReal_mono (prod_gt_inter_pos_subset_slices (c * t) (Real.sqrt t))
    _ ≤ _ + (μ.prod ν).real (Set.Ioi (Real.sqrt t) ×ˢ Set.Ioi (Real.sqrt t)) :=
        measureReal_union_le _ _
    _ ≤ _ := by
        grw [measureReal_union_le]
        rw [measureReal_prod_slice_Ioc_left μ ν (Real.sqrt t) (c * t),
          measureReal_prod_slice_Ioc_right μ ν (Real.sqrt t) (c * t), measureReal_prod_prod]

/-- **Embrechts–Goldie product closure, common-index case (measure level)**:
if $\mu, \nu \in \mathrm{RV}(\alpha; 1, 0)$ are both supported on $(0, \infty)$, then
$(\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1} \in \mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.map_mul
    {μ ν : Measure ℝ} {α : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0) (hν : ν.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).HasRegularlyVaryingTail α 1 0 := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _hprob_ν : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let π : Measure ℝ := (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  have _hprob_π : IsProbabilityMeasure π := inferInstance
  let S_X : ℝ → ℝ := fun x ↦ μ.real (Set.Ioi x)
  let S_Y : ℝ → ℝ := fun y ↦ ν.real (Set.Ioi y)
  let H : ℝ → ℝ := fun t ↦ π.real (Set.Ioi t)
  have hSX_pos : ∀ t > 0, 0 < S_X t :=
    fun t ht ↦ (hμ.hasRegularlyVaryingRightTail hμ0).measureReal_Ioi_pos ht
  have hSY_pos : ∀ t > 0, 0 < S_Y t :=
    fun t ht ↦ (hν.hasRegularlyVaryingRightTail hν0).measureReal_Ioi_pos ht
  have hH_pos : ∀ t > 0, 0 < H t := fun t ht ↦ by
    have hprod_pos : 0 < S_X (Real.sqrt t) * S_Y (Real.sqrt t) :=
      mul_pos (hSX_pos _ (Real.sqrt_pos.mpr ht)) (hSY_pos _ (Real.sqrt_pos.mpr ht))
    have hnonneg : 0 ≤ (∫ y in Set.Ioc 0 (Real.sqrt t), S_X (t / y) ∂ν) +
        ∫ x in Set.Ioc 0 (Real.sqrt t), S_Y (t / x) ∂μ :=
      add_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg)
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg)
    change 0 < ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi t)
    rw [map_mul_split_sqrt hμ0 hν0 ht]; linarith
  let B₃ : ℝ → ℝ := fun t ↦ S_X (Real.sqrt t) * S_Y (Real.sqrt t)
  have hB₃_o : Tendsto (fun t : ℝ ↦ B₃ t / H t) atTop (𝓝 0) :=
    map_mul_sqrt_prod_o hμ hν hμ0 hν0
  have hrv : Asymptotics.IsRegularlyVarying H (-α) := by
    refine isRegularlyVarying_of_tendsto_div_gt_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ hH_pos _ ht) fun c hc ↦ ?_
    rw [Metric.tendsto_nhds]; intro η hη; let ε : ℝ := η / 2
    obtain ⟨M₁, _, hSX_band⟩ := eventually_rpow_band_of_isRegularlyVarying
      (hμ.isRegularlyVarying_Ioi zero_lt_one) hSX_pos (zero_lt_one.trans hc) (half_pos hη)
    obtain ⟨M₂, _, hSY_band⟩ := eventually_rpow_band_of_isRegularlyVarying
      (hν.isRegularlyVarying_Ioi zero_lt_one) hSY_pos (zero_lt_one.trans hc) (half_pos hη)
    have h1_lim : Tendsto (fun t : ℝ ↦ 1 - B₃ t / H t) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hB₃_o
    have h_up_lim : Tendsto (fun t : ℝ ↦ (c ^ (-α) + ε) * (1 - B₃ t / H t) + B₃ t / H t)
        atTop (𝓝 (c ^ (-α) + ε)) := by
      simpa only [mul_one, add_zero] using (tendsto_const_nhds.mul h1_lim).add hB₃_o
    have h_lo_lim : Tendsto (fun t : ℝ ↦ (c ^ (-α) - ε) * (1 - B₃ t / H t))
        atTop (𝓝 (c ^ (-α) - ε)) := by
      simpa only [mul_one] using tendsto_const_nhds.mul h1_lim
    filter_upwards [eventually_ge_atTop (max 1 (max M₁ M₂ ^ 2)),
      h_up_lim.eventually (eventually_lt_nhds (show c ^ (-α) + ε < c ^ (-α) + η by
        dsimp only [ε]; linarith)),
      h_lo_lim.eventually (eventually_gt_nhds (show c ^ (-α) - η < c ^ (-α) - ε by
        dsimp only [ε]; linarith))] with t ht h_up h_lo
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have hsqrt_M : max M₁ M₂ ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ht)
    have hge_sqrt {M' : ℝ} (hM' : M' ≤ Real.sqrt t) (ρ : Measure ℝ) :
        ∀ᵐ z ∂(ρ.restrict (Set.Ioc 0 (Real.sqrt t))), M' ≤ t / z :=
      (ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦ hM'.trans ((le_div_iff₀ hz.1).mpr
        ((mul_le_mul_of_nonneg_left hz.2 (Real.sqrt_nonneg t)).trans_eq
          (Real.mul_self_sqrt ht_pos.le)))
    have hA₁_band := slice_band μ ν (hge_sqrt ((le_max_left M₁ M₂).trans hsqrt_M) ν) hSX_band
    have hA₂_band := slice_band ν μ (hge_sqrt ((le_max_right M₁ M₂).trans hsqrt_M) μ) hSY_band
    have hsum : (∫ y in Set.Ioc 0 (Real.sqrt t), S_X (t / y) ∂ν) +
        (∫ x in Set.Ioc 0 (Real.sqrt t), S_Y (t / x) ∂μ) = H t - B₃ t := by
      change _ = π.real (Set.Ioi t) - _; rw [map_mul_split_sqrt hμ0 hν0 ht_pos]; ring
    have hH_pos_t : 0 < H t := hH_pos t ht_pos
    have hdiv_lo : (c ^ (-α) - ε) * (1 - B₃ t / H t) ≤ H (c * t) / H t := by
      have h1 : (c ^ (-α) - ε) * (H t - B₃ t) ≤ H (c * t) := by
        rw [← hsum, mul_add]; dsimp only [S_X, S_Y, ε]
        linarith [hA₁_band.1, hA₂_band.1,
          map_mul_ge_slice_sum_of_one_le (μ := μ) (ν := ν) hc.le ht_pos]
      calc (c ^ (-α) - ε) * (1 - B₃ t / H t)
          = (c ^ (-α) - ε) * (H t - B₃ t) / H t := by field_simp [hH_pos_t.ne']
        _ ≤ H (c * t) / H t := div_le_div_of_nonneg_right h1 hH_pos_t.le
    have hdiv_hi : H (c * t) / H t ≤ (c ^ (-α) + ε) * (1 - B₃ t / H t) + B₃ t / H t := by
      have h1 : H (c * t) ≤ (c ^ (-α) + ε) * (H t - B₃ t) + B₃ t := by
        rw [← hsum, mul_add]; dsimp only [S_X, S_Y, ε]
        linarith [hA₁_band.2, hA₂_band.2,
          map_mul_le_slice_sum_add (μ := μ) (ν := ν) hμ0 hν0 c t]
      calc H (c * t) / H t
          ≤ ((c ^ (-α) + ε) * (H t - B₃ t) + B₃ t) / H t :=
            div_le_div_of_nonneg_right h1 hH_pos_t.le
        _ = (c ^ (-α) + ε) * (1 - B₃ t / H t) + B₃ t / H t := by field_simp [hH_pos_t.ne']
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact hasRegularlyVaryingTail_one_zero_of_isRegularlyVarying_Ioi hμ.alpha_pos
    (map_mul_measure_Iic_zero hμ0 hν0) hrv

/-! ### 3. Breiman's Lemma -/

private lemma breiman_potter_bound {S : ℝ → ℝ} {α ε δ A T x y : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hδ : 0 < δ) (hδα : δ < α) (hδε : δ < ε)
    (hx : T ≤ x) (hy : 0 < y) (hy_le : y ≤ x / T)
    (hpotter : ∀ x ≥ T, ∀ u ≥ T,
      S u / S x ≤ A * (u / x) ^ (-α) * max ((u / x) ^ δ) ((u / x) ^ (-δ))) :
    S (x / y) / S x ≤ A * (1 + y ^ (α + ε)) := by
  have hx_pos : 0 < x := hT.trans_le hx
  have hxy_ge : T ≤ x / y :=
    (le_div_iff₀ hy).mpr (by rw [mul_comm]; exact (le_div_iff₀ hT).mp hy_le)
  have hpot := hpotter x hx (x / y) hxy_ge
  rw [show (x / y) / x = y⁻¹ by field_simp [hx_pos.ne', hy.ne'],
    Real.inv_rpow hy.le (-α), Real.rpow_neg hy.le, inv_inv,
    Real.inv_rpow hy.le δ, Real.inv_rpow hy.le (-δ), Real.rpow_neg hy.le, inv_inv,
    ← Real.rpow_neg hy.le, max_comm] at hpot
  have hmax_le : y ^ α * max (y ^ δ) (y ^ (-δ)) ≤ 1 + y ^ (α + ε) := by
    have hy_pow_nn : 0 ≤ y ^ (α + ε) := Real.rpow_nonneg hy.le (α + ε)
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hy.le α)]
    rcases le_or_gt y 1 with hy1 | hy1
    · have hmax : max (y ^ α * y ^ δ) (y ^ α * y ^ (-δ)) ≤ 1 := max_le
        (by rw [← Real.rpow_add hy]; exact Real.rpow_le_one hy.le hy1 (by linarith))
        (by rw [← Real.rpow_add hy]; exact Real.rpow_le_one hy.le hy1 (by linarith))
      linarith
    · have hmax : max (y ^ α * y ^ δ) (y ^ α * y ^ (-δ)) ≤ y ^ (α + ε) := max_le
        (by rw [← Real.rpow_add hy]; exact Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith))
        (by rw [← Real.rpow_add hy]; exact Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith))
      linarith
  calc S (x / y) / S x ≤ A * y ^ α * max (y ^ δ) (y ^ (-δ)) := hpot
    _ = A * (y ^ α * max (y ^ δ) (y ^ (-δ))) := by ring
    _ ≤ A * (1 + y ^ (α + ε)) := mul_le_mul_of_nonneg_left hmax_le hA.le

private lemma breiman_tail_tendsto_zero {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α ε T : ℝ} (hμ : μ.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0)
    (hε : 0 < ε) (hT : 0 < T) (hν_int : Integrable (fun y : ℝ ↦ y ^ (α + ε)) ν) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioi (x / T), μ.real (Set.Ioi (x / y)) / μ.real (Set.Ioi x) ∂ν)
      atTop (𝓝 0) := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let S : ℝ → ℝ := fun u ↦ μ.real (Set.Ioi u)
  have hα : 0 < α := hμ.alpha_pos
  have hS_rv : Asymptotics.IsRegularlyVarying S (-α) := hμ.isRegularlyVarying_Ioi zero_lt_one
  have hS_pos : ∀ u > 0, 0 < S u :=
    fun u hu ↦ (hμ.hasRegularlyVaryingRightTail hμ0).measureReal_Ioi_pos hu
  let L : ℝ → ℝ := fun x ↦ x ^ α * S x
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [neg_neg] using Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      hS_rv
  have hL_meas : Measurable L := (measurable_id.pow_const α).mul (measurable_measureReal_Ioi μ)
  have h_const_lim : Tendsto (fun x : ℝ ↦
      (∫ y, y ^ (α + ε) ∂ν) * T ^ (α + ε) * (x ^ (-ε) * (L x)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (hL.inv.tendsto_rpow_neg_mul_nhds_zero hL_meas.inv hε)
  refine squeeze_zero' ?_ ?_ h_const_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      div_nonneg measureReal_nonneg (hS_pos x hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hSx_pos : 0 < S x := hS_pos x hx
    have hxT_pos : 0 < x / T := div_pos hx hT
    have h_int_le : ∫ y in Set.Ioi (x / T), S (x / y) / S x ∂ν ≤
        ν.real (Set.Ioi (x / T)) / S x := by
      have hle : ∫ y in Set.Ioi (x / T), S (x / y) / S x ∂ν ≤
          ∫ _ in Set.Ioi (x / T), (S x)⁻¹ ∂ν := setIntegral_mono_on
        (((integrable_measureReal_Ioi_div μ ν x).div_const (S x)).integrableOn)
        (integrableOn_const (hs := measure_ne_top ν _)) measurableSet_Ioi fun y _ ↦ by
          rw [← one_div]
          exact div_le_div_of_nonneg_right
            (show S (x / y) ≤ 1 from probReal_univ (μ := μ) ▸ measureReal_mono (Set.subset_univ _))
            hSx_pos.le
      rwa [setIntegral_const, smul_eq_mul, ← div_eq_mul_inv] at hle
    have hmarkov : (x / T) ^ (α + ε) * ν.real (Set.Ioi (x / T)) ≤ ∫ y, y ^ (α + ε) ∂ν := by
      have h_pow_nn : 0 ≤ᵐ[ν] fun y : ℝ ↦ y ^ (α + ε) :=
        (ae_pos_of_measure_Iic_zero hν0).mono fun y hy ↦ Real.rpow_nonneg hy.le _
      have h_sub : Set.Ioi (x / T) ⊆ {y : ℝ | (x / T) ^ (α + ε) ≤ y ^ (α + ε)} :=
        fun y hy ↦ Real.rpow_le_rpow hxT_pos.le (Set.mem_Ioi.mp hy).le (by linarith)
      exact (mul_le_mul_of_nonneg_left (measureReal_mono h_sub)
        (Real.rpow_nonneg hxT_pos.le _)).trans
        (mul_meas_ge_le_integral_of_nonneg h_pow_nn hν_int ((x / T) ^ (α + ε)))
    have h_id : (∫ y, y ^ (α + ε) ∂ν) / ((x / T) ^ (α + ε) * S x) =
        (∫ y, y ^ (α + ε) ∂ν) * T ^ (α + ε) * (x ^ (-ε) * (L x)⁻¹) := by
      dsimp only [L]; rw [Real.div_rpow hx.le hT.le, Real.rpow_add hx, Real.rpow_neg hx.le]
      field_simp [(Real.rpow_pos_of_pos hx α).ne', (Real.rpow_pos_of_pos hx ε).ne',
        (Real.rpow_pos_of_pos hT (α + ε)).ne', hSx_pos.ne']
    calc ∫ y in Set.Ioi (x / T), S (x / y) / S x ∂ν ≤ ν.real (Set.Ioi (x / T)) / S x := h_int_le
      _ ≤ ((∫ y, y ^ (α + ε) ∂ν) / (x / T) ^ (α + ε)) / S x := div_le_div_of_nonneg_right
          ((le_div_iff₀' (Real.rpow_pos_of_pos hxT_pos (α + ε))).mpr hmarkov) hSx_pos.le
      _ = (∫ y, y ^ (α + ε) ∂ν) / ((x / T) ^ (α + ε) * S x) := div_div _ _ _
      _ = (∫ y, y ^ (α + ε) ∂ν) * T ^ (α + ε) * (x ^ (-ε) * (L x)⁻¹) := h_id

/-- **Breiman's lemma (measure level)**: if $\mu \in \mathrm{RV}(\alpha; 1, 0)$ is supported on
$(0, \infty)$ and $\nu$ is a probability measure supported on $(0, \infty)$ with finite moment
$\int y^{\alpha + \varepsilon}\,d\nu(y) < \infty$ for some $\varepsilon > 0$, then
$((\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1})((x, \infty)) / \mu((x, \infty)) \to
\int y^\alpha\,d\nu(y)$ as $x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_map_mul_Ioi_div_Ioi
    {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {α ε : ℝ}
    (hμ : μ.HasRegularlyVaryingTail α 1 0)
    (hμ0 : μ (Set.Iic 0) = 0) (hν0 : ν (Set.Iic 0) = 0)
    (hε : 0 < ε) (hν_int : Integrable (fun y : ℝ ↦ y ^ (α + ε)) ν) :
    Tendsto (fun x : ℝ ↦
      ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi x) / μ.real (Set.Ioi x))
      atTop (𝓝 (∫ y : ℝ, y ^ α ∂ν)) := by
  have _hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let S : ℝ → ℝ := fun u ↦ μ.real (Set.Ioi u)
  have hS_rv : Asymptotics.IsRegularlyVarying S (-α) := hμ.isRegularlyVarying_Ioi zero_lt_one
  have hS_meas : Measurable S := measurable_measureReal_Ioi μ
  let δ : ℝ := min α ε / 2
  have hδ : 0 < δ := half_pos (lt_min hμ.alpha_pos hε)
  have hδα : δ < α := by
    have hle := div_le_div_of_nonneg_right (min_le_left α ε) zero_le_two
    dsimp only [δ] at *; linarith [hμ.alpha_pos]
  have hδε : δ < ε := by
    have hle := div_le_div_of_nonneg_right (min_le_right α ε) zero_le_two
    dsimp only [δ] at *; linarith
  obtain ⟨A, hA, T, hT, hS_Tpos, hpotter⟩ := hS_rv.hasPotterBound hS_meas δ hδ
  let F : ℝ → ℝ → ℝ := fun x y ↦ (Set.Iic (x / T)).indicator (fun y ↦ S (x / y) / S x) y
  let bound : ℝ → ℝ := fun y ↦ A * (1 + y ^ (α + ε))
  have hF_meas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) ν :=
    Eventually.of_forall fun x ↦
      (((hS_meas.comp (measurable_const.div measurable_id)).div_const (S x)).indicator
        measurableSet_Iic).aestronglyMeasurable
  have h_bound : ∀ᶠ x in atTop, ∀ᵐ y ∂ν, ‖F x y‖ ≤ bound y := by
    filter_upwards [eventually_ge_atTop T] with x hx
    have hSx_pos : 0 < S x := hS_Tpos x hx
    filter_upwards [ae_pos_of_measure_Iic_zero hν0] with y hy
    have hy_pow_nn : 0 ≤ y ^ (α + ε) := Real.rpow_nonneg hy.le (α + ε)
    by_cases hy_mem : y ∈ Set.Iic (x / T)
    · dsimp only [F, bound]
      rw [Set.indicator_of_mem hy_mem,
        Real.norm_of_nonneg (div_nonneg measureReal_nonneg hSx_pos.le)]
      exact breiman_potter_bound hA hT hδ hδα hδε hx hy (Set.mem_Iic.mp hy_mem) hpotter
    · dsimp only [F, bound]
      rw [Set.indicator_of_notMem hy_mem, norm_zero]
      exact mul_nonneg hA.le (by linarith)
  have h_lim : ∀ᵐ y ∂ν, Tendsto (fun x : ℝ ↦ F x y) atTop (𝓝 (y ^ α)) := by
    filter_upwards [ae_pos_of_measure_Iic_zero hν0] with y hy
    have hdiv := hS_rv.tendsto_div (inv_pos.mpr hy)
    rw [Real.inv_rpow hy.le (-α), Real.rpow_neg hy.le, inv_inv] at hdiv
    refine hdiv.congr' ((eventually_ge_atTop (T * y)).mono fun x hx ↦ ?_)
    have hy_mem : y ∈ Set.Iic (x / T) := Set.mem_Iic.mpr ((le_div_iff₀ hT).mpr (by linarith))
    dsimp only [F]; rw [Set.indicator_of_mem hy_mem, show y⁻¹ * x = x / y by ring]
  have hI₁_lim : Tendsto (fun x : ℝ ↦ ∫ y in Set.Iic (x / T), μ.real (Set.Ioi (x / y)) / S x ∂ν)
      atTop (𝓝 (∫ y : ℝ, y ^ α ∂ν)) :=
    (tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
      (((integrable_const (1 : ℝ)).add hν_int).const_mul A) h_lim).congr
      fun x ↦ integral_indicator measurableSet_Iic
  have h_sum_lim := hI₁_lim.add (breiman_tail_tendsto_zero hμ hμ0 hν0 hε hT hν_int)
  rw [add_zero] at h_sum_lim
  refine h_sum_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
  dsimp only [S]
  rw [map_mul_measureReal_Ioi_eq_integral μ ν hν0 x, ← integral_div]
  have hcomp := integral_add_compl (s := Set.Iic (x / T)) measurableSet_Iic
    ((integrable_measureReal_Ioi_div μ ν x).div_const (μ.real (Set.Ioi x)))
  rw [compl_Iic] at hcomp; exact hcomp

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 4. Random-Variable Product Closure and Breiman's Lemma under Independence -/

private lemma map_Iic_zero_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    (P.map X) (Set.Iic 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iic,
    show X ⁻¹' Set.Iic 0 = {ω : Ω | ¬ 0 < X ω} by ext ω; simp, ← ae_iff]
  exact hpos

private lemma map_mul_eq_prod_map_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    P.map (X * Y) = ((P.map X).prod (P.map Y)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hXY.map_prod_eq_prod_map_map hX hY
  have hcomp : (X * Y) = (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hcomp, ← continuous_mul.measurable.aemeasurable.map_map_of_aemeasurable (hX.prodMk hY), hprod]

/-- **Embrechts–Goldie product closure, tail-dominated case (random variables)**:
if $X, Y$ are independent a.s. positive random variables with $Y$ a.e. measurable,
$X \in \mathrm{RV}(\alpha; 1, 0)$, and $\mathbb{P}(Y > x) / \mathbb{P}(X > x) \to 0$ as
$x \to +\infty$, then $X Y \in \mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.mul_of_tendsto_div_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {α : ℝ}
    (hX : HasRegularlyVaryingTail X P α 1 0) (hXY : IndepFun X Y P)
    (hY_meas : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (htail : Tendsto (fun x : ℝ ↦ P.real {ω | x < Y ω} / P.real {ω | x < X ω}) atTop (𝓝 0)) :
    HasRegularlyVaryingTail (X * Y) P α 1 0 := by
  have _hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _hY_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas).mpr inferInstance
  have hX_map := (hasRegularlyVaryingTail_iff.mp hX).2
  have htail' : Tendsto (fun x : ℝ ↦ (P.map Y).real (Set.Ioi x) / (P.map X).real (Set.Ioi x))
      atTop (𝓝 0) :=
    htail.congr fun x ↦ by rw [map_measureReal_Ioi hX.aemeasurable x, map_measureReal_Ioi hY_meas x]
  refine hasRegularlyVaryingTail_iff.mpr ⟨hX.aemeasurable.mul hY_meas, ?_⟩
  rw [map_mul_eq_prod_map_of_indepFun hXY hX.aemeasurable hY_meas]
  exact hX_map.map_mul_of_tendsto_div_eq_zero
    (map_Iic_zero_of_ae_pos hX.aemeasurable hX_pos)
    (map_Iic_zero_of_ae_pos hY_meas hY_pos) htail'

/-- **Embrechts–Goldie product closure, heavier-index corollary (random variables)**:
if $X, Y$ are independent a.s. positive random variables with $X \in \mathrm{RV}(\alpha; 1, 0)$
and $Y \in \mathrm{RV}(\beta; 1, 0)$ with $\alpha < \beta$, then
$X Y \in \mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.mul_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {α β : ℝ}
    (hX : HasRegularlyVaryingTail X P α 1 0) (hY : HasRegularlyVaryingTail Y P β 1 0)
    (hXY : IndepFun X Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) (hαβ : α < β) :
    HasRegularlyVaryingTail (X * Y) P α 1 0 := by
  have _hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine hasRegularlyVaryingTail_iff.mpr ⟨hX.aemeasurable.mul hY.aemeasurable, ?_⟩
  rw [map_mul_eq_prod_map_of_indepFun hXY hX.aemeasurable hY.aemeasurable]
  exact (hasRegularlyVaryingTail_iff.mp hX).2.map_mul_of_lt
    (hasRegularlyVaryingTail_iff.mp hY).2
    (map_Iic_zero_of_ae_pos hX.aemeasurable hX_pos)
    (map_Iic_zero_of_ae_pos hY.aemeasurable hY_pos) hαβ

/-- **Embrechts–Goldie product closure, common-index case (random variables)**:
if $X, Y$ are independent a.s. positive random variables with $X, Y \in \mathrm{RV}(\alpha; 1, 0)$,
then $X Y \in \mathrm{RV}(\alpha; 1, 0)$. -/
theorem HasRegularlyVaryingTail.mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {α : ℝ}
    (hX : HasRegularlyVaryingTail X P α 1 0) (hY : HasRegularlyVaryingTail Y P α 1 0)
    (hXY : IndepFun X Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) :
    HasRegularlyVaryingTail (X * Y) P α 1 0 := by
  have _hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine hasRegularlyVaryingTail_iff.mpr ⟨hX.aemeasurable.mul hY.aemeasurable, ?_⟩
  rw [map_mul_eq_prod_map_of_indepFun hXY hX.aemeasurable hY.aemeasurable]
  exact (hasRegularlyVaryingTail_iff.mp hX).2.map_mul
    (hasRegularlyVaryingTail_iff.mp hY).2
    (map_Iic_zero_of_ae_pos hX.aemeasurable hX_pos)
    (map_Iic_zero_of_ae_pos hY.aemeasurable hY_pos)

/-- **Breiman's lemma (random variables)**:
if $X, Y$ are independent a.s. positive random variables with $Y$ a.e. measurable,
$X \in \mathrm{RV}(\alpha; 1, 0)$, and $\mathbb{E}[Y^{\alpha + \varepsilon}] < \infty$ for some
$\varepsilon > 0$, then $\mathbb{P}(X Y > x) / \mathbb{P}(X > x) \to \mathbb{E}[Y^\alpha]$ as
$x \to +\infty$. -/
theorem HasRegularlyVaryingTail.tendsto_measureReal_mul_gt_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {α ε : ℝ}
    (hX : HasRegularlyVaryingTail X P α 1 0) (hXY : IndepFun X Y P)
    (hY_meas : AEMeasurable Y P)
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hε : 0 < ε) (hY_int : Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < X ω * Y ω} / P.real {ω | x < X ω})
      atTop (𝓝 (∫ ω, (Y ω) ^ α ∂P)) := by
  have _hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _hY_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas).mpr inferInstance
  have hX_map := (hasRegularlyVaryingTail_iff.mp hX).2
  have hν_int : Integrable (fun y : ℝ ↦ y ^ (α + ε)) (P.map Y) :=
    (integrable_map_measure (measurable_id.pow_const (α + ε)).aestronglyMeasurable
      hY_meas).mpr hY_int
  have h_map := hX_map.tendsto_map_mul_Ioi_div_Ioi
    (map_Iic_zero_of_ae_pos hX.aemeasurable hX_pos)
    (map_Iic_zero_of_ae_pos hY_meas hY_pos) hε hν_int
  have hint_eq : ∫ y : ℝ, y ^ α ∂(P.map Y) = ∫ ω, (Y ω) ^ α ∂P :=
    integral_map hY_meas (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y ^ α) (P.map Y))
  rw [hint_eq] at h_map
  refine h_map.congr fun x ↦ ?_
  rw [← map_mul_eq_prod_map_of_indepFun hXY hX.aemeasurable hY_meas,
    map_measureReal_Ioi (hX.aemeasurable.mul hY_meas) x, map_measureReal_Ioi hX.aemeasurable x]
  rfl

end ProbabilityTheory
