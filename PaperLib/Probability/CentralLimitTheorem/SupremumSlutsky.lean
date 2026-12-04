module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Compact-Set Uniform Convergence in Probability and Supremum Slutsky Transfer

This module develops compact-domain uniform convergence in outer measure / probability and
varying-space Slutsky convergence in distribution for compact suprema:

1. **Compact-Set Uniform Convergence in Probability**:
   finite `δ`-net subcovers (`IsCompact.finite_cover_balls`) combined with uniform continuity on
   compact sets (`IsCompact.uniformContinuousOn_of_continuous`) yield pointwise boundedness above
   (`MeasureTheory.bddAbove_image_abs_sub_of_lipschitzOn`) and uniform convergence in outer
   measure / probability `P i {ω | ε < sSup ((fun x ↦ |F i x ω - g x|) '' s)} → 0` (handling
   `s = ∅`) from pointwise convergence in probability and stochastic Lipschitz control.
2. **Parametric Compact-Supremum Continuity and Supremum Slutsky Transfer**:
   joint continuity of `f : E_V → E → ℝ` and continuity of `g` on nonempty compact `s` ensure
   continuity of `v ↦ sSup ((fun x ↦ f v x + g x) '' s)`
   (`MeasureTheory.continuous_sSup_add_of_isCompact`), allowing `TendstoInDistribution`
   of `V i → V₀` to transfer to
   `sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s) → sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)` in
   distribution under uniform convergence of `M_op` to `g` on `s`.
3. **Unmarked Standard-Axiom Witness**:
   a non-vacuous Gaussian witness on `s = Set.Icc (0 : ℝ) 1` exercising both compact-set uniform
   convergence in probability and varying-space supremum Slutsky transfer.

## Main declarations

* `MeasureTheory.bddAbove_image_abs_sub_of_lipschitzOn`,
  `MeasureTheory.bddAbove_image_abs_sub_of_bdd`: `BddAbove` criteria on compact sets via finite
  `δ`-nets and uniform continuity.
* `MeasureTheory.tendsto_measure_exists_abs_sub_gt_of_eventually_lipschitzOn`,
  `MeasureTheory.tendsto_measure_sSup_abs_sub_gt_of_eventually_lipschitzOn`,
  `MeasureTheory.tendsto_measure_sSup_abs_sub_gt_of_lipschitzOn`,
  `MeasureTheory.tendsto_measureReal_sSup_abs_sub_gt_of_lipschitzOn`: compact-set uniform
  convergence in outer measure and probability.
* `MeasureTheory.continuous_sSup_add_of_isCompact`,
  `MeasureTheory.TendstoInDistribution.sSup_add_of_tendsto_measure_exists`,
  `MeasureTheory.TendstoInDistribution.sSup_add_of_tendsto_measure_sSup`,
  `MeasureTheory.TendstoInDistribution.sSup_add_of_lipschitzOn`: parametric compact-supremum
  continuity and varying-space supremum Slutsky transfer.
* `ProbabilityTheory.exists_compact_uniform_prob_and_slutsky_witness`: Gaussian compact-interval
  uniform convergence and supremum Slutsky witness.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma tendsto_measure_zero_iff_real {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {l : Filter ι} {E : (i : ι) → Set (Ω i)} :
    Tendsto (fun i ↦ P i (E i)) l (𝓝 0) ↔ Tendsto (fun i ↦ (P i).real (E i)) l (𝓝 0) where
  mp h := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  mpr h :=
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h :
      Tendsto (fun i ↦ ENNReal.ofReal ((P i).real (E i))) l (𝓝 0)).congr
        fun _ ↦ MeasureTheory.ofReal_measureReal

private lemma tendstoInDistribution_real_of_tendsto_measure_dist_ge {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hdist : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z P P' := by
  have hX : ∀ i, AEMeasurable (X i) (P i) := hXZ.forall_aemeasurable
  refine ⟨hY, hXZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  rcases eq_zero_or_pos L with rfl | hL
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
      ⟨F 0, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x 0)⟩
    simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
    have hXZ_int : Tendsto (fun i ↦ ∫ x, F x ∂((P i).map (X i))) l
        (𝓝 (∫ x, F x ∂(P'.map Z))) := by
      simpa only [ProbabilityMeasure.coe_mk] using
        (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := ε / (2 * (L : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have h_le (i : ι) :
        |∫ x, F x ∂((P i).map (Y i)) - ∫ x, F x ∂(P'.map Z)| ≤
          ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
            |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)| := by
      refine (abs_sub_le (∫ x, F x ∂((P i).map (Y i))) (∫ x, F x ∂((P i).map (X i)))
        (∫ x, F x ∂(P'.map Z))).trans (add_le_add ?_ le_rfl)
      have h_int {W : Ω i → ℝ} (hW : AEMeasurable W (P i)) :
          Integrable (fun ω ↦ F (W ω)) (P i) :=
        Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
          (‖F 0‖ + M) (ae_of_all _ fun ω ↦ by
            simp only [Real.norm_eq_abs]
            linarith [Real.dist_eq (F (W ω)) (F 0) ▸ hF_bdd (W ω) 0,
              abs_sub_abs_le_abs_sub (F (W ω)) (F 0)])
      have h_int_diff : Integrable (fun ω ↦ |F (Y i ω) - F (X i ω)|) (P i) :=
        ((h_int (hY i)).sub (h_int (hX i))).norm
      have hS_meas : NullMeasurableSet {ω | dist (Y i ω) (X i ω) < δ} (P i) :=
        nullMeasurableSet_lt
          (continuous_dist.measurable.comp_aemeasurable ((hY i).prodMk (hX i)))
          aemeasurable_const
      rw [integral_map (hY i) hF_cont.aestronglyMeasurable,
        integral_map (hX i) hF_cont.aestronglyMeasurable,
        ← integral_sub (h_int (hY i)) (h_int (hX i)), ← Real.norm_eq_abs]
      calc ‖∫ ω, F (Y i ω) - F (X i ω) ∂(P i)‖
          ≤ ∫ ω, |F (Y i ω) - F (X i ω)| ∂(P i) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ F (Y i ω) - F (X i ω))
        _ = (∫ ω in {ω | dist (Y i ω) (X i ω) < δ}, |F (Y i ω) - F (X i ω)| ∂(P i)) +
              ∫ ω in {ω | δ ≤ dist (Y i ω) (X i ω)}, |F (Y i ω) - F (X i ω)| ∂(P i) := by
            rw [show {ω | δ ≤ dist (Y i ω) (X i ω)} = {ω | dist (Y i ω) (X i ω) < δ}ᶜ by
              ext ω; simp [not_lt]]
            exact (integral_add_compl₀ hS_meas h_int_diff).symm
        _ ≤ (∫ _ in {ω | dist (Y i ω) (X i ω) < δ}, (ε / 2) ∂(P i)) +
              ∫ _ in {ω | δ ≤ dist (Y i ω) (X i ω)}, M ∂(P i) :=
            add_le_add
              (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas fun ω hω ↦
                (Real.dist_eq (F (Y i ω)) (F (X i ω)) ▸ hF_lip.dist_le_mul (Y i ω) (X i ω)).trans
                  ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                    (by dsimp [δ]; field_simp [hL_pos.ne'])))
              (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
                simpa only [Real.dist_eq] using hF_bdd (Y i ω) (X i ω))
        _ = (ε / 2) * (P i).real {ω | dist (Y i ω) (X i ω) < δ} +
              M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
            simp only [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
            gcongr; exact mul_le_of_le_one_right (by positivity) measureReal_le_one
    have hM_nonneg : 0 ≤ M := by
      have h0 := hF_bdd 0 0; rwa [dist_self] at h0
    have hdist_real : Tendsto (fun i ↦ (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)}) l (𝓝 0) :=
      tendsto_measure_zero_iff_real.mp (hdist δ hδ_pos)
    have h_rhs : Tendsto (fun i ↦
        ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
          |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)|) l (𝓝 (ε / 2)) := by
      have hXZ_zero : Tendsto (fun i ↦
          |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)|) l (𝓝 0) := by
        simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hXZ_int
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.add (hdist_real.const_mul M)).add hXZ_zero
    filter_upwards [h_rhs.eventually (gt_mem_nhds (by linarith : ε / 2 < ε))] with i hi
    exact (h_le i).trans_lt hi

namespace MeasureTheory

/-! ### 1. Compact-Set Uniform Convergence in Probability -/

section CompactUniformProb

private lemma le_fold_max_zero {ι : Type*} {t : Finset ι} {f : ι → ℝ} {c : ι} (hc : c ∈ t) :
    f c ≤ t.fold max (0 : ℝ) f := by
  classical
  induction t using Finset.induction with
  | empty => simp at hc
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hct ↦ (ih hct).trans (le_max_right _ _)

/-- **Compact boundedness from Lipschitzness and continuity**: on a compact subset `s` of a
pseudometric space, if `f` is `C`-Lipschitz on `s` and `g` is continuous on `s`, then
`(fun x ↦ |f x - g x|) '' s` is bounded above (proved via a finite `δ`-net subcover and uniform
continuity of `g` on `s`). -/
theorem bddAbove_image_abs_sub_of_lipschitzOn {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : IsCompact s) {f g : E → ℝ} (hg : ContinuousOn g s)
    {C : ℝ} (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * dist x y) :
    BddAbove ((fun x ↦ |f x - g x|) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | _
  · simp
  · obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hs.uniformContinuousOn_of_continuous hg) 1 zero_lt_one
    let δ : ℝ := min δ₁ 1
    have hδ : 0 < δ := lt_min hδ₁ zero_lt_one
    obtain ⟨t, hts, ht_fin, ht_cov⟩ := hs.finite_cover_balls hδ
    let T : Finset E := ht_fin.toFinset
    let B : ℝ := T.fold max (0 : ℝ) fun c ↦ |f c - g c|
    refine ⟨max C 0 * δ + B + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    have hcT : c ∈ T := ht_fin.mem_toFinset.mpr hct
    have hcs : c ∈ s := hts hct
    have hdist_xc : dist x c < δ := by simpa [Metric.mem_ball] using hxc
    have h1 : |f x - f c| ≤ max C 0 * δ := by
      refine (hf x hx c hcs).trans ?_
      exact mul_le_mul (le_max_left C 0) hdist_xc.le dist_nonneg (le_max_right C 0)
    have h2 : |f c - g c| ≤ B := le_fold_max_zero (f := fun y ↦ |f y - g y|) hcT
    have h3 : |g c - g x| ≤ 1 := by
      have hdist_cx : dist c x < δ₁ := (dist_comm c x).symm ▸ hdist_xc.trans_le (min_le_left δ₁ 1)
      simpa only [Real.dist_eq] using (huc c hcs x hx hdist_cx).le
    have htri : |f x - g x| ≤ |f x - f c| + |f c - g c| + |g c - g x| := by
      rw [show f x - g x = (f x - f c) + (f c - g c) + (g c - g x) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith

/-- If `g` is continuous on a compact set `s` and `M` is bounded both above and below on `s`, then
`(fun x ↦ |M x - g x|) '' s` is bounded above. -/
theorem bddAbove_image_abs_sub_of_bdd {E : Type*} [TopologicalSpace E]
    {s : Set E} (hs : IsCompact s) {M g : E → ℝ} (hg : ContinuousOn g s)
    (hup : BddAbove (M '' s)) (hlo : BddBelow (M '' s)) :
    BddAbove ((fun x ↦ |M x - g x|) '' s) := by
  obtain ⟨A, hA⟩ := hup
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨B, hB⟩ := hs.bddAbove_image (continuous_abs.comp_continuousOn hg)
  refine ⟨max |a| |A| + B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hMx : |M x| ≤ max |a| |A| :=
    abs_le_max_abs_abs (ha (mem_image_of_mem M hx)) (hA (mem_image_of_mem M hx))
  have hgx : |g x| ≤ B := hB (mem_image_of_mem (fun y ↦ |g y|) hx)
  exact (abs_sub _ _).trans (add_le_add hMx hgx)

private lemma exists_finset_net_bound_of_compact {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : IsCompact s) {g : E → ℝ} (hg : ContinuousOn g s)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ T : Finset E, (∀ c ∈ T, c ∈ s) ∧
      ∀ (f : E → ℝ), (∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * dist x y) →
        (∀ c ∈ T, |f c - g c| ≤ ε / 4) → ∀ x ∈ s, |f x - g x| ≤ 3 * ε / 4 := by
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hg) (ε / 4) (by positivity)
  let δ : ℝ := min δ₁ (ε / (4 * (M + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  obtain ⟨t, hts, ht_fin, ht_cov⟩ := hs.finite_cover_balls hδ
  refine ⟨ht_fin.toFinset, fun c hc ↦ hts (ht_fin.mem_toFinset.mp hc),
    fun f hf hT x hx ↦ ?_⟩
  obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
  have hcT : c ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hct
  have hcs : c ∈ s := hts hct
  have hdist_xc : dist x c < δ := by simpa [Metric.mem_ball] using hxc
  have h1 : |f x - f c| ≤ ε / 4 := by
    refine (hf x hx c hcs).trans ?_
    have hMδ : M * dist x c ≤ M * (ε / (4 * (M + 1))) :=
      mul_le_mul_of_nonneg_left (hdist_xc.le.trans (min_le_right _ _)) hM
    have hfrac : M * (ε / (4 * (M + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hMδ.trans hfrac
  have h2 : |f c - g c| ≤ ε / 4 := hT c hcT
  have h3 : |g c - g x| ≤ ε / 4 := by
    have hdist_cx : dist c x < δ₁ := (dist_comm c x).symm ▸ hdist_xc.trans_le (min_le_left _ _)
    simpa only [Real.dist_eq] using (huc c hcs x hx hdist_cx).le
  have htri : |f x - g x| ≤ |f x - f c| + |f c - g c| + |g c - g x| := by
    rw [show f x - g x = (f x - f c) + (f c - g c) + (g c - g x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **Compact-set uniform convergence in outer measure (event-guarded stochastic Lipschitzness,
existential exceedance form)**:
on a compact subset `s` of a pseudometric space `E`, if `g` is continuous on `s`, `F i x → g x`
in `(P i)`-outer measure for every `x ∈ s`, and `F i` is stochastically Lipschitz on `s` on an
event whose complement vanishes along `l`, then `P i {ω | ∃ x ∈ s, ε < |F i x ω - g x|} → 0`
along `l` for every `ε > 0`. -/
theorem tendsto_measure_exists_abs_sub_gt_of_eventually_lipschitzOn
    {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [PseudoMetricSpace E]
    {P : (i : ι) → Measure (Ω i)} {l : Filter ι} {s : Set E} (hs : IsCompact s)
    {F : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s)
    (hpt : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |F i x ω - g x|}) l (𝓝 0))
    (hlip : ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun i ↦
      P i {ω | ∃ x ∈ s, ∃ y ∈ s, M * dist x y < |F i x ω - F i y ω|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ∃ x ∈ s, ε < |F i x ω - g x|}) l (𝓝 0) := by
  intro ε hε
  obtain ⟨M, hM, hM_lim⟩ := hlip
  obtain ⟨T, hTs, hnet⟩ := exists_finset_net_bound_of_compact hs hg hM hε
  have hT_lim : Tendsto (fun i ↦ ∑ c ∈ T, P i {ω | ε / 4 < |F i c ω - g c|}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum T fun c hc ↦ hpt c (hTs c hc) (ε / 4) (by positivity)
  have hsum : Tendsto (fun i ↦
      P i {ω | ∃ x ∈ s, ∃ y ∈ s, M * dist x y < |F i x ω - F i y ω|} +
        ∑ c ∈ T, P i {ω | ε / 4 < |F i c ω - g c|}) l (𝓝 0) := by
    simpa only [add_zero] using hM_lim.add hT_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun i ↦ ?_
  have hsub : {ω | ∃ x ∈ s, ε < |F i x ω - g x|} ⊆
      {ω | ∃ x ∈ s, ∃ y ∈ s, M * dist x y < |F i x ω - F i y ω|} ∪
        ⋃ c ∈ T, {ω | ε / 4 < |F i c ω - g c|} := by
    intro ω ⟨x, hx, hgt⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    have hle := hnet (fun y ↦ F i y ω) hnot.1 (fun c hc ↦ hnot.2 c hc) x hx
    linarith
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le T _)))

/-- **Compact-set uniform convergence in outer measure (event-guarded stochastic Lipschitzness,
`sSup` form)**:
under the hypotheses of
`MeasureTheory.tendsto_measure_exists_abs_sub_gt_of_eventually_lipschitzOn`,
`P i {ω | ε < sSup ((fun x ↦ |F i x ω - g x|) '' s)} → 0` along `l` for every `ε > 0` (including
when `s = ∅`). -/
theorem tendsto_measure_sSup_abs_sub_gt_of_eventually_lipschitzOn
    {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [PseudoMetricSpace E]
    {P : (i : ι) → Measure (Ω i)} {l : Filter ι} {s : Set E} (hs : IsCompact s)
    {F : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s)
    (hpt : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |F i x ω - g x|}) l (𝓝 0))
    (hlip : ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun i ↦
      P i {ω | ∃ x ∈ s, ∃ y ∈ s, M * dist x y < |F i x ω - F i y ω|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < sSup ((fun x ↦ |F i x ω - g x|) '' s)}) l (𝓝 0) := by
  intro ε hε
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.image_empty, Real.sSup_empty]
    refine tendsto_const_nhds.congr fun i ↦ ?_
    rw [Set.eq_empty_of_forall_notMem (s := {ω : Ω i | ε < (0 : ℝ)})
      (fun _ (hω : ε < 0) ↦ not_lt_of_gt hε hω), measure_empty]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_exists_abs_sub_gt_of_eventually_lipschitzOn hs hg hpt hlip
        (ε / 2) (half_pos hε)) (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
    change ε < sSup ((fun x ↦ |F i x ω - g x|) '' s) at hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    have hsup : sSup ((fun x ↦ |F i x ω - g x|) '' s) ≤ ε / 2 :=
      csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hnot x hx)
    linarith

/-- **Compact-set uniform convergence in probability (`ℝ≥0∞` outer-measure form)**:
on a compact subset `s` of a pseudometric space `E`, if `g` is continuous on `s`, `F i x → g x` in
`(P i)`-outer measure for every `x ∈ s`, `|F i x ω - F i y ω| ≤ L i ω * dist x y` on `s`, and
`P i {ω | M < L i ω} → 0` for some `M ≥ 0`, then
`P i {ω | ε < sSup ((fun x ↦ |F i x ω - g x|) '' s)} → 0` along `l` for every `ε > 0`. -/
theorem tendsto_measure_sSup_abs_sub_gt_of_lipschitzOn
    {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [PseudoMetricSpace E]
    {P : (i : ι) → Measure (Ω i)} {l : Filter ι} {s : Set E} (hs : IsCompact s)
    {F : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s) {L : (i : ι) → Ω i → ℝ}
    (hpt : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |F i x ω - g x|}) l (𝓝 0))
    (hlip : ∀ i ω, ∀ x ∈ s, ∀ y ∈ s, |F i x ω - F i y ω| ≤ L i ω * dist x y)
    (hL : ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun i ↦ P i {ω | M < L i ω}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < sSup ((fun x ↦ |F i x ω - g x|) '' s)}) l (𝓝 0) := by
  obtain ⟨M, hM, hL_lim⟩ := hL
  refine tendsto_measure_sSup_abs_sub_gt_of_eventually_lipschitzOn hs hg hpt ⟨M, hM, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL_lim (fun _ ↦ bot_le)
    fun i ↦ measure_mono fun ω ⟨x, hx, y, hy, hlt⟩ ↦ ?_
  change M < L i ω
  by_contra hle
  have h1 : M * dist x y < L i ω * dist x y := hlt.trans_le (hlip i ω x hx y hy)
  have h2 : L i ω * dist x y ≤ M * dist x y :=
    mul_le_mul_of_nonneg_right (not_lt.mp hle) dist_nonneg
  exact not_lt_of_ge h2 h1

/-- **Compact-set uniform convergence in probability (`Measure.real` form)**:
real-valued finite-measure counterpart of
`MeasureTheory.tendsto_measure_sSup_abs_sub_gt_of_lipschitzOn`. -/
theorem tendsto_measureReal_sSup_abs_sub_gt_of_lipschitzOn
    {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [PseudoMetricSpace E]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι}
    {s : Set E} (hs : IsCompact s) {F : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s)
    {L : (i : ι) → Ω i → ℝ}
    (hpt : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε < |F i x ω - g x|}) l (𝓝 0))
    (hlip : ∀ i ω, ∀ x ∈ s, ∀ y ∈ s, |F i x ω - F i y ω| ≤ L i ω * dist x y)
    (hL : ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun i ↦ (P i).real {ω | M < L i ω}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε < sSup ((fun x ↦ |F i x ω - g x|) '' s)}) l (𝓝 0) := by
  obtain ⟨M, hM, hL_lim⟩ := hL
  intro ε hε
  exact tendsto_measure_zero_iff_real.mp <|
    tendsto_measure_sSup_abs_sub_gt_of_lipschitzOn hs hg
      (fun x hx δ hδ ↦ tendsto_measure_zero_iff_real.mpr (hpt x hx δ hδ))
      hlip ⟨M, hM, tendsto_measure_zero_iff_real.mpr hL_lim⟩ ε hε

end CompactUniformProb

/-! ### 2. Parametric Compact-Supremum Continuity and Supremum Slutsky Transfer -/

section SupremumSlutsky

/-- **Continuity of the parametric compact supremum**: if `s : Set E` is compact and nonempty,
`f : E_V → E → ℝ` is jointly continuous, and `g : E → ℝ` is continuous on `s`, then
`v ↦ sSup ((fun x ↦ f v x + g x) '' s)` is continuous on `E_V`. -/
theorem continuous_sSup_add_of_isCompact {E E_V : Type*} [TopologicalSpace E]
    [TopologicalSpace E_V] {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
    {f : E_V → E → ℝ} (hf : Continuous (Function.uncurry f)) {g : E → ℝ} (hg : ContinuousOn g s) :
    Continuous (fun v ↦ sSup ((fun x ↦ f v x + g x) '' s)) := by
  let Φ : E_V → ℝ := fun v ↦ sSup ((fun x ↦ f v x + g x) '' s)
  have hΦ_bdd : ∀ v : E_V, BddAbove ((fun x ↦ f v x + g x) '' s) := fun v ↦ by
    have hfv : Continuous (fun x : E ↦ f v x) :=
      hf.comp (continuous_const.prodMk continuous_id)
    exact hs.bddAbove_image (hfv.continuousOn.add hg)
  rw [continuous_iff_continuousAt]
  intro v₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let n : Set (E_V × E) := {p | |f p.1 p.2 - f v₀ p.2| < ε / 2}
  have hn_open : IsOpen n := isOpen_lt
    (continuous_abs.comp (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))))
    continuous_const
  have hn_sub : ({v₀} : Set E_V) ×ˢ s ⊆ n := fun p hp ↦ by
    rcases hp with ⟨hp1, _⟩; rw [Set.mem_singleton_iff] at hp1
    change |f p.1 p.2 - f v₀ p.2| < ε / 2; rw [hp1, sub_self, abs_zero]; exact half_pos hε
  obtain ⟨U, V, hU_open, _, hv₀U, hsV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := v₀)) hs hn_open hn_sub
  refine eventually_nhds_iff.mpr ⟨U, fun v hvU ↦ ?_, hU_open, hv₀U rfl⟩
  have hdiff : ∀ x ∈ s, |f v x - f v₀ x| < ε / 2 := fun x hx ↦ by
    have hmem : (v, x) ∈ U ×ˢ V := ⟨hvU, hsV hx⟩
    simpa [n] using hUV hmem
  have hle₁ : Φ v ≤ Φ v₀ + ε / 2 := csSup_le (hne.image _) <| by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (le_abs_self (f v x - f v₀ x)).trans_lt (hdiff x hx)
    have h2 : f v₀ x + g x ≤ Φ v₀ := le_csSup (hΦ_bdd v₀) (mem_image_of_mem _ hx)
    linarith
  have hle₂ : Φ v₀ ≤ Φ v + ε / 2 := csSup_le (hne.image _) <| by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (neg_le_abs (f v x - f v₀ x)).trans_lt (hdiff x hx)
    have h2 : f v x + g x ≤ Φ v := le_csSup (hΦ_bdd v) (mem_image_of_mem _ hx)
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma abs_sSup_add_sub_sSup_add_le {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) (hne : s.Nonempty) {h M g : E → ℝ} (hh : ContinuousOn h s)
    (hg : ContinuousOn g s) {r : ℝ} (hr : ∀ x ∈ s, |M x - g x| ≤ r) :
    |sSup ((fun x ↦ h x + M x) '' s) - sSup ((fun x ↦ h x + g x) '' s)| ≤ r := by
  have hbdd_g : BddAbove ((fun x ↦ h x + g x) '' s) := hs.bddAbove_image (hh.add hg)
  have hle_M : ∀ x ∈ s, h x + M x ≤ sSup ((fun x ↦ h x + g x) '' s) + r := fun x hx ↦ by
    have h1 : M x - g x ≤ r := (le_abs_self _).trans (hr x hx)
    have h2 : h x + g x ≤ sSup ((fun x ↦ h x + g x) '' s) :=
      le_csSup hbdd_g (mem_image_of_mem _ hx)
    linarith
  have hbdd_M : BddAbove ((fun x ↦ h x + M x) '' s) :=
    ⟨sSup ((fun x ↦ h x + g x) '' s) + r, by rintro _ ⟨x, hx, rfl⟩; exact hle_M x hx⟩
  have h1 : sSup ((fun x ↦ h x + M x) '' s) ≤ sSup ((fun x ↦ h x + g x) '' s) + r :=
    csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hle_M x hx)
  have h2 : sSup ((fun x ↦ h x + g x) '' s) ≤ sSup ((fun x ↦ h x + M x) '' s) + r :=
    csSup_le (hne.image _) <| by
      rintro _ ⟨x, hx, rfl⟩
      have hsub : g x - M x ≤ r := by
        rw [← neg_sub (M x) (g x)]; exact (neg_le_abs _).trans (hr x hx)
      have hm : h x + M x ≤ sSup ((fun x ↦ h x + M x) '' s) :=
        le_csSup hbdd_M (mem_image_of_mem _ hx)
      linarith
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

/-- **Varying-space Slutsky supremum transfer (existential uniform-convergence form)**:
if `V i → V₀` in distribution along a countably generated filter `l`, `f : E_V → E → ℝ` is jointly
continuous, `s : Set E` is compact and nonempty, `g` is continuous on `s`,
`P i {ω | ∃ x ∈ s, ε < |M_op i x ω - g x|} → 0` for every `ε > 0`, and each supremum
`ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)` is `(P i)`-a.e. measurable, then
`sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)` converges in distribution to
`sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)`. -/
theorem TendstoInDistribution.sSup_add_of_tendsto_measure_exists
    {ι E E_V Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [TopologicalSpace E_V] [MeasurableSpace E_V] [OpensMeasurableSpace E_V]
    {l : Filter ι} [l.IsCountablyGenerated] {V : (i : ι) → Ω i → E_V} {V₀ : Ω' → E_V}
    (hV : TendstoInDistribution V l V₀ P P')
    {f : E_V → E → ℝ} (hf : Continuous (Function.uncurry f))
    {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
    {M_op : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s)
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ∃ x ∈ s, ε < |M_op i x ω - g x|}) l (𝓝 0))
    (hmeas : ∀ i, AEMeasurable (fun ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)) (P i)) :
    TendstoInDistribution
      (fun i ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)) l
      (fun ω' ↦ sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)) P P' := by
  have hΦ_cont : Continuous (fun v ↦ sSup ((fun x ↦ f v x + g x) '' s)) :=
    continuous_sSup_add_of_isCompact hs hne hf hg
  have hX : TendstoInDistribution (fun i ω ↦ sSup ((fun x ↦ f (V i ω) x + g x) '' s)) l
      (fun ω' ↦ sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)) P P' :=
    hV.continuous_comp (g := fun v ↦ sSup ((fun x ↦ f v x + g x) '' s)) hΦ_cont
  refine tendstoInDistribution_real_of_tendsto_measure_dist_ge hX hmeas fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hM (ε / 2) (half_pos hε))
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  change ε ≤ dist (sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s))
    (sSup ((fun x ↦ f (V i ω) x + g x) '' s)) at hω
  rw [Real.dist_eq] at hω
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  have hh_cont : ContinuousOn (fun x ↦ f (V i ω) x) s :=
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hle := abs_sSup_add_sub_sSup_add_le hs hne hh_cont hg hnot
  linarith

/-- **Varying-space Slutsky supremum transfer (`sSup` uniform-convergence form)**:
if `V i → V₀` in distribution along a countably generated filter `l`, `f : E_V → E → ℝ` is jointly
continuous, `s : Set E` is compact and nonempty, `g` is continuous on `s`,
`(fun x ↦ |M_op i x ω - g x|) '' s` is bounded above pointwise,
`P i {ω | ε < sSup ((fun x ↦ |M_op i x ω - g x|) '' s)} → 0` for every `ε > 0`, and each supremum
`ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)` is `(P i)`-a.e. measurable, then
`sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)` converges in distribution to
`sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)`. -/
theorem TendstoInDistribution.sSup_add_of_tendsto_measure_sSup
    {ι E E_V Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [TopologicalSpace E_V] [MeasurableSpace E_V] [OpensMeasurableSpace E_V]
    {l : Filter ι} [l.IsCountablyGenerated] {V : (i : ι) → Ω i → E_V} {V₀ : Ω' → E_V}
    (hV : TendstoInDistribution V l V₀ P P')
    {f : E_V → E → ℝ} (hf : Continuous (Function.uncurry f))
    {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
    {M_op : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s)
    (hbdd : ∀ i ω, BddAbove ((fun x ↦ |M_op i x ω - g x|) '' s))
    (hmeas : ∀ i, AEMeasurable (fun ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)) (P i))
    (hM : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < sSup ((fun x ↦ |M_op i x ω - g x|) '' s)}) l (𝓝 0)) :
    TendstoInDistribution
      (fun i ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)) l
      (fun ω' ↦ sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)) P P' := by
  refine hV.sSup_add_of_tendsto_measure_exists hf hs hne hg (fun ε hε ↦ ?_) hmeas
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hM ε hε)
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω ⟨x, hx, hgt⟩ ↦ ?_
  change ε < sSup ((fun y ↦ |M_op i y ω - g y|) '' s)
  exact hgt.trans_le (le_csSup (hbdd i ω) (mem_image_of_mem _ hx))

/-- **Varying-space Slutsky supremum transfer under stochastic Lipschitzness**:
combines compact-set uniform convergence in probability from pointwise convergence and stochastic
Lipschitzness of `M_op` on `s` with `MeasureTheory.TendstoInDistribution` of `V` to transfer
suprema `sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)` to
`sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)` in distribution. -/
theorem TendstoInDistribution.sSup_add_of_lipschitzOn
    {ι E E_V Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [PseudoMetricSpace E] [TopologicalSpace E_V] [MeasurableSpace E_V] [OpensMeasurableSpace E_V]
    {l : Filter ι} [l.IsCountablyGenerated] {V : (i : ι) → Ω i → E_V} {V₀ : Ω' → E_V}
    (hV : TendstoInDistribution V l V₀ P P')
    {f : E_V → E → ℝ} (hf : Continuous (Function.uncurry f))
    {s : Set E} (hs : IsCompact s) (hne : s.Nonempty)
    {M_op : (i : ι) → E → Ω i → ℝ} {g : E → ℝ} (hg : ContinuousOn g s) {L : (i : ι) → Ω i → ℝ}
    (hpt : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |M_op i x ω - g x|}) l (𝓝 0))
    (hlip : ∀ i ω, ∀ x ∈ s, ∀ y ∈ s, |M_op i x ω - M_op i y ω| ≤ L i ω * dist x y)
    (hL : ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun i ↦ P i {ω | M < L i ω}) l (𝓝 0))
    (hmeas : ∀ i, AEMeasurable (fun ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)) (P i)) :
    TendstoInDistribution
      (fun i ω ↦ sSup ((fun x ↦ f (V i ω) x + M_op i x ω) '' s)) l
      (fun ω' ↦ sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)) P P' :=
  hV.sSup_add_of_tendsto_measure_sSup hf hs hne hg
    (fun i ω ↦ bddAbove_image_abs_sub_of_lipschitzOn hs hg (hlip i ω)) hmeas
    (tendsto_measure_sSup_abs_sub_gt_of_lipschitzOn hs hg hpt hlip hL)

end SupremumSlutsky

end MeasureTheory

/-! ### 3. Non-Vacuity Witness -/

namespace ProbabilityTheory

private lemma tendsto_inv_add_one_zero' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Non-vacuity witness for compact-set uniform convergence in probability and supremum Slutsky
transfer**:
on `(ℝ, gaussianReal 0 1)` and `s = Set.Icc (0 : ℝ) 1`, the stochastic perturbation
`M_op n x ω = x ^ 2 + (ω / (n + 1)) * x` converges uniformly on `[0, 1]` in probability to
`g x = x ^ 2`, and `sSup ((fun x ↦ ω * x + M_op n x ω) '' [0, 1])` converges in distribution to
`sSup ((fun x ↦ ω' * x + x ^ 2) '' [0, 1])`. -/
theorem exists_compact_uniform_prob_and_slutsky_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (s : Set ℝ),
        IsCompact s ∧ s.Nonempty ∧
        ∃ (V : ℕ → ℝ → ℝ) (V₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
          (M_op : ℕ → ℝ → ℝ → ℝ) (L : ℕ → ℝ → ℝ),
          Continuous (Function.uncurry f) ∧ ContinuousOn g s ∧
          (∀ x ∈ s, ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ P {ω | ε < |M_op n x ω - g x|}) atTop (𝓝 0)) ∧
          (∀ n ω, ∀ x ∈ s, ∀ y ∈ s, |M_op n x ω - M_op n y ω| ≤ L n ω * dist x y) ∧
          (∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun n ↦ P {ω | M < L n ω}) atTop (𝓝 0)) ∧
          (∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ P {ω | ε < sSup ((fun x ↦ |M_op n x ω - g x|) '' s)}) atTop (𝓝 0)) ∧
          TendstoInDistribution
            (fun n ω ↦ sSup ((fun x ↦ f (V n ω) x + M_op n x ω) '' s)) atTop
            (fun ω' ↦ sSup ((fun x ↦ f (V₀ ω') x + g x) '' s)) (fun _ ↦ P) P := by
  let P : Measure ℝ := gaussianReal 0 1
  have hP : IsProbabilityMeasure P := inferInstance
  let s : Set ℝ := Set.Icc (0 : ℝ) 1
  have hs : IsCompact s := isCompact_Icc
  have hne : s.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let V : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  let V₀ : ℝ → ℝ := fun ω' ↦ ω'
  let f : ℝ → ℝ → ℝ := fun v x ↦ v * x
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  let M_op : ℕ → ℝ → ℝ → ℝ := fun n x ω ↦ x ^ 2 + (ω / ((n : ℝ) + 1)) * x
  let L : ℕ → ℝ → ℝ := fun n ω ↦ 2 + |ω| / ((n : ℝ) + 1)
  have hf_cont : Continuous (Function.uncurry f) := by
    change Continuous fun p : ℝ × ℝ ↦ p.1 * p.2; fun_prop
  have hg_cont : ContinuousOn g s := (continuous_pow 2).continuousOn
  have hG_mem : MemLp (id : ℝ → ℝ) 2 P :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (by
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      simpa using this)
  have hG_int : ∫ ω, ω ∂P = 0 := by simp [P]
  have hG_var : Var[(id : ℝ → ℝ); P] = 1 := by simp [P]
  have htail_gauss : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ P {ω | c * ((n : ℝ) + 1) ≤ |ω|}) atTop (𝓝 0) := fun c hc ↦ by
    have hbound : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (c * ((n : ℝ) + 1)) ^ 2))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / (c * ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (c⁻¹ * ((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
          simpa only [mul_zero, zero_pow two_ne_zero] using
            (tendsto_inv_add_one_zero'.const_mul c⁻¹).pow 2
        refine hinv.congr fun n ↦ ?_
        field_simp
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ bot_le)
      fun n ↦ ?_
    have hcn_pos : 0 < c * ((n : ℝ) + 1) := mul_pos hc (by positivity)
    simpa only [id_eq, hG_int, sub_zero, hG_var] using meas_ge_le_variance_div_sq hG_mem hcn_pos
  have hpt : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ε < |M_op n x ω - g x|}) atTop (𝓝 0) := fun x hx ε hε ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail_gauss ε hε)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω (hω : ε < |M_op n x ω - g x|) ↦ ?_
    change ε * ((n : ℝ) + 1) ≤ |ω|
    have hrew : M_op n x ω - g x = (ω / ((n : ℝ) + 1)) * x := by dsimp [M_op, g]; ring
    rw [hrew, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hω
    have hx_abs : |x| ≤ 1 := by
      rw [abs_of_nonneg hx.1]; exact hx.2
    have hle : |ω| / ((n : ℝ) + 1) * |x| ≤ |ω| / ((n : ℝ) + 1) :=
      mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by positivity)) hx_abs
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp (hω.trans_le hle) |>.le
  have hlip : ∀ n ω, ∀ x ∈ s, ∀ y ∈ s, |M_op n x ω - M_op n y ω| ≤ L n ω * dist x y :=
    fun n ω x hx y hy ↦ by
      have hrew : M_op n x ω - M_op n y ω = (x + y + ω / ((n : ℝ) + 1)) * (x - y) := by
        dsimp [M_op]; ring
      rw [hrew, abs_mul, ← Real.dist_eq]
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      have hxy : |x + y| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg hx.1 hy.1)]; linarith [hx.2, hy.2]
      calc |x + y + ω / ((n : ℝ) + 1)| ≤ |x + y| + |ω / ((n : ℝ) + 1)| := abs_add_le _ _
        _ ≤ 2 + |ω| / ((n : ℝ) + 1) := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; gcongr
  have hL : Tendsto (fun n ↦ P {ω | (3 : ℝ) < L n ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (htail_gauss 1 zero_lt_one) (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    change 3 < 2 + |ω| / ((n : ℝ) + 1) at hω
    change 1 * ((n : ℝ) + 1) ≤ |ω|
    have hdiv : 1 < |ω| / ((n : ℝ) + 1) := by linarith
    simpa only [one_mul] using ((lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hdiv).le
  have hV : TendstoInDistribution V atTop V₀ (fun _ ↦ P) P :=
    ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, tendsto_const_nhds⟩
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ sSup ((fun x ↦ f (V n ω) x + M_op n x ω) '' s)) P :=
    fun n ↦ by
      have hrew : (fun ω ↦ sSup ((fun x ↦ f (V n ω) x + M_op n x ω) '' s)) =
          fun ω ↦ sSup ((fun x ↦ ((1 + ((n : ℝ) + 1)⁻¹) * ω) * x + x ^ 2) '' s) := by
        ext ω; congr 1; ext _
        simp only [Set.mem_image, f, V, M_op]; constructor <;>
          rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by ring⟩
      rw [hrew]
      have hΦ_cont : Continuous (fun v : ℝ ↦ sSup ((fun x : ℝ ↦ f v x + g x) '' s)) :=
        continuous_sSup_add_of_isCompact hs hne hf_cont hg_cont
      exact (hΦ_cont.comp (continuous_const.mul continuous_id)).measurable.aemeasurable
  exact ⟨inferInstance, P, hP, s, hs, hne, V, V₀, f, g, M_op, L, hf_cont, hg_cont, hpt, hlip,
    ⟨3, by norm_num, hL⟩, tendsto_measure_sSup_abs_sub_gt_of_lipschitzOn hs hg_cont hpt hlip
      ⟨3, by norm_num, hL⟩,
    hV.sSup_add_of_lipschitzOn hf_cont hs hne hg_cont hpt hlip ⟨3, by norm_num, hL⟩ hmeas⟩

end ProbabilityTheory
