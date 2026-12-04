module

public import PaperLib.Probability.Renewal.UniformRenewal.Stone
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Arjas–Nummelin–Tweedie Uniform Key Renewal Theorem

This module proves the **Arjas–Nummelin–Tweedie Uniform Key Renewal Theorem** on $[0, \infty)$ from
Stone's renewal measure decomposition (`exists_stone_renewalMeasure_decomposition`), together with
specializations to renewal-equation solutions, absolutely continuous interarrival laws, indexed
families, a positive exponential witness, and a lattice counterexample establishing sharpness of
the spread-out hypothesis.

## Main declarations

- `TauCeti.Probability.nonempty_abs_renewalConv_sub_image`,
  `TauCeti.Probability.bddAbove_abs_renewalConv_sub_image`: nonemptiness and `BddAbove` for the
  image set of uniform renewal errors.
- `TauCeti.Probability.eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe`,
  `TauCeti.Probability.tendsto_sSup_abs_renewalConv_sub_of_isSpreadOut_map_coe`,
  `TauCeti.Probability.eventually_abs_solution_sub_lt_of_isSpreadOut_map_coe`: quantifier, `sSup`,
  and renewal-equation solution forms of the uniform key renewal theorem.
- `TauCeti.Probability.eventually_abs_renewalConv_sub_lt_of_absolutelyContinuous_map_coe`,
  `TauCeti.Probability.tendsto_sSup_abs_renewalConv_sub_of_absolutelyContinuous_map_coe`:
  specialization to interarrival laws with real Lebesgue density (`μ.map (↑) ≪ volume`).
- `TauCeti.Probability.eventually_abs_renewalConv_family_sub_lt_of_isSpreadOut_map_coe`,
  `TauCeti.Probability.bddAbove_range_abs_renewalConv_family_sub`,
  `TauCeti.Probability.tendsto_iSup_abs_renewalConv_family_sub_of_isSpreadOut_map_coe`: uniform
  key renewal theorem for indexed families $\{z_i\}_{i \in \iota}$.
- `TauCeti.Probability.isSpreadOut_map_coe_nnrealExpMeasure`,
  `TauCeti.Probability.tendsto_sSup_abs_renewalConv_sub_nnrealExpMeasure_one`,
  `TauCeti.Probability.not_tendsto_renewalConv_dirac_one_indicator_Icc`: positive exponential
  witness and lattice sharpness counterexample.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti
open scoped ENNReal NNReal MeasureTheory

namespace TauCeti.Probability

section UniformKeyRenewal

private lemma setIntegral_Iic_nnvolume_eq_setIntegral_Ioc_real (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ x in Ioc (0 : ℝ) (t : ℝ), f x.toNNReal := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  let F : ℝ → ℝ := fun x ↦ (Iic t).indicator f x.toNNReal
  have hcomp (s : ℝ≥0) : (Iic t).indicator f s = F (s : ℝ) := by simp [F]
  rw [← integral_indicator measurableSet_Iic]
  simp_rw [hcomp]
  rw [← hemb.integral_map, map_coe_nnvolume, ← restrict_Ioi_eq_restrict_Ici]
  have hind : EqOn F (fun x : ℝ ↦ (Ioc (0 : ℝ) (t : ℝ)).indicator (fun y ↦ f y.toNNReal) x)
      (Ioi (0 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    by_cases hxt : x ≤ (t : ℝ)
    · have hmem_nn : x.toNNReal ∈ Iic t := by
        simp only [mem_Iic, Real.toNNReal_le_iff_le_coe]; exact hxt
      simp [F, hmem_nn, hx0, hxt]
    · have hnot_nn : x.toNNReal ∉ Iic t := by
        simp only [mem_Iic, Real.toNNReal_le_iff_le_coe]; exact hxt
      simp [F, hnot_nn, hxt]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 Ioc_subset_Ioi_self]

private lemma setIntegral_Iic_sub_nnvolume_eq_setIntegral_Ioc_real (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Iic t, f (t - s) ∂nnvolume = ∫ x in Ioc (0 : ℝ) (t : ℝ), f x.toNNReal := by
  rw [setIntegral_Iic_nnvolume_eq_setIntegral_Ioc_real (fun s ↦ f (t - s)) t]
  have hsub_eq : EqOn (fun x : ℝ ↦ f (t - x.toNNReal)) (fun x : ℝ ↦ f ((t : ℝ) - x).toNNReal)
      (Ioc (0 : ℝ) (t : ℝ)) := by
    intro x hx
    dsimp only
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 hx.2),
      Real.coe_toNNReal x hx.1.le, Real.coe_toNNReal ((t : ℝ) - x) (sub_nonneg.2 hx.2)]
  rw [setIntegral_congr_fun measurableSet_Ioc hsub_eq,
    ← intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ f u.toNNReal) (t : ℝ), sub_self, sub_zero,
    intervalIntegral.integral_of_le t.coe_nonneg]

private lemma integrableOn_Iic_sub_withDensity (p : ℝ≥0 → ℝ) {M_p : ℝ} (hpM : ∀ x, p x ≤ M_p)
    {z : ℝ≥0 → ℝ} (hz : Measurable z) {M_g : ℝ} (hzM : ∀ s, |z s| ≤ M_g) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ z (t - s)) (Iic t)
      (nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hfin : (nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x))) (Iic t) < ∞ := by
    rw [withDensity_apply _ measurableSet_Iic]
    calc
      ∫⁻ x in Iic t, ENNReal.ofReal (p x) ∂nnvolume
        ≤ ∫⁻ _x in Iic t, ENNReal.ofReal M_p ∂nnvolume :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpM x)
      _ = ENNReal.ofReal M_p * nnvolume (Iic t) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  exact integrableOn_Iic_sub hz (fun s _ ↦ hzM s) hfin.ne

private lemma renewalConv_withDensity_eq_setIntegral_mul (p : ℝ≥0 → ℝ) (hp_meas : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (z : ℝ≥0 → ℝ) (t : ℝ≥0) :
    renewalConv z (nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x))) t =
      ∫ s in Iic t, p s * z (t - s) ∂nnvolume := by
  have hm : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  rw [renewalConv_def, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hp0 s), smul_eq_mul]

private lemma tendsto_renewalConv_isFiniteMeasure_nhds_zero (W : Measure ℝ≥0) [IsFiniteMeasure W]
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) {M : ℝ} (hgM : ∀ s, g s ≤ M)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (renewalConv g W) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (hg0 0).trans (hgM 0)
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun t s ↦ (Iic t).indicator (fun u ↦ g (t - u)) s
  have hF_meas (t : ℝ≥0) : AEStronglyMeasurable (F t) W :=
    ((hg_meas.comp (measurable_const.sub measurable_id)).indicator
      measurableSet_Iic).aestronglyMeasurable
  have hF_bdd (t : ℝ≥0) : ∀ᵐ s ∂W, ‖F t s‖ ≤ M := by
    refine ae_of_all _ fun s ↦ ?_
    dsimp only [F]
    by_cases hs : s ≤ t
    · rw [Real.norm_eq_abs, indicator_of_mem (mem_Iic.2 hs), abs_of_nonneg (hg0 (t - s))]
      exact hgM (t - s)
    · rw [indicator_of_notMem (show s ∉ Iic t from hs), norm_zero]
      exact hM0
  have hF_lim : ∀ᵐ s ∂W, Tendsto (fun t ↦ F t s) atTop (𝓝 0) := by
    refine ae_of_all _ fun s ↦ ?_
    have hshift : Tendsto (fun t : ℝ≥0 ↦ t - s) atTop atTop :=
      tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b + s)).mono fun _ ht ↦
        le_tsub_of_add_le_right ht
    refine (hg_lim.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    dsimp only [Function.comp_apply, F]
    exact (indicator_of_mem (mem_Iic.2 ht) (fun u ↦ g (t - u))).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bdd) (integrable_const M) hF_lim
  simp only [integral_zero] at hdct
  exact hdct.congr fun t ↦ (renewalConv_eq_integral_indicator g W t).symm

private lemma tendsto_setIntegral_Ioi_atTop_nhds_zero {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ x in Ioi (t : ℝ), f x) atTop (𝓝 0) := by
  have h_diff (t : ℝ≥0) : ∫ x in Ioi (t : ℝ), f x =
      (∫ x in Ioi (0 : ℝ), f x) - ∫ x in Ioc (0 : ℝ) (t : ℝ), f x := by
    have hsplit : Ioc (0 : ℝ) (t : ℝ) ∪ Ioi (t : ℝ) = Ioi (0 : ℝ) :=
      Ioc_union_Ioi_eq_Ioi t.coe_nonneg
    have hdisj : Disjoint (Ioc (0 : ℝ) (t : ℝ)) (Ioi (t : ℝ)) :=
      disjoint_left.2 fun x (hx1 : x ∈ Ioc (0 : ℝ) (t : ℝ)) (hx2 : x ∈ Ioi (t : ℝ)) ↦
        not_lt_of_ge hx1.2 hx2
    have hsum := setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi t.coe_nonneg))
    rw [hsplit] at hsum
    linarith
  simp_rw [h_diff]
  have h0 : (0 : ℝ) = (∫ x in Ioi (0 : ℝ), f x) - ∫ x in Ioi (0 : ℝ), f x := (sub_self _).symm
  rw [show 𝓝 (0 : ℝ) = 𝓝 ((∫ x in Ioi (0 : ℝ), f x) - ∫ x in Ioi (0 : ℝ), f x) from congrArg 𝓝 h0]
  refine (tendsto_const_nhds (x := ∫ x in Ioi (0 : ℝ), f x)).sub ?_
  have hF_meas (t : ℝ≥0) : AEStronglyMeasurable
      (fun x : ℝ ↦ (Ioc (0 : ℝ) (t : ℝ)).indicator f x) (volume.restrict (Ioi 0)) :=
    hf_int.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bdd (t : ℝ≥0) : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ‖(Ioc (0 : ℝ) (t : ℝ)).indicator f x‖ ≤ ‖f x‖ :=
    ae_of_all _ fun x ↦ norm_indicator_le_norm_self (s := Ioc (0 : ℝ) (t : ℝ)) f x
  have hF_lim : ∀ᵐ x ∂volume.restrict (Ioi 0),
      Tendsto (fun t : ℝ≥0 ↦ (Ioc (0 : ℝ) (t : ℝ)).indicator f x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x.toNNReal] with t ht
    have hxt : x ≤ (t : ℝ) := (Real.toNNReal_le_iff_le_coe).1 ht
    exact (indicator_of_mem (show x ∈ Ioc (0 : ℝ) (t : ℝ) from ⟨hx, hxt⟩) f).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖f x‖)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bdd) hf_int.norm hF_lim
  refine hdct.congr fun t ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]

/-- The image set in the uniform key renewal theorem is always nonempty (witnessed by `z = 0`)
whenever the envelope `g` is nonnegative. -/
theorem nonempty_abs_renewalConv_sub_image (μ : Measure ℝ≥0) {g : ℝ≥0 → ℝ} (hg0 : ∀ s, 0 ≤ g s)
    (t : ℝ≥0) :
    ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s}).Nonempty :=
  ⟨_, ⟨0, ⟨measurable_const, fun s ↦ by simpa using hg0 s⟩, rfl⟩⟩

/-- The absolute error `|renewalConv z μ.renewalMeasure t - r * ∫ x in Ioi 0, z x.toNNReal|` is
uniformly bounded above over all measurable `z` dominated by a bounded integrable envelope `g`. -/
theorem bddAbove_abs_renewalConv_sub_image (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} < 1) {g : ℝ≥0 → ℝ} (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume) (t : ℝ≥0) :
    BddAbove ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s}) := by
  obtain ⟨M, hM⟩ := hgM
  let r : ℝ := ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal
  refine ⟨max M 0 * μ.renewalMeasure.real (Iic t) + |r| * ∫ x in Ioi (0 : ℝ), g x.toNNReal, ?_⟩
  rintro _ ⟨z, ⟨hz_meas, hzg⟩, rfl⟩
  have hz_bdd (s : ℝ≥0) : |z s| ≤ max M 0 :=
    (hzg s).trans ((hM s).trans (le_max_left M 0))
  have hconv_le : |renewalConv z μ.renewalMeasure t| ≤ max M 0 * μ.renewalMeasure.real (Iic t) :=
    abs_renewalConv_le (fun s _ ↦ hz_bdd s) (μ.renewalMeasure_Iic_lt_top hμ0 t).ne le_rfl
  have hint_le : |r * ∫ x in Ioi (0 : ℝ), z x.toNNReal| ≤
      |r| * ∫ x in Ioi (0 : ℝ), g x.toNNReal := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    calc
      |∫ x in Ioi (0 : ℝ), z x.toNNReal|
        ≤ ∫ x in Ioi (0 : ℝ), ‖z x.toNNReal‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), g x.toNNReal := by
          refine integral_mono_ae (hg_int.mono'
            (hz_meas.comp measurable_real_toNNReal).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hzg x.toNNReal)).norm
            hg_int (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs]; exact hzg x.toNNReal
  exact (abs_sub _ _).trans (add_le_add hconv_le hint_le)

/-- **Uniform Key Renewal Theorem (Quantifier Form, Arjas–Nummelin–Tweedie 1978).**
Let `μ` be a probability measure on `ℝ≥0` whose pushforward to `ℝ` is spread-out, and let
`r := ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal`. Let `g : ℝ≥0 → ℝ` be a measurable nonnegative bounded
envelope that is Lebesgue-integrable on `(0, ∞)` and tends to `0` at infinity. Then for every
`ε > 0`, eventually as `t → ∞`, every measurable `z : ℝ≥0 → ℝ` with `∀ s, |z s| ≤ g s` satisfies
`|renewalConv z μ.renewalMeasure t - r * ∫ x in Ioi 0, z x.toNNReal| < ε`. -/
theorem eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ z : ℝ≥0 → ℝ, Measurable z → (∀ s, |z s| ≤ g s) →
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal| < ε := by
  obtain ⟨M_g, hM_g⟩ := hgM
  obtain ⟨W₁, p, hW₁_fin, hp_meas, hp0, ⟨M_p, hpM⟩, hp_lim, hU_eq⟩ :=
    μ.exists_stone_renewalMeasure_decomposition hμ
  let r : ℝ := ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hM_p0 : 0 ≤ M_p := (hp0 0).trans (hpM 0)
  let I_g : ℝ := ∫ x in Ioi (0 : ℝ), g x.toNNReal
  have hIg_nn : 0 ≤ I_g := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hg0 x.toNNReal
  let η : ℝ := (ε / 4) / (I_g + 1)
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hp_lim η hη_pos
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1
    (tendsto_renewalConv_isFiniteMeasure_nhds_zero W₁ hg_meas hg0 hM_g hg_lim)
    (ε / 4) (by linarith)
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.1 hg_lim
    ((ε / 4) / ((M_p + r) * (S : ℝ) + 1)) (div_pos (by linarith) (by positivity))
  have htail_lim : Tendsto (fun t : ℝ≥0 ↦ r * ∫ x in Ioi (t : ℝ), g x.toNNReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_Ioi_atTop_nhds_zero hg_int).const_mul r
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 4) (by linarith)
  filter_upwards [eventually_ge_atTop (max (max T₁ T₂) (S + A))] with t ht z hz_meas hzg
  have ht_T₁ : T₁ ≤ t := ((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht_T₂ : T₂ ≤ t := ((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht
  have ht_SA : S + A ≤ t := (le_max_right _ _).trans ht
  have ht_S : S ≤ t := le_self_add.trans ht_SA
  have hz_bdd (s : ℝ≥0) : |z s| ≤ M_g := (hzg s).trans (hM_g s)
  have hg_bdd (s : ℝ≥0) : |g s| ≤ M_g := by rw [abs_of_nonneg (hg0 s)]; exact hM_g s
  let ν_ac : Measure ℝ≥0 := nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hconv_split : renewalConv z μ.renewalMeasure t =
      renewalConv z W₁ t + renewalConv z ν_ac t := by
    rw [hU_eq]
    exact renewalConv_add_measure
      (integrableOn_Iic_sub hz_meas (fun s _ ↦ hz_bdd s) (measure_ne_top W₁ _))
      (integrableOn_Iic_sub_withDensity p hpM hz_meas hz_bdd t)
  have h_err1 : |renewalConv z W₁ t| < ε / 4 := by
    have hle : |renewalConv z W₁ t| ≤ renewalConv g W₁ t := by
      rw [renewalConv_def, renewalConv_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae
        (integrableOn_Iic_sub hz_meas (fun s _ ↦ hz_bdd s) (measure_ne_top W₁ _)).norm
        (integrableOn_Iic_sub hg_meas (fun s _ ↦ hg_bdd s) (measure_ne_top W₁ _))
        (ae_of_all _ fun s ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hzg (t - s))
    have hW₁_lt : |renewalConv g W₁ t| < ε / 4 := by
      simpa [Real.dist_eq] using hT₁ t ht_T₁
    exact hle.trans_lt ((le_abs_self _).trans_lt hW₁_lt)
  have h_ac_eq : renewalConv z ν_ac t = ∫ s in Iic t, p s * z (t - s) ∂nnvolume :=
    renewalConv_withDensity_eq_setIntegral_mul p hp_meas hp0 z t
  have hint_nn_z : IntegrableOn (fun s ↦ z (t - s)) (Iic t) nnvolume :=
    integrableOn_Iic_sub hz_meas (fun s _ ↦ hz_bdd s) (by simp)
  have hint_nn_pz : IntegrableOn (fun s ↦ p s * z (t - s)) (Iic t) nnvolume := by
    refine Measure.integrableOn_of_bounded (by simp)
      (hp_meas.mul (hz_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (M := M_p * M_g) ?_
    exact (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 s)]
      exact mul_le_mul (hpM s) (hz_bdd (t - s)) (abs_nonneg _) hM_p0)
  have hint_nn_pg : IntegrableOn (fun s ↦ |p s - r| * g (t - s)) (Iic t) nnvolume := by
    refine Measure.integrableOn_of_bounded (by simp)
      (((hp_meas.sub measurable_const).norm).mul
        (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (M := (M_p + r) * M_g) ?_
    exact (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun s _ ↦ by
      have hpr_le : |p s - r| ≤ M_p + r :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (hp0 s), abs_of_nonneg hr0]
          exact add_le_add (hpM s) le_rfl)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hg0 (t - s))]
      exact mul_le_mul hpr_le (hM_g (t - s)) (hg0 _) (add_nonneg hM_p0 hr0))
  have hint_nn_sub : IntegrableOn (fun s ↦ (p s - r) * z (t - s)) (Iic t) nnvolume :=
    (hint_nn_pz.sub (hint_nn_z.const_mul r)).congr_fun
      (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Iic
  have h_ac_diff : renewalConv z ν_ac t - r * ∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal =
      ∫ s in Iic t, (p s - r) * z (t - s) ∂nnvolume := by
    rw [h_ac_eq, ← setIntegral_Iic_sub_nnvolume_eq_setIntegral_Ioc_real z t,
      ← integral_const_mul, ← integral_sub hint_nn_pz (hint_nn_z.const_mul r)]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    ring
  have h_err23 : |renewalConv z ν_ac t - r * ∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal| <
      ε / 4 + ε / 4 := by
    rw [h_ac_diff]
    have hle_pg : |∫ s in Iic t, (p s - r) * z (t - s) ∂nnvolume| ≤
        ∫ s in Iic t, |p s - r| * g (t - s) ∂nnvolume := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae hint_nn_sub.norm hint_nn_pg (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hzg (t - s)) (abs_nonneg _)
    have hsplit_Iic : Iic S ∪ Ioc S t = Iic t := Iic_union_Ioc_eq_Iic ht_S
    have hdisj_Iic : Disjoint (Iic S) (Ioc S t) :=
      disjoint_left.2 fun s (hs1 : s ∈ Iic S) (hs2 : s ∈ Ioc S t) ↦ not_lt_of_ge hs1 hs2.1
    have h_union_eq : ∫ s in Iic t, |p s - r| * g (t - s) ∂nnvolume =
        (∫ s in Iic S, |p s - r| * g (t - s) ∂nnvolume) +
          ∫ s in Ioc S t, |p s - r| * g (t - s) ∂nnvolume := by
      rw [← hsplit_Iic]
      exact setIntegral_union hdisj_Iic measurableSet_Ioc
        (hint_nn_pg.mono_set (Iic_subset_Iic.2 ht_S)) (hint_nn_pg.mono_set Ioc_subset_Iic_self)
    have h_partS : ∫ s in Iic S, |p s - r| * g (t - s) ∂nnvolume < ε / 4 := by
      let δ : ℝ := (ε / 4) / ((M_p + r) * (S : ℝ) + 1)
      have h_pt (s : ℝ≥0) (hs : s ∈ Iic S) : |p s - r| * g (t - s) ≤ (M_p + r) * δ := by
        have hts_ge : A ≤ t - s := by
          apply le_tsub_of_add_le_left
          have hsS : s ≤ S := hs
          calc
            s + A ≤ S + A := add_le_add_left hsS A
            _ ≤ t := ht_SA
        have hg_lt : g (t - s) ≤ δ := by
          have hd := hA (t - s) hts_ge
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 _)] at hd
          exact hd.le
        have hpr_le : |p s - r| ≤ M_p + r :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (hp0 s), abs_of_nonneg hr0]
            exact add_le_add (hpM s) le_rfl)
        exact mul_le_mul hpr_le hg_lt (hg0 _) (add_nonneg hM_p0 hr0)
      calc
        ∫ s in Iic S, |p s - r| * g (t - s) ∂nnvolume
          ≤ ∫ _s in Iic S, (M_p + r) * δ ∂nnvolume :=
            setIntegral_mono_on (hint_nn_pg.mono_set (Iic_subset_Iic.2 ht_S))
              (integrableOn_const (by simp)) measurableSet_Iic h_pt
        _ = (S : ℝ) * ((M_p + r) * δ) := by
            rw [setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul]
        _ = ((M_p + r) * (S : ℝ)) * δ := by ring
        _ < ((M_p + r) * (S : ℝ) + 1) * δ := by
            have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
            nlinarith
        _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
    have h_partTail : ∫ s in Ioc S t, |p s - r| * g (t - s) ∂nnvolume < ε / 4 := by
      have h_pt (s : ℝ≥0) (hs : s ∈ Ioc S t) : |p s - r| * g (t - s) ≤ η * g (t - s) :=
        mul_le_mul_of_nonneg_right (hS s hs.1.le).le (hg0 _)
      have hint_g_Iic : IntegrableOn (fun s ↦ g (t - s)) (Iic t) nnvolume :=
        integrableOn_Iic_sub hg_meas (fun s _ ↦ hg_bdd s) (by simp)
      calc
        ∫ s in Ioc S t, |p s - r| * g (t - s) ∂nnvolume
          ≤ ∫ s in Ioc S t, η * g (t - s) ∂nnvolume :=
            setIntegral_mono_on (hint_nn_pg.mono_set Ioc_subset_Iic_self)
              ((hint_g_Iic.mono_set Ioc_subset_Iic_self).const_mul η) measurableSet_Ioc h_pt
        _ = η * ∫ s in Ioc S t, g (t - s) ∂nnvolume := integral_const_mul _ _
        _ ≤ η * ∫ s in Iic t, g (t - s) ∂nnvolume :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_g_Iic
              (ae_of_all _ fun s ↦ hg0 (t - s)) Ioc_subset_Iic_self.eventuallySubset) hη_pos.le
        _ = η * ∫ x in Ioc (0 : ℝ) (t : ℝ), g x.toNNReal := by
            rw [setIntegral_Iic_sub_nnvolume_eq_setIntegral_Ioc_real g t]
        _ ≤ η * I_g :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int
              (ae_of_all _ fun x ↦ hg0 x.toNNReal) Ioc_subset_Ioi_self.eventuallySubset) hη_pos.le
        _ < η * (I_g + 1) := by nlinarith [hη_pos]
        _ = ε / 4 := div_mul_cancel₀ _ (by linarith)
    linarith
  have hz_int : IntegrableOn (fun x : ℝ ↦ z x.toNNReal) (Ioi 0) volume :=
    hg_int.mono' (hz_meas.comp measurable_real_toNNReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hzg x.toNNReal)
  have h_int_split : ∫ x in Ioi (0 : ℝ), z x.toNNReal =
      (∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal) + ∫ x in Ioi (t : ℝ), z x.toNNReal := by
    rw [← setIntegral_union
      (disjoint_left.2 fun x (hx1 : x ∈ Ioc (0 : ℝ) (t : ℝ)) (hx2 : x ∈ Ioi (t : ℝ)) ↦
        not_lt_of_ge hx1.2 hx2)
      measurableSet_Ioi (hz_int.mono_set Ioc_subset_Ioi_self)
      (hz_int.mono_set (Ioi_subset_Ioi t.coe_nonneg)), Ioc_union_Ioi_eq_Ioi t.coe_nonneg]
  have h_err4 : |r * ∫ x in Ioi (t : ℝ), z x.toNNReal| < ε / 4 := by
    have hle : |r * ∫ x in Ioi (t : ℝ), z x.toNNReal| ≤
        r * ∫ x in Ioi (t : ℝ), g x.toNNReal := by
      rw [abs_mul, abs_of_nonneg hr0]
      refine mul_le_mul_of_nonneg_left ?_ hr0
      calc
        |∫ x in Ioi (t : ℝ), z x.toNNReal|
          ≤ ∫ x in Ioi (t : ℝ), ‖z x.toNNReal‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioi (t : ℝ), g x.toNNReal := by
            refine integral_mono_ae (hz_int.mono_set (Ioi_subset_Ioi t.coe_nonneg)).norm
              (hg_int.mono_set (Ioi_subset_Ioi t.coe_nonneg)) (ae_of_all _ fun x ↦ ?_)
            dsimp only; rw [Real.norm_eq_abs]; exact hzg x.toNNReal
    have hlt : |r * ∫ x in Ioi (t : ℝ), g x.toNNReal| < ε / 4 := by
      simpa [Real.dist_eq] using hT₂ t ht_T₂
    exact hle.trans_lt ((le_abs_self _).trans_lt hlt)
  have h_ident : renewalConv z μ.renewalMeasure t - r * ∫ x in Ioi (0 : ℝ), z x.toNNReal =
      renewalConv z W₁ t +
        (renewalConv z ν_ac t - r * ∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal) -
        r * ∫ x in Ioi (t : ℝ), z x.toNNReal := by
    rw [hconv_split, h_int_split]; ring
  rw [h_ident]
  calc
    |renewalConv z W₁ t +
        (renewalConv z ν_ac t - r * ∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal) -
        r * ∫ x in Ioi (t : ℝ), z x.toNNReal|
      ≤ |renewalConv z W₁ t +
          (renewalConv z ν_ac t - r * ∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal)| +
        |r * ∫ x in Ioi (t : ℝ), z x.toNNReal| := abs_sub _ _
    _ ≤ |renewalConv z W₁ t| +
        |renewalConv z ν_ac t - r * ∫ x in Ioc (0 : ℝ) (t : ℝ), z x.toNNReal| +
        |r * ∫ x in Ioi (t : ℝ), z x.toNNReal| := add_le_add (abs_add_le _ _) le_rfl
    _ < ε / 4 + (ε / 4 + ε / 4) + ε / 4 := by linarith
    _ = ε := by ring

/-- **Uniform Key Renewal Theorem (`sSup` Form, Arjas–Nummelin–Tweedie 1978).**
For any Borel probability measure `μ` on `ℝ≥0` whose real pushforward is spread-out and any
measurable nonnegative bounded integrable envelope `g : ℝ≥0 → ℝ` with `g t → 0` as `t → ∞`,
the supremum over all measurable `z` with `|z| ≤ g` of
`|renewalConv z μ.renewalMeasure t - r * ∫_0^∞ z|` converges to `0` as `t → ∞`. -/
theorem tendsto_sSup_abs_renewalConv_sub_of_isSpreadOut_map_coe
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 ↦ sSup ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s})) atTop (𝓝 0) := by
  have hμ0 : μ {0} < 1 := Measure.measure_singleton_zero_lt_one_of_isSpreadOut_map_coe hμ
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe μ hμ
    hg_meas hg0 hgM hg_int hg_lim hε2] with t ht
  have hne := nonempty_abs_renewalConv_sub_image μ hg0 t
  have hbdd := bddAbove_abs_renewalConv_sub_image μ hμ0 hgM hg_int t
  have hsSup_nn : 0 ≤ sSup ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s}) := by
    obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  have hsSup_le : sSup ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s}) ≤ ε / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨z, ⟨hz_meas, hzg⟩, rfl⟩
    exact (ht z hz_meas hzg).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn]
  linarith

/-- **Uniform Key Renewal Theorem for Renewal-Equation Solutions.**
Under the hypotheses of `eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe`, the uniform
asymptotic limit holds for every measurable locally bounded solution `Z = z + renewalConv Z μ`. -/
theorem eventually_abs_solution_sub_lt_of_isSpreadOut_map_coe
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ Z z : ℝ≥0 → ℝ,
      Measurable Z → (∀ T, ∃ C, ∀ s ≤ T, |Z s| ≤ C) →
      Measurable z → (∀ s, |z s| ≤ g s) →
      Z = z + renewalConv Z μ →
      |Z t - ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal| < ε := by
  have hμ0 : μ {0} < 1 := Measure.measure_singleton_zero_lt_one_of_isSpreadOut_map_coe hμ
  have := Measure.isLocallyFiniteMeasure_renewalMeasure μ hμ0
  obtain ⟨M, hM⟩ := hgM
  filter_upwards [eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe μ hμ
    hg_meas hg0 ⟨M, hM⟩ hg_int hg_lim hε] with t ht Z z hZ_meas hZ_loc hz_meas hzg hZ_eq
  have hZ_sol : Z = renewalConv z μ.renewalMeasure :=
    eq_renewalConv_renewalMeasure (μ := μ) hz_meas
      (fun T ↦ ⟨M, fun s _ ↦ (hzg s).trans (hM s)⟩) hZ_meas hZ_loc hZ_eq
  rw [hZ_sol]
  exact ht z hz_meas hzg

/-- **Absolutely Continuous Specialization (`sSup` Form).** If `μ` is a Borel probability measure
on `ℝ≥0` with `μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume`, then `μ` satisfies the uniform key renewal
theorem. -/
theorem tendsto_sSup_abs_renewalConv_sub_of_absolutelyContinuous_map_coe
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hac : μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 ↦ sSup ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s})) atTop (𝓝 0) :=
  tendsto_sSup_abs_renewalConv_sub_of_isSpreadOut_map_coe μ
    (Measure.isSpreadOut_map_coe_of_absolutelyContinuous hac) hg_meas hg0 hgM hg_int hg_lim

/-- **Absolutely Continuous Specialization (Quantifier Form).** -/
theorem eventually_abs_renewalConv_sub_lt_of_absolutelyContinuous_map_coe
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hac : μ.map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ z : ℝ≥0 → ℝ, Measurable z → (∀ s, |z s| ≤ g s) →
      |renewalConv z μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z x.toNNReal| < ε :=
  eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe μ
    (Measure.isSpreadOut_map_coe_of_absolutelyContinuous hac) hg_meas hg0 hgM hg_int hg_lim hε

/-- **Uniform Key Renewal Theorem for Indexed Families (Quantifier Form).** -/
theorem eventually_abs_renewalConv_family_sub_lt_of_isSpreadOut_map_coe
    {ι : Type*} (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    {z : ι → ℝ≥0 → ℝ} (hz_meas : ∀ i, Measurable (z i))
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) (hzg : ∀ i s, |z i s| ≤ g s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ i : ι,
      |renewalConv (z i) μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z i x.toNNReal| < ε := by
  filter_upwards [eventually_abs_renewalConv_sub_lt_of_isSpreadOut_map_coe μ hμ
    hg_meas hg0 hgM hg_int hg_lim hε] with t ht i
  exact ht (z i) (hz_meas i) (hzg i)

/-- `BddAbove` companion for the indexed-family `⨆ i, |...|` error in the uniform key renewal
theorem. -/
theorem bddAbove_range_abs_renewalConv_family_sub {ι : Type*} (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] (hμ0 : μ {0} < 1) {z : ι → ℝ≥0 → ℝ}
    (hz_meas : ∀ i, Measurable (z i)) {g : ℝ≥0 → ℝ} (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hzg : ∀ i s, |z i s| ≤ g s) (t : ℝ≥0) :
    BddAbove (range fun i : ι ↦
      |renewalConv (z i) μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z i x.toNNReal|) := by
  refine (bddAbove_abs_renewalConv_sub_image μ hμ0 hgM hg_int t).mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨z i, ⟨hz_meas i, hzg i⟩, rfl⟩

/-- **Uniform Key Renewal Theorem for Indexed Families (`iSup` Form).** -/
theorem tendsto_iSup_abs_renewalConv_family_sub_of_isSpreadOut_map_coe
    {ι : Type*} [Nonempty ι] (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : (μ.map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    {z : ι → ℝ≥0 → ℝ} (hz_meas : ∀ i, Measurable (z i))
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) (hzg : ∀ i s, |z i s| ≤ g s) :
    Tendsto (fun t : ℝ≥0 ↦ ⨆ i : ι,
      |renewalConv (z i) μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z i x.toNNReal|) atTop (𝓝 0) := by
  have hμ0 : μ {0} < 1 := Measure.measure_singleton_zero_lt_one_of_isSpreadOut_map_coe hμ
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_abs_renewalConv_family_sub_lt_of_isSpreadOut_map_coe μ hμ
    hz_meas hg_meas hg0 hgM hg_int hg_lim hzg hε2] with t ht
  have hbdd := bddAbove_range_abs_renewalConv_family_sub μ hμ0 hz_meas hgM hg_int hzg t
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hiSup_nn : 0 ≤ ⨆ i : ι,
      |renewalConv (z i) μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z i x.toNNReal| :=
    (abs_nonneg _).trans (le_ciSup (f := fun i : ι ↦
      |renewalConv (z i) μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z i x.toNNReal|) hbdd i₀)
  have hiSup_le : (⨆ i : ι,
      |renewalConv (z i) μ.renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), z i x.toNNReal|) ≤ ε / 2 :=
    ciSup_le fun i ↦ (ht i).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hiSup_nn]
  linarith

end UniformKeyRenewal

section WitnessesAndSharpness

/-- For any positive rate `r > 0`, the pushforward of `nnrealExpMeasure r` from `ℝ≥0` to `ℝ` is
`expMeasure r`, so `(nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ)` is absolutely continuous and
spread-out. -/
theorem isSpreadOut_map_coe_nnrealExpMeasure {r : ℝ} (hr : 0 < r) :
    ((nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut := by
  have := isProbabilityMeasure_nnrealExpMeasure hr
  have hmap_eq : (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ) = expMeasure r := by
    rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
      filter_upwards [ae_pos_expMeasure r] with x hx
      exact Real.coe_toNNReal x hx.le
    rw [Measure.map_congr hae, Measure.map_id]
  refine Measure.isSpreadOut_map_coe_of_absolutelyContinuous ?_
  rw [hmap_eq, expMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- Positive witness: the unit-rate exponential law `nnrealExpMeasure 1` on `ℝ≥0` satisfies the
uniform key renewal theorem with asymptotic rate `1`. -/
theorem tendsto_sSup_abs_renewalConv_sub_nnrealExpMeasure_one
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hgM : ∃ M, ∀ s, g s ≤ M)
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 ↦ sSup ((fun z : ℝ≥0 → ℝ ↦
      |renewalConv z (nnrealExpMeasure 1).renewalMeasure t -
        ((∫⁻ u, (u : ℝ≥0∞) ∂nnrealExpMeasure 1)⁻¹).toReal *
          ∫ x in Ioi (0 : ℝ), z x.toNNReal|) ''
      {z : ℝ≥0 → ℝ | Measurable z ∧ ∀ s, |z s| ≤ g s})) atTop (𝓝 0) := by
  have := isProbabilityMeasure_nnrealExpMeasure one_pos
  exact tendsto_sSup_abs_renewalConv_sub_of_isSpreadOut_map_coe (nnrealExpMeasure 1)
    (isSpreadOut_map_coe_nnrealExpMeasure one_pos) hg_meas hg0 hgM hg_int hg_lim

/-- **Lattice Sharpness Counterexample.** The deterministic unit-step law `Measure.dirac (1 : ℝ≥0)`
is a probability measure of mean `1` (`r = 1`), and `g = (Icc 0 (1 / 2)).indicator 1` is a
nonnegative bounded measurable Lebesgue-integrable function vanishing at infinity with
`∫ x in Ioi 0, g x.toNNReal = 1 / 2`, yet `renewalConv g (Measure.dirac 1).renewalMeasure` takes
the value `1` at every natural time `n : ℕ` and therefore fails to converge to `1 / 2`. -/
theorem not_tendsto_renewalConv_dirac_one_indicator_Icc :
    let μ : Measure ℝ≥0 := Measure.dirac 1
    let g : ℝ≥0 → ℝ := (Icc (0 : ℝ≥0) (1 / 2)).indicator fun _ ↦ 1
    IsProbabilityMeasure μ ∧
      Measurable g ∧
      (∀ s, 0 ≤ g s) ∧
      (∀ s, g s ≤ 1) ∧
      IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume ∧
      Tendsto g atTop (𝓝 0) ∧
      ¬ Tendsto (renewalConv g μ.renewalMeasure) atTop
          (𝓝 (((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal * ∫ x in Ioi (0 : ℝ), g x.toNNReal)) := by
  intro μ g
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hg0 (s : ℝ≥0) : 0 ≤ g s := indicator_nonneg (fun _ _ ↦ zero_le_one) s
  have hg1 (s : ℝ≥0) : g s ≤ 1 := by
    dsimp only [g]
    by_cases hs : s ∈ Icc (0 : ℝ≥0) (1 / 2)
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]; exact zero_le_one
  have hg_eq_Ioc : EqOn (fun x : ℝ ↦ g x.toNNReal)
      ((Ioc (0 : ℝ) (1 / 2)).indicator fun _ ↦ (1 : ℝ)) (Ioi 0) := by
    intro x hx
    dsimp only [g]
    by_cases hx_le : x ≤ 1 / 2
    · have hmem : x.toNNReal ∈ Icc (0 : ℝ≥0) (1 / 2) := by
        refine ⟨bot_le, ?_⟩
        rw [Real.toNNReal_le_iff_le_coe]
        simpa using hx_le
      have hmem2 : x ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hx, hx_le⟩
      rw [indicator_of_mem hmem, indicator_of_mem hmem2]
    · have hnot : x.toNNReal ∉ Icc (0 : ℝ≥0) (1 / 2) := by
        rintro ⟨-, h2⟩
        apply hx_le
        have h2' := (Real.toNNReal_le_iff_le_coe).1 h2
        simpa using h2'
      have hnot2 : x ∉ Ioc (0 : ℝ) (1 / 2) := fun h ↦ hx_le h.2
      rw [indicator_of_notMem hnot, indicator_of_notMem hnot2]
  have hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun ?_ hg_eq_Ioc.symm measurableSet_Ioi
    have hfin : (volume.restrict (Ioi (0 : ℝ))) (Ioc 0 (1 / 2)) < ∞ := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
      simp
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (hs := hfin.ne)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
    have hnot : s ∉ Icc (0 : ℝ≥0) (1 / 2) := by
      rintro ⟨-, h2⟩
      have hlt : (1 / 2 : ℝ≥0) < 1 := by norm_num
      exact not_lt_of_ge (hs.trans h2) hlt
    exact (indicator_of_notMem hnot _).symm
  refine ⟨inferInstance, hg_meas, hg0, hg1, hg_int, hg_lim, ?_⟩
  intro hlim
  have hmean : ((∫⁻ u, (u : ℝ≥0∞) ∂μ)⁻¹).toReal = 1 := by
    dsimp [μ]
    rw [lintegral_dirac' _ measurable_coe_nnreal_ennreal]
    simp
  have hint_val : ∫ x in Ioi (0 : ℝ), g x.toNNReal = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg_eq_Ioc,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
      setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul, mul_one, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)]
  rw [hmean, hint_val, one_mul] at hlim
  have hpow (k : ℕ) : μ.convolutionPower k = Measure.dirac (k : ℝ≥0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Measure.convolutionPower_succ, ih]
      dsimp [μ]
      rw [Measure.dirac_conv, Measure.map_dirac' (measurable_const_add _), Nat.cast_succ]
  have hval_nat (n : ℕ) : renewalConv g μ.renewalMeasure (n : ℝ≥0) = 1 := by
    have hU0 : μ {0} < 1 := by
      dsimp [μ]
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
    have hser := renewalConv_renewalMeasure (μ := μ) (t := (n : ℝ≥0)) hg_meas
      (fun s (_ : s ≤ (n : ℝ≥0)) ↦ by rw [abs_of_nonneg (hg0 s)]; exact hg1 s)
      (μ.renewalMeasure_Iic_lt_top hU0 n).ne
    rw [hser]
    have hterm (k : ℕ) : renewalConv g (μ.convolutionPower k) (n : ℝ≥0) =
        if k = n then 1 else 0 := by
      rw [hpow k, renewalConv_eq_integral_indicator, integral_dirac]
      split_ifs with hkn
      · subst hkn
        rw [indicator_of_mem (mem_Iic.2 le_rfl), tsub_self]
        have h0_mem : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) (1 / 2) := ⟨le_rfl, by norm_num⟩
        exact indicator_of_mem h0_mem _
      · by_cases hle : (k : ℝ≥0) ≤ (n : ℝ≥0)
        · rw [indicator_of_mem (mem_Iic.2 hle)]
          have hlt : k < n := lt_of_le_of_ne (Nat.cast_le.1 hle) hkn
          have hge1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) - (k : ℝ≥0) := by
            have h1 : (k : ℝ≥0) + 1 ≤ (n : ℝ≥0) := by exact_mod_cast Nat.succ_le_of_lt hlt
            exact le_tsub_of_add_le_left h1
          have hnot : (n : ℝ≥0) - (k : ℝ≥0) ∉ Icc (0 : ℝ≥0) (1 / 2) := by
            rintro ⟨-, h2⟩
            have hlt2 : (1 / 2 : ℝ≥0) < 1 := by norm_num
            exact not_lt_of_ge (hge1.trans h2) hlt2
          exact indicator_of_notMem hnot _
        · exact indicator_of_notMem (show (k : ℝ≥0) ∉ Iic (n : ℝ≥0) from hle) _
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hsubseq : Tendsto (fun n : ℕ ↦ renewalConv g μ.renewalMeasure (n : ℝ≥0))
      atTop (𝓝 (1 / 2 : ℝ)) :=
    hlim.comp tendsto_natCast_atTop_atTop
  simp_rw [hval_nat] at hsubseq
  have heq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hsubseq
  norm_num at heq

end WitnessesAndSharpness

end TauCeti.Probability
