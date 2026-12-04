module

public import PaperLib.Probability.BrownianMotion.RayKnight.LocalTime

import PaperLib.Probability.BrownianMotion.RayKnight.TanakaKolmogorov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trotter's Existence Theorem for Jointly Continuous Brownian Local Time

This module completes the unconditional construction of jointly continuous Brownian local time
(`ProbabilityTheory.IsBrownianReal.exists_isBrownianLocalTime`) from standard Lean axioms:
dyadic `L²(P)` (hence `L¹(P)`) convergence of `tanakaSmoothOcc` to the jointly continuous
Kolmogorov–Chentsov modification `Y` from `TanakaKolmogorov` transfers initial vanishing, time
monotonicity, excursion constancy off `{s : W_s = x}`, and rational-rectangle occupation
identities, which extend by monotone-class / π-λ induction to the full Revuz–Yor occupation-times
formula (`HasOccupationDensity`).

## Main declarations

* `ProbabilityTheory.IsBrownianReal.exists_isBrownianLocalTime`: Trotter's theorem asserting that
  every one-dimensional standard Brownian motion `IsBrownianReal B P` admits a jointly continuous
  occupation-density local time `L : Ω → ℝ → StieltjesFunction ℝ≥0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma nnvolume_Ioc_eq (a b : ℝ≥0) :
    nnvolume (Ioc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  rw [nnvolume_def,
    (NNReal.isEmbedding_coe.measurableEmbedding
      (NNReal.range_coe ▸ measurableSet_Ici)).comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc a b = Ioc (a : ℝ) (b : ℝ) := by
    ext z; simp only [mem_image, mem_Ioc]; constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hu1, hu2⟩
    · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, (a.coe_nonneg).trans hz1.le⟩, ⟨hz1, hz2⟩, rfl⟩
  rw [himg, Real.volume_Ioc]

private lemma l1_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hm : AEStronglyMeasurable Z P) (hsq : Integrable (fun ω ↦ (Z ω) ^ 2) P) :
    Integrable (fun ω ↦ |Z ω|) P ∧ ∫ ω, |Z ω| ∂P ≤ 1 + ∫ ω, (Z ω) ^ 2 ∂P := by
  have hpt : ∀ ω, |Z ω| ≤ 1 + (Z ω) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (|Z ω| - 1), sq_abs (Z ω)]
  have hint : Integrable (fun ω ↦ |Z ω|) P :=
    ((integrable_const 1).add hsq).mono' hm.norm (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, |Z ω| ∂P
      ≤ ∫ ω, (1 + (Z ω) ^ 2) ∂P := integral_mono hint ((integrable_const 1).add hsq) hpt
    _ = 1 + ∫ ω, (Z ω) ^ 2 ∂P := by rw [integral_add (integrable_const 1) hsq]; simp

private lemma tendsto_l1_of_tendsto_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hm : ∀ n, AEStronglyMeasurable (Z n) P)
    (hsq : ∀ n, Integrable (fun ω ↦ (Z n ω) ^ 2) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, (Z n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, |Z n ω| ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  filter_upwards [(tendsto_order.mp hlim).2 (4 * δ ^ 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hpt : ∀ ω, |Z n ω| ≤ δ + (Z n ω) ^ 2 / (4 * δ) := fun ω ↦ by
    have h4 : 0 < 4 * δ := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ h4]
    nlinarith [sq_nonneg (|Z n ω| - 2 * δ), sq_abs (Z n ω)]
  have hdom : Integrable (fun ω ↦ δ + (Z n ω) ^ 2 / (4 * δ)) P :=
    (integrable_const δ).add ((hsq n).div_const (4 * δ))
  calc ∫ ω, |Z n ω| ∂P
      ≤ ∫ ω, (δ + (Z n ω) ^ 2 / (4 * δ)) ∂P :=
        integral_mono (l1_of_sq (hm n) (hsq n)).1 hdom hpt
    _ = δ + (∫ ω, (Z n ω) ^ 2 ∂P) / (4 * δ) := by
        rw [integral_add (integrable_const δ) ((hsq n).div_const _),
          integral_div (4 * δ) (fun ω ↦ (Z n ω) ^ 2),
          integral_const, smul_eq_mul, probReal_univ, one_mul]
    _ < δ + δ := by
        have hlt : (∫ ω, (Z n ω) ^ 2 ∂P) / (4 * δ) < δ := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
    _ = ε := add_halves ε

private lemma ae_eq_zero_of_tendsto_l1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hA0 : ∀ n ω, A n ω = 0)
    (hint : ∀ n, Integrable (fun ω ↦ |A n ω - Z ω|) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, |A n ω - Z ω| ∂P) atTop (𝓝 0)) :
    Z =ᵐ[P] 0 := by
  have heq : (fun n ↦ ∫ ω, |A n ω - Z ω| ∂P) = fun _ ↦ ∫ ω, |Z ω| ∂P :=
    funext fun n ↦ integral_congr_ae (.of_forall fun ω ↦ by simp [hA0 n ω])
  rw [heq] at hlim
  have h0 : ∫ ω, |Z ω| ∂P = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hintZ : Integrable (fun ω ↦ |Z ω|) P :=
    (hint 0).congr (.of_forall fun ω ↦ by simp [hA0 0 ω])
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hintZ).mp h0
  exact hae.mono fun ω hω ↦ abs_eq_zero.mp hω

private lemma ae_le_of_tendsto_l1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℕ → Ω → ℝ} {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hAB : ∀ n ω, A n ω ≤ B n ω)
    (hint₁ : ∀ n, Integrable (fun ω ↦ |A n ω - Z₁ ω|) P)
    (hint₂ : ∀ n, Integrable (fun ω ↦ |B n ω - Z₂ ω|) P)
    (hlim₁ : Tendsto (fun n ↦ ∫ ω, |A n ω - Z₁ ω| ∂P) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun n ↦ ∫ ω, |B n ω - Z₂ ω| ∂P) atTop (𝓝 0)) :
    Z₁ ≤ᵐ[P] Z₂ := by
  let M : Ω → ℝ := fun ω ↦ max (Z₁ ω - Z₂ ω) 0
  have hpt : ∀ n ω, M ω ≤ |A n ω - Z₁ ω| + |B n ω - Z₂ ω| := fun n ω ↦ by
    dsimp [M]
    refine max_le ?_ (by positivity)
    have := hAB n ω
    linarith [neg_abs_le (A n ω - Z₁ ω), le_abs_self (B n ω - Z₂ ω)]
  have hM_int : Integrable M P :=
    ((hint₁ 0).add (hint₂ 0)).mono'
      (((hZ₁.sub hZ₂).max measurable_const).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact hpt 0 ω)
  have hM_le : ∀ n, ∫ ω, M ω ∂P ≤
      (∫ ω, |A n ω - Z₁ ω| ∂P) + ∫ ω, |B n ω - Z₂ ω| ∂P := fun n ↦ by
    rw [← integral_add (hint₁ n) (hint₂ n)]
    exact integral_mono hM_int ((hint₁ n).add (hint₂ n)) (hpt n)
  have h0 : ∫ ω, M ω ∂P = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim₁.add hlim₂) hM_le)
    (integral_nonneg fun _ ↦ le_max_right _ _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hM_int).mp h0
  exact hae.mono fun ω hω ↦
    sub_nonpos.mp (by dsimp [M] at hω; linarith [le_max_left (Z₁ ω - Z₂ ω) 0])

private lemma ae_eq_on_of_tendsto_l1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : ℕ → Ω → ℝ} {Z₁ Z₂ : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hAB : ∀ᶠ n in atTop, ∀ ω ∈ E, A n ω = B n ω)
    (hint₁ : ∀ n, Integrable (fun ω ↦ |A n ω - Z₁ ω|) P)
    (hint₂ : ∀ n, Integrable (fun ω ↦ |B n ω - Z₂ ω|) P)
    (hlim₁ : Tendsto (fun n ↦ ∫ ω, |A n ω - Z₁ ω| ∂P) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun n ↦ ∫ ω, |B n ω - Z₂ ω| ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ω ∈ E → Z₁ ω = Z₂ ω := by
  let M : Ω → ℝ := E.indicator fun ω ↦ |Z₁ ω - Z₂ ω|
  obtain ⟨N, hN⟩ := eventually_atTop.mp hAB
  have hpt : ∀ n ≥ N, ∀ ω, M ω ≤ |A n ω - Z₁ ω| + |B n ω - Z₂ ω| := fun n hn ω ↦ by
    dsimp [M]
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have heq := hN n hn ω hω
      calc |Z₁ ω - Z₂ ω| = |(Z₁ ω - A n ω) + (B n ω - Z₂ ω)| := by rw [heq]; ring_nf
        _ ≤ |Z₁ ω - A n ω| + |B n ω - Z₂ ω| := abs_add_le _ _
        _ = |A n ω - Z₁ ω| + |B n ω - Z₂ ω| := by rw [abs_sub_comm]
    · rw [indicator_of_notMem hω]; positivity
  have hM_int : Integrable M P :=
    ((hint₁ N).add (hint₂ N)).mono'
      (((continuous_abs.measurable.comp (hZ₁.sub hZ₂)).indicator hE).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)]
        exact hpt N le_rfl ω)
  have hM_ev : ∀ᶠ n in atTop, ∫ ω, M ω ∂P ≤
      (∫ ω, |A n ω - Z₁ ω| ∂P) + ∫ ω, |B n ω - Z₂ ω| ∂P := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← integral_add (hint₁ n) (hint₂ n)]
    exact integral_mono hM_int ((hint₁ n).add (hint₂ n)) (hpt n hn)
  have h0 : ∫ ω, M ω ∂P = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hlim₁.add hlim₂) hM_ev)
    (integral_nonneg fun ω ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun ω ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω) hM_int).mp h0
  exact hae.mono fun ω hω hmem ↦ sub_eq_zero.mp (abs_eq_zero.mp (by
    dsimp [M] at hω; rwa [indicator_of_mem hmem] at hω))

private lemma integrableOn_tanakaKernel_path {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : Continuous (W · ω)) {ε : ℝ} (hε : 0 < ε) (x : ℝ) (a b : ℝ≥0) :
    IntegrableOn (fun s ↦ tanakaKernel ε (W s ω - x)) (Ioc a b) nnvolume := by
  have hm : Measurable (fun s ↦ tanakaKernel ε (W s ω - x)) :=
    ((continuous_tanakaKernel hε).comp (hW_cont.sub continuous_const)).measurable
  have hfin : nnvolume (Ioc a b) ≠ ⊤ := by rw [nnvolume_Ioc_eq]; exact ENNReal.ofReal_ne_top
  refine Integrable.mono' (integrableOn_const (hs := hfin) (C := 2 / ε)) hm.aestronglyMeasurable
    (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (tanakaKernel_nonneg hε _)]
  exact tanakaKernel_le_two_div hε _

private lemma tanakaSmoothOcc_zero {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ε x : ℝ) (ω : Ω) :
    tanakaSmoothOcc W ε x 0 ω = 0 := by
  rw [tanakaSmoothOcc_def, Ioc_self, Measure.restrict_empty, integral_zero_measure]

private lemma tanakaSmoothOcc_mono {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : Continuous (W · ω)) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) :
    tanakaSmoothOcc W ε x t₁ ω ≤ tanakaSmoothOcc W ε x t₂ ω := by
  rw [tanakaSmoothOcc_def, tanakaSmoothOcc_def]
  exact setIntegral_mono_set (integrableOn_tanakaKernel_path hW_cont hε x 0 t₂)
    (.of_forall fun _ ↦ tanakaKernel_nonneg hε _)
    (Eventually.of_forall (Ioc_subset_Ioc_right ht))

private lemma tanakaSmoothOcc_eq_of_abs_sub_ge {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : Continuous (W · ω)) {ε : ℝ} (hε : 0 < ε) (x : ℝ)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) (havoid : ∀ s ∈ Icc t₁ t₂, ε ≤ |W s ω - x|) :
    tanakaSmoothOcc W ε x t₂ ω = tanakaSmoothOcc W ε x t₁ ω := by
  rw [tanakaSmoothOcc_def, tanakaSmoothOcc_def]
  have hunion : Ioc (0 : ℝ≥0) t₂ = Ioc 0 t₁ ∪ Ioc t₁ t₂ :=
    (Ioc_union_Ioc_eq_Ioc zero_le ht).symm
  have hdisj : Disjoint (Ioc (0 : ℝ≥0) t₁) (Ioc t₁ t₂) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    (integrableOn_tanakaKernel_path hW_cont hε x 0 t₁)
    (integrableOn_tanakaKernel_path hW_cont hε x t₁ t₂)]
  suffices h0 : ∫ s in Ioc t₁ t₂, tanakaKernel ε (W s ω - x) ∂nnvolume = 0 by linarith
  have hzero_on : ∀ s ∈ Ioc t₁ t₂, tanakaKernel ε (W s ω - x) = 0 := fun s hs ↦ by
    have habs := havoid s ⟨hs.1.le, hs.2⟩
    rcases le_or_gt (W s ω - x) 0 with hle | hgt
    · exact tanakaKernel_eq_zero_of_le_zero hle
    · rw [abs_of_pos hgt] at habs
      exact tanakaKernel_eq_zero_of_ge hε habs
  rw [setIntegral_congr_fun measurableSet_Ioc hzero_on, integral_zero]

private lemma continuous_tanakaSmoothOcc_left {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : Continuous (W · ω)) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Continuous (fun x : ℝ ↦ tanakaSmoothOcc W ε x t ω) := by
  simp_rw [tanakaSmoothOcc_def]
  have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc_eq]; exact ENNReal.ofReal_lt_top⟩
  refine continuous_of_dominated
    (fun _ ↦ (((continuous_tanakaKernel hε).comp
      (hW_cont.sub continuous_const)).measurable).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (tanakaKernel_nonneg hε _)]
      exact tanakaKernel_le_two_div hε _)
    (integrable_const (2 / ε))
    (.of_forall fun _ ↦ (continuous_tanakaKernel hε).comp (continuous_const.sub continuous_id))

private lemma aestronglyMeasurable_tanakaSmoothOcc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (W · ω)) (hW_meas : ∀ s, Measurable (W s))
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ tanakaSmoothOcc W ε x t ω) P := by
  simp_rw [tanakaSmoothOcc_def]
  let hsmW : ∀ s, StronglyMeasurable (W s) := fun s ↦ (hW_meas s).stronglyMeasurable
  let ℱ := Filtration.natural W hsmW
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hsmW).isStronglyPredictable_of_continuous hW_cont
  have hm : Measurable (fun p : ℝ≥0 × Ω ↦ tanakaKernel ε (W p.1 p.2 - x)) :=
    ((continuous_tanakaKernel hε).comp (continuous_id.sub continuous_const)).measurable.comp
      (hWp.mono ℱ.predictable_le_prod).measurable
  have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc_eq]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ tanakaKernel ε (W p.1 p.2 - x))
      ((nnvolume.restrict (Ioc 0 t)).prod P) :=
    Integrable.of_bound hm.aestronglyMeasurable (2 / ε) (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (tanakaKernel_nonneg hε _)]; exact tanakaKernel_le_two_div hε _)
  exact hint.integral_prod_right.aestronglyMeasurable

private lemma tendsto_setIntegral_tanakaSmoothOcc_dyadic {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : Continuous (W · ω)) {a b : ℝ} (hab : a ≤ b) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ x in Icc a b, tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω ∂volume) atTop
      (𝓝 (∫ s in Ioc 0 t, (Ioc a b).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume)) := by
  have hfin_s : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc_eq]; exact ENNReal.ofReal_lt_top⟩
  have hfin_x : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hfub : ∀ n : ℕ, ∫ x in Icc a b, tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω ∂volume =
      ∫ s in Ioc 0 t, (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - a) -
        tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - b)) ∂nnvolume := fun n ↦ by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    simp_rw [tanakaSmoothOcc_def]
    have hc : Continuous (fun p : ℝ × ℝ≥0 ↦ tanakaKernel ((2 : ℝ)⁻¹ ^ n) (W p.2 ω - p.1)) :=
      (continuous_tanakaKernel hε).comp ((hW_cont.comp continuous_snd).sub continuous_fst)
    have hint_prod : Integrable (Function.uncurry fun (x : ℝ) (s : ℝ≥0) ↦
        tanakaKernel ((2 : ℝ)⁻¹ ^ n) (W s ω - x))
        ((volume.restrict (Icc a b)).prod (nnvolume.restrict (Ioc 0 t))) :=
      Integrable.of_bound hc.measurable.aestronglyMeasurable (2 / ((2 : ℝ)⁻¹ ^ n))
        (.of_forall fun p ↦ by
          dsimp [Function.uncurry]
          rw [abs_of_nonneg (tanakaKernel_nonneg hε _)]
          exact tanakaKernel_le_two_div hε _)
    rw [integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral_tanakaKernel_sub hε a b (W s ω)]
  simp_rw [hfub]
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun s : ℝ≥0 ↦ tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - a) -
        tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - b)) (nnvolume.restrict (Ioc 0 t)) := by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    exact ((((contDiff_one_tanakaDeriv hε).continuous.comp
      (hW_cont.sub continuous_const)).sub
      ((contDiff_one_tanakaDeriv hε).continuous.comp
        (hW_cont.sub continuous_const))).measurable).aestronglyMeasurable
  have hbdd (n : ℕ) : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)),
      ‖tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - a) -
        tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - b)‖ ≤ (2 : ℝ) := .of_forall fun s ↦ by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hma := tanakaDeriv_mem_Icc hε (W s ω - a)
    have hmb := tanakaDeriv_mem_Icc hε (W s ω - b)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hma.1, hmb.2], by linarith [hma.2, hmb.1]⟩
  have hpt : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)),
      Tendsto (fun n : ℕ ↦ tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - a) -
        tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W s ω - b)) atTop
        (𝓝 ((Ioc a b).indicator (1 : ℝ → ℝ) (W s ω))) := .of_forall fun s ↦ by
    have hlim := (tendsto_tanakaDeriv_dyadic (W s ω - a)).sub
      (tendsto_tanakaDeriv_dyadic (W s ω - b))
    have heq : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (W s ω - a) -
        (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (W s ω - b) =
        (Ioc a b).indicator (1 : ℝ → ℝ) (W s ω) := by
      by_cases h1 : a < W s ω
      · have h1' : 0 < W s ω - a := sub_pos.mpr h1
        by_cases h2 : W s ω ≤ b
        · have h2' : ¬ 0 < W s ω - b := not_lt.mpr (sub_nonpos.mpr h2)
          simp [mem_Ioi.mpr h1', h2', mem_Ioc.mpr ⟨h1, h2⟩]
        · have hb' : b < W s ω := not_le.mp h2
          have h2' : 0 < W s ω - b := sub_pos.mpr hb'
          simp [mem_Ioi.mpr h1', mem_Ioi.mpr h2', h2]
      · have h1' : ¬ 0 < W s ω - a := fun h ↦ h1 (sub_pos.mp h)
        have hnot_b : ¬ b < W s ω := fun h ↦ h1 (hab.trans_lt h)
        have h2' : ¬ 0 < W s ω - b := fun h ↦ hnot_b (sub_pos.mp h)
        simp [h1, h1', h2']
    rwa [heq] at hlim
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hmeas
    (integrable_const 2) hbdd hpt

private lemma ae_rat_rect_occ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (W · ω)) (hW_meas : ∀ s, Measurable (W s))
    (hY_meas : ∀ x t, Measurable (Y x t))
    (hY_cont : ∀ ω, Continuous (fun p : ℝ × ℝ≥0 ↦ Y p.1 p.2 ω))
    (hY_sq_int : ∀ n x t, Integrable
      (fun ω ↦ (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) ^ 2) P)
    (hY_sq_le : ∀ n x t, ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) ^ 2 ∂P ≤
      32 + 8 * (t : ℝ))
    (hY_sq_lim : ∀ x t, Tendsto (fun n : ℕ ↦
      ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) ^ 2 ∂P) atTop (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∫ s in Ioc 0 t, (Ioc a b).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume =
      ∫ x in Icc a b, Y x t ω ∂volume := by
  let μ_x : Measure ℝ := volume.restrict (Icc a b)
  have hfin_x : IsFiniteMeasure μ_x :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let I_n (n : ℕ) (ω : Ω) : ℝ := ∫ x, tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω ∂μ_x
  let J_lim (ω : Ω) : ℝ := ∫ x, Y x t ω ∂μ_x
  let O_occ (ω : Ω) : ℝ := ∫ s in Ioc 0 t, (Ioc a b).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume
  have hae_meas_diff (n : ℕ) : AEMeasurable
      (fun p : Ω × ℝ ↦ ENNReal.ofReal |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) p.2 t p.1 -
        Y p.2 t p.1|) (P.prod μ_x) := by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    let F : Ω → C(ℝ, ℝ) := fun ω ↦
      ⟨fun x ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω,
        (continuous_tanakaSmoothOcc_left (hW_cont ω) hε t).sub
          ((hY_cont ω).comp (continuous_id.prodMk continuous_const))⟩
    have hF_aem : AEMeasurable F P :=
      (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
        (aestronglyMeasurable_tanakaSmoothOcc hW_cont hW_meas hε x t).aemeasurable.sub
          (hY_meas x t).aemeasurable
    have hprod_aem : AEMeasurable (fun p : Ω × ℝ ↦ (F p.1, p.2)) (P.prod μ_x) :=
      (hF_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable
    exact (ENNReal.continuous_ofReal.comp (continuous_abs.comp continuous_eval)).measurable
      |>.comp_aemeasurable hprod_aem
  have hpt_le (n : ℕ) (ω : Ω) : ENNReal.ofReal |I_n n ω - J_lim ω| ≤
      ∫⁻ x, ENNReal.ofReal |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂μ_x := by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hcA : ContinuousOn (fun x ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω) (Icc a b) :=
      (continuous_tanakaSmoothOcc_left (hW_cont ω) hε t).continuousOn
    have hcY : ContinuousOn (fun x ↦ Y x t ω) (Icc a b) :=
      ((hY_cont ω).comp (continuous_id.prodMk continuous_const)).continuousOn
    have hiA : Integrable (fun x ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω) μ_x :=
      hcA.integrableOn_compact isCompact_Icc
    have hiY : Integrable (fun x ↦ Y x t ω) μ_x :=
      hcY.integrableOn_compact isCompact_Icc
    have habs_le : |I_n n ω - J_lim ω| ≤
        ∫ x, |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂μ_x := by
      dsimp [I_n, J_lim]
      rw [← integral_sub hiA hiY]
      exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (.of_forall fun _ ↦ Real.norm_eq_abs _)))
    refine (ENNReal.ofReal_le_ofReal habs_le).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal (hiA.sub hiY).norm
      (.of_forall fun _ ↦ abs_nonneg _)
  have hprod_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω,
      (∫⁻ x, ENNReal.ofReal |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂μ_x) ∂P)
      atTop (𝓝 0) := by
    have hswap (n : ℕ) : (∫⁻ ω,
        (∫⁻ x, ENNReal.ofReal |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂μ_x) ∂P) =
        ∫⁻ x, (∫⁻ ω, ENNReal.ofReal |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P)
          ∂μ_x :=
      lintegral_lintegral_swap (hae_meas_diff n)
    simp_rw [hswap]
    have hinner_eq (n : ℕ) (x : ℝ) :
        (∫⁻ ω, ENNReal.ofReal |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P) =
        ENNReal.ofReal (∫ ω, |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P) := by
      have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      have hm := (aestronglyMeasurable_tanakaSmoothOcc (P := P) hW_cont hW_meas hε x t).sub
        (hY_meas x t).aestronglyMeasurable
      exact (ofReal_integral_eq_lintegral_ofReal (l1_of_sq hm (hY_sq_int n x t)).1
        (.of_forall fun _ ↦ abs_nonneg _)).symm
    simp_rw [hinner_eq]
    have hdom_x (n : ℕ) (x : ℝ) :
        ENNReal.ofReal (∫ ω, |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P) ≤
          ENNReal.ofReal (33 + 8 * (t : ℝ)) := by
      have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      have hm := (aestronglyMeasurable_tanakaSmoothOcc (P := P) hW_cont hW_meas hε x t).sub
        (hY_meas x t).aestronglyMeasurable
      have hle_1 := (l1_of_sq hm (hY_sq_int n x t)).2
      have hle_2 := hY_sq_le n x t
      dsimp only [Pi.sub_apply] at hle_1
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmeas_x (n : ℕ) : AEMeasurable (fun x : ℝ ↦
        ENNReal.ofReal (∫ ω, |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P)) μ_x := by
      simpa only [← hinner_eq n] using (hae_meas_diff n).lintegral_prod_left
    have hpt_x : ∀ᵐ x ∂μ_x, Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (∫ ω, |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P))
        atTop (𝓝 0) := .of_forall fun x ↦ by
      have hm : ∀ n, AEStronglyMeasurable
          (fun ω ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) P := fun n ↦
        (aestronglyMeasurable_tanakaSmoothOcc hW_cont hW_meas (by positivity) x t).sub
          (hY_meas x t).aestronglyMeasurable
      exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_l1_of_tendsto_sq hm (fun n ↦ hY_sq_int n x t) (hY_sq_lim x t))
    have hdom_lt : (∫⁻ _ : ℝ, ENNReal.ofReal (33 + 8 * (t : ℝ)) ∂μ_x) ≠ ⊤ := by
      simp [ENNReal.mul_eq_top, measure_ne_top μ_x]
    exact lintegral_zero (μ := μ_x) ▸ tendsto_lintegral_of_dominated_convergence'
      (fun _ ↦ ENNReal.ofReal (33 + 8 * (t : ℝ))) hmeas_x
      (fun n ↦ .of_forall (hdom_x n)) hdom_lt (by simpa only [ENNReal.ofReal_zero] using hpt_x)
  have hIJ_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal |I_n n ω - J_lim ω| ∂P)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_lim
      (fun _ ↦ zero_le) (fun n ↦ lintegral_mono (hpt_le n))
  have hae_In (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal |I_n n ω - J_lim ω|) P := by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hIn_aem : AEStronglyMeasurable (I_n n) P := by
      let F : Ω → C(ℝ, ℝ) := fun ω ↦
        ⟨fun x ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω,
          continuous_tanakaSmoothOcc_left (hW_cont ω) hε t⟩
      have hF_aem : AEMeasurable F P :=
        (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
          (aestronglyMeasurable_tanakaSmoothOcc hW_cont hW_meas hε x t).aemeasurable
      have h_un : AEMeasurable (fun p : Ω × ℝ ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) p.2 t p.1)
          (P.prod μ_x) :=
        continuous_eval.measurable.comp_aemeasurable
          ((hF_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
            measurable_snd.aemeasurable)
      exact h_un.aestronglyMeasurable.integral_prod_right'
    have hJ_aem : AEStronglyMeasurable J_lim P := by
      let G : Ω → C(ℝ, ℝ) := fun ω ↦
        ⟨fun x ↦ Y x t ω, (hY_cont ω).comp (continuous_id.prodMk continuous_const)⟩
      have hG_m : Measurable G :=
        (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦ hY_meas x t
      have h_un : Measurable (fun p : Ω × ℝ ↦ Y p.2 t p.1) :=
        continuous_eval.measurable.comp ((hG_m.comp measurable_fst).prodMk measurable_snd)
      exact (h_un.stronglyMeasurable.integral_prod_right' (ν := μ_x)).aestronglyMeasurable
    exact (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp_aemeasurable
      (hIn_aem.sub hJ_aem).aemeasurable
  have hO_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal |O_occ ω - J_lim ω|) P := by
    have hpt_lim : ∀ ω, Tendsto (fun n ↦ ENNReal.ofReal |I_n n ω - J_lim ω|) atTop
        (𝓝 (ENNReal.ofReal |O_occ ω - J_lim ω|)) := fun ω ↦
      (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
        ((tendsto_setIntegral_tanakaSmoothOcc_dyadic (hW_cont ω) hab t).sub tendsto_const_nhds)
    exact aemeasurable_of_tendsto_metrizable_ae atTop hae_In (.of_forall hpt_lim)
  have hfatou : ∫⁻ ω, ENNReal.ofReal |O_occ ω - J_lim ω| ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    have hpt_liminf : ∀ ω, ENNReal.ofReal |O_occ ω - J_lim ω| =
        liminf (fun n ↦ ENNReal.ofReal |I_n n ω - J_lim ω|) atTop := fun ω ↦
      (((ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
        ((tendsto_setIntegral_tanakaSmoothOcc_dyadic (hW_cont ω) hab t).sub
          tendsto_const_nhds)).liminf_eq).symm
    calc ∫⁻ ω, ENNReal.ofReal |O_occ ω - J_lim ω| ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal |I_n n ω - J_lim ω|) atTop ∂P :=
          lintegral_congr hpt_liminf
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal |I_n n ω - J_lim ω| ∂P) atTop :=
          lintegral_liminf_le' hae_In
      _ = 0 := hIJ_lim.liminf_eq
  have hae0 := (lintegral_eq_zero_iff' hO_aem).mp hfatou
  filter_upwards [hae0] with ω hω
  have hle0 : |O_occ ω - J_lim ω| ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

private lemma hasOccupationDensity_of_rat_rect {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    {L : ℝ → StieltjesFunction ℝ≥0} {ω : Ω}
    (hW_cont : Continuous (W · ω))
    (hL0 : ∀ x, L x 0 = 0)
    (hL_cont : Continuous (fun p : ℝ × ℝ≥0 ↦ L p.1 p.2))
    (hL_supp : ∀ x : ℝ, ∀ u v : ℝ≥0, u ≤ v →
      (∀ s ∈ Icc u v, W s ω ≠ x) → L x v = L x u)
    (h_rat : ∀ (q₁ q₂ : ℚ) (r : ℚ), (q₁ : ℝ) ≤ (q₂ : ℝ) → 0 ≤ (r : ℝ) →
      ∫ s in Ioc 0 (r : ℝ).toNNReal,
        (Ioc (q₁ : ℝ) (q₂ : ℝ)).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume =
      ∫ x in Icc (q₁ : ℝ) (q₂ : ℝ), L x (r : ℝ).toNNReal ∂volume)
    (g : ℝ≥0 × ℝ → ℝ≥0∞) (hg : Measurable g) (t : ℝ≥0) :
    ∫⁻ s in Icc 0 t, g (s, W s ω) ∂nnRealIdStieltjes.measure =
      ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure) ∂volume := by
  have hL_nn (x : ℝ) (u : ℝ≥0) : 0 ≤ L x u := hL0 x ▸ (L x).mono zero_le
  have h_cpt (T : ℝ≥0) : ∃ K : ℝ, 0 ≤ K ∧ (∀ s ∈ Icc 0 T, |W s ω| ≤ K) ∧
      ∀ x : ℝ, K < |x| → ∀ u ≤ T, L x u = 0 := by
    obtain ⟨sₘ, _, hsₘ⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)) (hW_cont.abs.continuousOn)
    refine ⟨|W sₘ ω|, abs_nonneg _, fun s hs ↦ hsₘ hs, fun x hx u hu ↦ ?_⟩
    rw [hL_supp x 0 u zero_le fun s hs heq ↦ ?_, hL0 x]
    have hle : |W s ω| ≤ |W sₘ ω| := hsₘ ⟨zero_le, hs.2.trans hu⟩
    rw [heq] at hle; linarith
  -- Step 1: upgrade rational `(q₁, q₂]` to `(q₁, q₂)` for rational `r ≥ 0`
  have h_rat_Ioo : ∀ (q₁ q₂ : ℚ) (r : ℚ), 0 ≤ (r : ℝ) →
      (nnvolume.restrict (Ioc 0 (r : ℝ).toNNReal)) {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} =
      ∫⁻ x in Ioo (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L x (r : ℝ).toNNReal) ∂volume := by
    intro q₁ q₂ r hr
    let u : ℝ≥0 := (r : ℝ).toNNReal
    rcases le_or_gt (q₂ : ℝ) (q₁ : ℝ) with hle | hlt
    · simp [Ioo_eq_empty (not_lt.mpr hle)]
    · let p_k : ℕ → ℚ := fun k ↦ q₂ - (q₂ - q₁) / (k + 2)
      have hp_lt (k : ℕ) : (q₁ : ℝ) < (p_k k : ℝ) ∧ (p_k k : ℝ) < (q₂ : ℝ) := by
        dsimp [p_k]; push_cast
        have hdiv_pos : 0 < ((q₂ : ℝ) - q₁) / ((k : ℝ) + 2) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        have hdiv_lt : ((q₂ : ℝ) - q₁) / ((k : ℝ) + 2) < (q₂ : ℝ) - q₁ :=
          div_lt_self (sub_pos.mpr hlt) (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hp_mono : Monotone (fun k ↦ (p_k k : ℝ)) := fun i j hij ↦ by
        dsimp [p_k]; push_cast
        have : ((q₂ : ℝ) - q₁) / ((j : ℝ) + 2) ≤ ((q₂ : ℝ) - q₁) / ((i : ℝ) + 2) := by gcongr
        linarith
      have hunion_Ioo : (⋃ k : ℕ, Ioc (q₁ : ℝ) (p_k k : ℝ)) = Ioo (q₁ : ℝ) (q₂ : ℝ) := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioo]
        refine ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨hk1, hk2.trans_lt (hp_lt k).2⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
        have hlim : Tendsto (fun k : ℕ ↦ (p_k k : ℝ)) atTop (𝓝 (q₂ : ℝ)) := by
          dsimp [p_k]; push_cast
          have h0 : Tendsto (fun k : ℕ ↦ ((q₂ : ℝ) - q₁) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
            simpa [div_eq_mul_inv] using this.const_mul ((q₂ : ℝ) - q₁)
          simpa using tendsto_const_nhds.sub h0
        obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).1 x hx2).exists
        exact ⟨k, hx1, hk.le⟩
      have h_step (k : ℕ) :
          (nnvolume.restrict (Ioc 0 u)) {s | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} =
          ∫⁻ x in Ioc (q₁ : ℝ) (p_k k : ℝ), ENNReal.ofReal (L x u) ∂volume := by
        have hreal := h_rat q₁ (p_k k) r (hp_lt k).1.le hr
        have hfin_u : nnvolume (Ioc 0 u) ≠ ⊤ := by rw [nnvolume_Ioc_eq]; exact ENNReal.ofReal_ne_top
        have hms_pre : MeasurableSet {s : ℝ≥0 | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} :=
          measurableSet_Ioc.preimage hW_cont.measurable
        have hlhs_eq : ENNReal.ofReal
            (∫ s in Ioc 0 u, (Ioc (q₁ : ℝ) (p_k k : ℝ)).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume) =
            (nnvolume.restrict (Ioc 0 u)) {s | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} := by
          have hint_ind : Integrable
              (fun s ↦ (Ioc (q₁ : ℝ) (p_k k : ℝ)).indicator (1 : ℝ → ℝ) (W s ω))
              (nnvolume.restrict (Ioc 0 u)) :=
            Integrable.mono' (integrableOn_const (hs := hfin_u) (C := 1))
              (((measurable_const.indicator measurableSet_Ioc).comp
                hW_cont.measurable).aestronglyMeasurable)
              (.of_forall fun s ↦ by
                by_cases h : W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)
                · rw [indicator_of_mem h]; simp
                · rw [indicator_of_notMem h]; simp)
          rw [ofReal_integral_eq_lintegral_ofReal hint_ind
            (.of_forall fun s ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _),
            ← lintegral_indicator_one hms_pre]
          refine lintegral_congr fun s ↦ ?_
          by_cases h : W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)
          · have hm : s ∈ {s | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} := h
            rw [indicator_of_mem h, indicator_of_mem hm]; simp
          · have hm : s ∉ {s | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} := h
            rw [indicator_of_notMem h, indicator_of_notMem hm]; simp
        have hrhs_eq : ENNReal.ofReal (∫ x in Icc (q₁ : ℝ) (p_k k : ℝ), L x u ∂volume) =
            ∫⁻ x in Ioc (q₁ : ℝ) (p_k k : ℝ), ENNReal.ofReal (L x u) ∂volume := by
          have hint_L : Integrable (fun x ↦ L x u)
              (volume.restrict (Icc (q₁ : ℝ) (p_k k : ℝ))) :=
            (hL_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
              |>.integrableOn_compact isCompact_Icc
          rw [ofReal_integral_eq_lintegral_ofReal hint_L (.of_forall fun x ↦ hL_nn x u),
            restrict_Ioc_eq_restrict_Icc]
        rw [← hlhs_eq, hreal, hrhs_eq]
      have hlhs_u : (nnvolume.restrict (Ioc 0 u)) {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} =
          ⨆ k, (nnvolume.restrict (Ioc 0 u)) {s | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} := by
        have hpre : {s : ℝ≥0 | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} =
            ⋃ k, {s : ℝ≥0 | W s ω ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)} := by
          ext s; simp only [mem_ofPred_eq, ← hunion_Ioo, mem_iUnion]
        rw [hpre]
        exact Monotone.measure_iUnion fun i j hij s hs ↦
          ⟨hs.1, hs.2.trans (hp_mono hij)⟩
      have hrhs_u : ∫⁻ x in Ioo (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L x u) ∂volume =
          ⨆ k, ∫⁻ x in Ioc (q₁ : ℝ) (p_k k : ℝ), ENNReal.ofReal (L x u) ∂volume := by
        let fk (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
          (Ioc (q₁ : ℝ) (p_k k : ℝ)).indicator (fun y ↦ ENNReal.ofReal (L y u)) x
        have hfk_meas (k : ℕ) : Measurable (fk k) :=
          ((hL_cont.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal)
            |>.indicator measurableSet_Ioc
        have hfk_mono : Monotone fk := fun i j hij x ↦ by
          dsimp [fk]
          by_cases hi : x ∈ Ioc (q₁ : ℝ) (p_k i : ℝ)
          · have hj : x ∈ Ioc (q₁ : ℝ) (p_k j : ℝ) := ⟨hi.1, hi.2.trans (hp_mono hij)⟩
            rw [indicator_of_mem hi, indicator_of_mem hj]
          · rw [indicator_of_notMem hi]; exact zero_le
        have hfk_sup (x : ℝ) : ⨆ k, fk k x =
            (Ioo (q₁ : ℝ) (q₂ : ℝ)).indicator (fun y ↦ ENNReal.ofReal (L y u)) x := by
          rw [← hunion_Ioo]
          by_cases hx : x ∈ ⋃ k, Ioc (q₁ : ℝ) (p_k k : ℝ)
          · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx
            rw [indicator_of_mem hx]
            refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ ?_)
            · dsimp [fk]
              by_cases hk : x ∈ Ioc (q₁ : ℝ) (p_k k : ℝ)
              · rw [indicator_of_mem hk]
              · rw [indicator_of_notMem hk]; exact zero_le
            · dsimp [fk]; rw [indicator_of_mem hk₀]
          · rw [indicator_of_notMem hx]
            refine le_antisymm (iSup_le fun k ↦ ?_) zero_le
            dsimp [fk]
            rw [indicator_of_notMem fun hk ↦ hx (mem_iUnion.mpr ⟨k, hk⟩)]
        simp_rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc,
          ← hfk_sup]
        exact lintegral_iSup hfk_meas hfk_mono
      rw [hlhs_u, hrhs_u]
      exact iSup_congr h_step
  -- Step 2: upgrade from rational `r ≥ 0` to arbitrary `u : ℝ≥0` via `r_k ↓ u`
  have h_real_Ioo : ∀ (q₁ q₂ : ℚ) (u : ℝ≥0),
      (nnvolume.restrict (Ioc 0 u)) {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} =
      ∫⁻ x in Ioo (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L x u) ∂volume := by
    intro q₁ q₂ u
    have hex_r (k : ℕ) : ∃ r : ℚ, (u : ℝ) + 1 / ((k : ℝ) + 2) < (r : ℝ) ∧
        (r : ℝ) < (u : ℝ) + 1 / ((k : ℝ) + 1) := by
      refine exists_rat_btwn ?_
      have : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    choose r_k hr_k using hex_r
    let u_k : ℕ → ℝ≥0 := fun k ↦ (r_k k : ℝ).toNNReal
    have hr_nn (k : ℕ) : 0 ≤ (r_k k : ℝ) := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith [u.coe_nonneg, (hr_k k).1]
    have hu_lt (k : ℕ) : u < u_k k := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hr_nn k)]
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith [(hr_k k).1]
    have hu_anti : Antitone u_k := by
      refine antitone_nat_of_succ_le fun k ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hr_nn (k + 1)),
        Real.coe_toNNReal _ (hr_nn k)]
      have h1 := (hr_k (k + 1)).2
      have h2 := (hr_k k).1
      push_cast at h1
      have heq_den : (u : ℝ) + 1 / ((k : ℝ) + 1 + 1) = (u : ℝ) + 1 / ((k : ℝ) + 2) := by ring
      rw [heq_den] at h1
      linarith
    have hu_lim : Tendsto u_k atTop (𝓝 u) := by
      rw [← NNReal.tendsto_coe]
      have hhi : Tendsto (fun k : ℕ ↦ (u : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
        have h0 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using tendsto_const_nhds.add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun k ↦ NNReal.coe_le_coe.mpr (hu_lt k).le) fun k ↦ ?_
      rw [Real.coe_toNNReal _ (hr_nn k)]
      exact (hr_k k).2.le
    have hinter_u : (⋂ k : ℕ, Ioc (0 : ℝ≥0) (u_k k)) = Ioc 0 u := by
      ext s; simp only [mem_iInter, mem_Ioc]
      refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hs0, hsu⟩ k ↦ ⟨hs0, hsu.trans (hu_lt k).le⟩⟩
      exact ge_of_tendsto hu_lim (Eventually.of_forall fun k ↦ (h k).2)
    let A : Set ℝ≥0 := {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)}
    have hA_ms : MeasurableSet A := measurableSet_Ioo.preimage hW_cont.measurable
    have hlhs_lim : Tendsto (fun k ↦ (nnvolume.restrict (Ioc 0 (u_k k))) A) atTop
        (𝓝 ((nnvolume.restrict (Ioc 0 u)) A)) := by
      have hrew (v : ℝ≥0) : (nnvolume.restrict (Ioc 0 v)) A = nnvolume (A ∩ Ioc 0 v) :=
        Measure.restrict_apply hA_ms
      simp_rw [hrew]
      have hinter_A : A ∩ Ioc 0 u = ⋂ k, A ∩ Ioc 0 (u_k k) := by
        rw [← inter_iInter, hinter_u]
      rw [hinter_A]
      refine tendsto_measure_iInter_atTop
        (fun _ ↦ (hA_ms.inter measurableSet_Ioc).nullMeasurableSet)
        (fun _ _ hij ↦ inter_subset_inter_right A (Ioc_subset_Ioc_right (hu_anti hij)))
        ⟨0, ?_⟩
      refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
      rw [nnvolume_Ioc_eq]; exact ENNReal.ofReal_ne_top
    obtain ⟨K, _, _, hK_zero⟩ := h_cpt (u_k 0)
    have hrhs_lim : Tendsto
        (fun k ↦ ∫⁻ x in Ioo (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L x (u_k k)) ∂volume) atTop
        (𝓝 (∫⁻ x in Ioo (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L x u) ∂volume)) := by
      have hdom_int : ∫⁻ x in Ioo (q₁ : ℝ) (q₂ : ℝ),
          ENNReal.ofReal (L x (u_k 0)) ∂volume ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (subset_univ _))
        have hsupp_sub : (fun x : ℝ ↦ ENNReal.ofReal (L x (u_k 0))) =
            (Icc (-K) K).indicator (fun x ↦ ENNReal.ofReal (L x (u_k 0))) := by
          ext x
          by_cases hx : x ∈ Icc (-K) K
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]
            have hgt : K < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
            rw [hK_zero x hgt (u_k 0) le_rfl, ENNReal.ofReal_zero]
        rw [Measure.restrict_univ, hsupp_sub, lintegral_indicator measurableSet_Icc]
        have hint_K : Integrable (fun x ↦ L x (u_k 0)) (volume.restrict (Icc (-K) K)) :=
          (hL_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
            |>.integrableOn_compact isCompact_Icc
        rw [← ofReal_integral_eq_lintegral_ofReal hint_K (.of_forall fun x ↦ hL_nn x _)]
        exact ENNReal.ofReal_ne_top
      refine tendsto_lintegral_of_dominated_convergence
        (fun x ↦ ENNReal.ofReal (L x (u_k 0)))
        (fun _ ↦ (hL_cont.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal)
        (fun k ↦ .of_forall fun x ↦ ENNReal.ofReal_le_ofReal
          ((L x).mono (hu_anti (Nat.zero_le k))))
        hdom_int
        (.of_forall fun x ↦ (ENNReal.continuous_ofReal.tendsto _).comp
          ((hL_cont.comp (continuous_const.prodMk continuous_id)).tendsto u |>.comp hu_lim))
    exact tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr fun k ↦ (h_rat_Ioo q₁ q₂ (r_k k) (hr_nn k)).symm)
  -- Step 3: total mass identity on `univ` at horizon `t`
  obtain ⟨K, _, hW_K, hL_K⟩ := h_cpt t
  have h_univ : ∫⁻ a : ℝ, (L a).measure (Icc 0 t) ∂volume = ENNReal.ofReal (t : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt K
    let q : ℚ := (m : ℚ) + 1
    have hqK : K < (q : ℝ) := by dsimp [q]; push_cast; linarith
    have h1 := h_real_Ioo (-q) q t
    have hlhs_all : (nnvolume.restrict (Ioc 0 t)) {s | W s ω ∈ Ioo ((-q : ℚ) : ℝ) (q : ℝ)} =
        ENNReal.ofReal (t : ℝ) := by
      have hsub : Ioc (0 : ℝ≥0) t ⊆ {s | W s ω ∈ Ioo ((-q : ℚ) : ℝ) (q : ℝ)} := fun s hs ↦ by
        have habs := (hW_K s ⟨zero_le, hs.2⟩).trans_lt hqK
        simp only [mem_ofPred_eq, Rat.cast_neg]
        exact abs_lt.mp habs
      have hms_q : MeasurableSet {s : ℝ≥0 | W s ω ∈ Ioo ((-q : ℚ) : ℝ) (q : ℝ)} :=
        measurableSet_Ioo.preimage hW_cont.measurable
      rw [Measure.restrict_apply hms_q,
        inter_eq_right.mpr hsub, nnvolume_Ioc_eq, NNReal.coe_zero, sub_zero]
    have hrhs_all : ∫⁻ x in Ioo ((-q : ℚ) : ℝ) (q : ℝ), ENNReal.ofReal (L x t) ∂volume =
        ∫⁻ a : ℝ, (L a).measure (Icc 0 t) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun a ↦ ?_
      have hmeas_a : (L a).measure (Icc 0 t) = ENNReal.ofReal (L a t) := by
        have hbot : IsBot (0 : ℝ≥0) := isBot_bot
        rw [StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot, hL0 a, sub_zero]
      rw [hmeas_a]
      by_cases ha : a ∈ Ioo ((-q : ℚ) : ℝ) (q : ℝ)
      · rw [indicator_of_mem ha]
      · rw [indicator_of_notMem ha]
        have hgt : K < |a| := by
          by_contra hle; push Not at hle
          apply ha
          simp only [Rat.cast_neg]
          exact abs_lt.mp (hle.trans_lt hqK)
        rw [hL_K a hgt t le_rfl, ENNReal.ofReal_zero]
    rw [← hrhs_all, ← h1, hlhs_all]
  -- Step 4: π-λ induction on `MeasurableSpace (ℝ≥0 × ℝ)`
  have hL_meas_a (s : ℝ≥0) : Measurable (fun a : ℝ ↦ L a s) :=
    (hL_cont.comp (continuous_id.prodMk continuous_const)).measurable
  let P_set (S : Set (ℝ≥0 × ℝ)) : Prop :=
    ∫⁻ s in Icc 0 t, S.indicator 1 (s, W s ω) ∂nnRealIdStieltjes.measure =
      ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, S.indicator 1 (s, a) ∂(L a).measure) ∂volume
  have h_all_sets : ∀ S, MeasurableSet S → P_set S := by
    let C_nn : Set (Set ℝ≥0) := range (Iic : ℝ≥0 → Set ℝ≥0)
    let D_rat : Set (Set ℝ) := {B | ∃ q₁ q₂ : ℚ, B = Ioo (q₁ : ℝ) (q₂ : ℝ)}
    have hgen_C : (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom C_nn := by
      rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
    have hgen_D : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom D_rat := by
      rw [BorelSpace.measurable_eq (α := ℝ)]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rw [Real.borel_eq_generateFrom_Ioo_rat]
        refine MeasurableSpace.generateFrom_mono fun B hB ↦ ?_
        simp only [mem_iUnion, mem_singleton_iff] at hB
        rcases hB with ⟨q₁, q₂, _, rfl⟩
        exact ⟨q₁, q₂, rfl⟩
      · rintro _ ⟨q₁, q₂, rfl⟩
        rw [← BorelSpace.measurable_eq (α := ℝ)]; exact measurableSet_Ioo
    have hspan_C : IsCountablySpanning C_nn :=
      ⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun n ↦ ⟨n, rfl⟩, by
        ext s; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge s⟩
    have hspan_D : IsCountablySpanning D_rat :=
      ⟨fun n : ℕ ↦ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        fun n ↦ ⟨-((n : ℚ) + 1), (n : ℚ) + 1, by push_cast; rfl⟩, by
          ext x; simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_gt |x|
          have habs := abs_lt.mp hn
          exact ⟨n, by linarith [habs.1], by linarith [habs.2]⟩⟩
    have hgen_prod : (inferInstance : MeasurableSpace (ℝ≥0 × ℝ)) =
        MeasurableSpace.generateFrom (image2 (· ×ˢ ·) C_nn D_rat) := by
      change @Prod.instMeasurableSpace ℝ≥0 ℝ inferInstance inferInstance = _
      rw [hgen_C, hgen_D, generateFrom_prod_eq hspan_C hspan_D]
    have hpi : IsPiSystem (image2 (· ×ˢ ·) C_nn D_rat) := by
      rintro _ ⟨_, ⟨r₁, rfl⟩, _, ⟨q₁, q₂, rfl⟩, rfl⟩
        _ ⟨_, ⟨r₂, rfl⟩, _, ⟨p₁, p₂, rfl⟩, rfl⟩ _
      refine ⟨Iic (min r₁ r₂), ⟨min r₁ r₂, rfl⟩,
        Ioo ((max q₁ p₁ : ℚ) : ℝ) ((min q₂ p₂ : ℚ) : ℝ), ⟨max q₁ p₁, min q₂ p₂, rfl⟩, ?_⟩
      rw [prod_inter_prod, Iic_inter_Iic, Ioo_inter_Ioo, Rat.cast_max, Rat.cast_min]
    intro S hS
    refine MeasurableSpace.induction_on_inter hgen_prod hpi ?_ ?_ ?_ ?_ S hS
    · dsimp [P_set]; simp
    · rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨q₁, q₂, rfl⟩, rfl⟩
      dsimp [P_set]
      have hid_ioc :
          nnRealIdStieltjes.measure.restrict (Icc 0 t) = nnvolume.restrict (Ioc 0 t) := by
        have hzero : nnRealIdStieltjes.measure ({0} : Set ℝ≥0) = 0 := by
          have hbot : IsBot (0 : ℝ≥0) := isBot_bot
          rw [StieltjesFunction.measure_singleton, leftLim_eq_of_isBot hbot, sub_self,
            ENNReal.ofReal_zero]
        have hdiff : Icc (0 : ℝ≥0) t \ Ioc 0 t ⊆ {0} := fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1.1 with rfl | hpos
          · rfl
          · exact absurd ⟨hpos, hs.1.2⟩ hs.2
        have h1 : nnRealIdStieltjes.measure.restrict (Icc 0 t) =
            nnRealIdStieltjes.measure.restrict (Ioc 0 t) :=
          Measure.restrict_congr_set (ae_eq_set.mpr
            ⟨measure_mono_null hdiff hzero,
              by rw [sdiff_eq_empty.mpr Ioc_subset_Icc_self, measure_empty]⟩)
        rw [h1, nnRealIdStieltjes_measure_eq_comap, nnvolume_def]
      rw [hid_ioc]
      have hlhs_r : ∫⁻ s in Ioc 0 t,
          (Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ)).indicator 1 (s, W s ω) ∂nnvolume =
          (nnvolume.restrict (Ioc 0 (min r t))) {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} := by
        have hms_A : MeasurableSet {s : ℝ≥0 | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} :=
          measurableSet_Ioo.preimage hW_cont.measurable
        have hind_s : (fun s : ℝ≥0 ↦
            (Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, W s ω)) =
            (Iic r ∩ {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)}).indicator 1 := by
          ext s
          by_cases h : s ≤ r ∧ W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)
          · have h1 : (s, W s ω) ∈ Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ) := h
            have h2 : s ∈ Iic r ∩ {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} := h
            rw [indicator_of_mem h1, indicator_of_mem h2]; rfl
          · have h1 : (s, W s ω) ∉ Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ) := h
            have h2 : s ∉ Iic r ∩ {s | W s ω ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)} := h
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
        rw [hind_s, lintegral_indicator_one (measurableSet_Iic.inter hms_A),
          Measure.restrict_apply (measurableSet_Iic.inter hms_A),
          Measure.restrict_apply hms_A]
        congr 1; ext s; simp [and_assoc, and_left_comm]
      have hrhs_r : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t,
          (Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ)).indicator 1 (s, a) ∂(L a).measure) ∂volume =
          ∫⁻ a in Ioo (q₁ : ℝ) (q₂ : ℝ), ENNReal.ofReal (L a (min r t)) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun a ↦ ?_
        by_cases ha : a ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)
        · rw [indicator_of_mem ha]
          have hind_a : (fun s : ℝ≥0 ↦
              (Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a)) =
              (Iic r).indicator 1 := by
            ext s; by_cases hs : s ≤ r
            · have h1 : (s, a) ∈ Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ) := ⟨hs, ha⟩
              rw [indicator_of_mem h1, indicator_of_mem (mem_Iic.mpr hs)]; rfl
            · have h1 : (s, a) ∉ Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ) := fun h ↦ hs h.1
              rw [indicator_of_notMem h1, indicator_of_notMem hs]
          rw [hind_a, lintegral_indicator_one measurableSet_Iic,
            Measure.restrict_apply measurableSet_Iic]
          have hinter : Iic r ∩ Icc 0 t = Icc 0 (min r t) := by ext s; simp [and_comm]
          have hbot : IsBot (0 : ℝ≥0) := isBot_bot
          rw [hinter, StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot, hL0 a, sub_zero]
        · rw [indicator_of_notMem ha]
          have hind_0 : (fun s : ℝ≥0 ↦
              (Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a)) = 0 := by
            ext s
            have hnot : (s, a) ∉ Iic r ×ˢ Ioo (q₁ : ℝ) (q₂ : ℝ) := fun h ↦ ha h.2
            exact indicator_of_notMem hnot _
          rw [hind_0]; exact lintegral_zero
      rw [hlhs_r, hrhs_r, h_real_Ioo q₁ q₂ (min r t)]
    · intro u hu hPu
      dsimp [P_set] at hPu ⊢
      have hlhs_tot : (∫⁻ s in Icc 0 t, uᶜ.indicator 1 (s, W s ω) ∂nnRealIdStieltjes.measure) +
          (∫⁻ s in Icc 0 t, u.indicator 1 (s, W s ω) ∂nnRealIdStieltjes.measure) =
          ENNReal.ofReal (t : ℝ) := by
        have hm1 : Measurable (fun s ↦ uᶜ.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, W s ω)) :=
          (measurable_const.indicator hu.compl).comp (measurable_id.prodMk hW_cont.measurable)
        rw [← lintegral_add_left hm1]
        have hsum : (fun s ↦ uᶜ.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, W s ω) +
            u.indicator 1 (s, W s ω)) = fun _ ↦ 1 := funext fun s ↦ by
          by_cases hs : (s, W s ω) ∈ u <;> simp [hs]
        have hbot : IsBot (0 : ℝ≥0) := isBot_bot
        rw [hsum, lintegral_const, Measure.restrict_apply_univ,
          StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot, nnRealIdStieltjes_apply,
          nnRealIdStieltjes_apply, NNReal.coe_zero, sub_zero, one_mul]
      have hrhs_tot : (∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, uᶜ.indicator 1 (s, a) ∂(L a).measure) ∂volume) +
          (∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, u.indicator 1 (s, a) ∂(L a).measure) ∂volume) =
          ENNReal.ofReal (t : ℝ) := by
        have hm_uc : Measurable (fun a : ℝ ↦
            ∫⁻ s in Icc 0 t, uᶜ.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a) ∂(L a).measure) :=
          measurable_lintegral_stieltjes_Icc hL_meas_a t (measurable_const.indicator hu.compl)
        rw [← lintegral_add_left hm_uc, ← h_univ]
        refine lintegral_congr fun a ↦ ?_
        have hma : Measurable (fun s : ℝ≥0 ↦ uᶜ.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a)) :=
          (measurable_const.indicator hu.compl).comp (measurable_id.prodMk measurable_const)
        rw [← lintegral_add_left hma]
        have hsum : (fun s : ℝ≥0 ↦ uᶜ.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a) +
            u.indicator 1 (s, a)) = fun _ ↦ 1 := funext fun s ↦ by
          by_cases hs : (s, a) ∈ u <;> simp [hs]
        rw [hsum, lintegral_const, Measure.restrict_apply_univ, one_mul]
      have hfin_u : (∫⁻ s in Icc 0 t, u.indicator 1 (s, W s ω) ∂nnRealIdStieltjes.measure) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by rw [← hlhs_tot]; exact le_add_self)
      rw [← hPu] at hrhs_tot
      exact (ENNReal.add_left_inj hfin_u).mp (hlhs_tot.trans hrhs_tot.symm)
    · intro f hdisj hf hPf
      dsimp [P_set] at hPf ⊢
      have hsum_ind : ∀ p : ℝ≥0 × ℝ,
          (⋃ n, f n).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) p = ∑' n, (f n).indicator 1 p := fun p ↦ by
        by_cases hp : p ∈ ⋃ n, f n
        · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hp
          rw [indicator_of_mem hp, tsum_eq_single n₀]
          · rw [indicator_of_mem hn₀]
          · intro m hm; exact indicator_of_notMem (fun hpm ↦
              Set.disjoint_left.mp (hdisj hm.symm) hn₀ hpm) _
        · rw [indicator_of_notMem hp]
          have h0 : ∀ n, (f n).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) p = 0 := fun n ↦
            indicator_of_notMem (fun hpn ↦ hp (mem_iUnion.mpr ⟨n, hpn⟩)) _
          simp [h0]
      simp_rw [hsum_ind]
      have hm_lhs (n : ℕ) : AEMeasurable
          (fun s : ℝ≥0 ↦ (f n).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, W s ω))
          (nnRealIdStieltjes.measure.restrict (Icc 0 t)) :=
        ((measurable_const.indicator (hf n)).comp
          (measurable_id.prodMk hW_cont.measurable)).aemeasurable
      rw [lintegral_tsum hm_lhs]
      have hinner_tsum (a : ℝ) :
          (∫⁻ s in Icc 0 t, (∑' n, (f n).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a)) ∂(L a).measure) =
          ∑' n, ∫⁻ s in Icc 0 t, (f n).indicator 1 (s, a) ∂(L a).measure := by
        have hm_in (n : ℕ) : AEMeasurable
            (fun s : ℝ≥0 ↦ (f n).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a))
            ((L a).measure.restrict (Icc 0 t)) :=
          ((measurable_const.indicator (hf n)).comp
            (measurable_id.prodMk measurable_const)).aemeasurable
        exact lintegral_tsum hm_in
      simp_rw [hinner_tsum]
      have hm_st_f (n : ℕ) : Measurable
          (fun a : ℝ ↦ ∫⁻ s in Icc 0 t, (f n).indicator 1 (s, a) ∂(L a).measure) :=
        measurable_lintegral_stieltjes_Icc hL_meas_a t
          (show Measurable (fun p : ℝ≥0 × ℝ ↦ (f n).indicator 1 p) from
            measurable_const.indicator (hf n))
      rw [lintegral_tsum fun n ↦ (hm_st_f n).aemeasurable]
      exact tsum_congr hPf
  -- Step 5: extend from indicators to arbitrary measurable `g : ℝ≥0 × ℝ → ℝ≥0∞`
  let F : ℕ → SimpleFunc (ℝ≥0 × ℝ) ℝ≥0∞ := SimpleFunc.eapprox g
  have hsup (p : ℝ≥0 × ℝ) : ⨆ n, F n p = g p := SimpleFunc.iSup_eapprox_apply hg p
  have hlhs_sup : ∫⁻ s in Icc 0 t, g (s, W s ω) ∂nnRealIdStieltjes.measure =
      ⨆ n, ∫⁻ s in Icc 0 t, F n (s, W s ω) ∂nnRealIdStieltjes.measure := by
    simp_rw [← hsup]
    exact lintegral_iSup (fun n ↦ (F n).measurable.comp (measurable_id.prodMk hW_cont.measurable))
      fun _ _ hij _ ↦ SimpleFunc.monotone_eapprox g hij _
  have hrhs_sup : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure) ∂volume =
      ⨆ n, ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, F n (s, a) ∂(L a).measure) ∂volume := by
    have hinner (a : ℝ) : (∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure) =
        ⨆ n, ∫⁻ s in Icc 0 t, F n (s, a) ∂(L a).measure := by
      simp_rw [← hsup]
      exact lintegral_iSup (fun n ↦ (F n).measurable.comp (measurable_id.prodMk measurable_const))
        fun _ _ hij _ ↦ SimpleFunc.monotone_eapprox g hij _
    simp_rw [hinner]
    exact lintegral_iSup
      (fun n ↦ measurable_lintegral_stieltjes_Icc hL_meas_a t (F n).measurable)
      fun _ _ hij _ ↦ lintegral_mono fun _ ↦ SimpleFunc.monotone_eapprox g hij _
  rw [hlhs_sup, hrhs_sup]
  refine iSup_congr fun n ↦ ?_
  refine SimpleFunc.induction (motive := fun f ↦
    ∫⁻ s in Icc 0 t, f (s, W s ω) ∂nnRealIdStieltjes.measure =
      ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, f (s, a) ∂(L a).measure) ∂volume) ?_ ?_ (F n)
  · intro c S hS
    have hpc (p : ℝ≥0 × ℝ) :
        ((SimpleFunc.const (ℝ≥0 × ℝ) c).piecewise S hS (SimpleFunc.const (ℝ≥0 × ℝ) 0)) p =
        c * S.indicator 1 p := by
      by_cases hp : p ∈ S <;> simp [hp]
    simp_rw [hpc]
    have hm_S : Measurable (fun s : ℝ≥0 ↦ S.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, W s ω)) :=
      (measurable_const.indicator hS).comp (measurable_id.prodMk hW_cont.measurable)
    rw [lintegral_const_mul c hm_S, h_all_sets S hS]
    have hinner_c (a : ℝ) :
        (∫⁻ s in Icc 0 t, c * S.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a) ∂(L a).measure) =
        c * ∫⁻ s in Icc 0 t, S.indicator 1 (s, a) ∂(L a).measure := by
      have hm_Sa : Measurable (fun s : ℝ≥0 ↦ S.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, a)) :=
        (measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)
      exact lintegral_const_mul c hm_Sa
    simp_rw [hinner_c]
    have hm_st_S : Measurable
        (fun a : ℝ ↦ ∫⁻ s in Icc 0 t, S.indicator 1 (s, a) ∂(L a).measure) :=
      measurable_lintegral_stieltjes_Icc hL_meas_a t
        (show Measurable (fun p : ℝ≥0 × ℝ ↦ S.indicator 1 p) from measurable_const.indicator hS)
    rw [← lintegral_const_mul c hm_st_S]
  · intro f₁ f₂ _ h₁ h₂
    simp only [FunLike.coe_add, Pi.add_apply]
    have hm_f₁ : Measurable (fun s : ℝ≥0 ↦ f₁ (s, W s ω)) :=
      f₁.measurable.comp (measurable_id.prodMk hW_cont.measurable)
    rw [lintegral_add_left hm_f₁, h₁, h₂,
      ← lintegral_add_left (measurable_lintegral_stieltjes_Icc hL_meas_a t f₁.measurable)]
    refine lintegral_congr fun a ↦ ?_
    have hm_f₁a : Measurable (fun s : ℝ≥0 ↦ f₁ (s, a)) :=
      f₁.measurable.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_add_left hm_f₁a _).symm

/-- **Trotter's existence theorem for Brownian local time**: every one-dimensional standard
Brownian motion `(B_t)_{t ≥ 0}` on `(Ω, P)` admits a jointly continuous occupation-density local
time `L : Ω → ℝ → StieltjesFunction ℝ≥0`. -/
theorem IsBrownianReal.exists_isBrownianLocalTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ L : Ω → ℝ → StieltjesFunction ℝ≥0, IsBrownianLocalTime P B L := by
  classical
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := hB.exists_clean_modification
  obtain ⟨Y, hY_meas, hY_cont, hY_sq_int, hY_sq_le, hY_sq_lim⟩ :=
    exists_tanakaModification hW_bm.toIsPreBrownianReal hW_cont hW_zero hW_meas
  have hA_l1 (x : ℝ) (t : ℝ≥0) :
      (∀ n, Integrable (fun ω ↦ |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω|) P) ∧
      Tendsto (fun n ↦ ∫ ω, |tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω| ∂P)
        atTop (𝓝 0) := by
    have hm (n : ℕ) : AEStronglyMeasurable
        (fun ω ↦ tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω - Y x t ω) P :=
      (aestronglyMeasurable_tanakaSmoothOcc hW_cont hW_meas (by positivity) x t).sub
        (hY_meas x t).aestronglyMeasurable
    exact ⟨fun n ↦ (l1_of_sq (hm n) (hY_sq_int n x t)).1,
      tendsto_l1_of_tendsto_sq hm (fun n ↦ hY_sq_int n x t) (hY_sq_lim x t)⟩
  -- 1. Initial vanishing `∀ᵐ ω, ∀ x, Y x 0 ω = 0`
  have hae_zero : ∀ᵐ ω ∂P, ∀ x : ℝ, Y x 0 ω = 0 := by
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, Y (q : ℝ) 0 ω = 0 :=
      ae_all_iff.mpr fun q ↦ ae_eq_zero_of_tendsto_l1
        (fun n ω ↦ tanakaSmoothOcc_zero W ((2 : ℝ)⁻¹ ^ n) q ω) (hA_l1 q 0).1 (hA_l1 q 0).2
    filter_upwards [hrat] with ω hω x
    exact DenseRange.induction_on Rat.denseRange_cast x
      (isClosed_eq ((hY_cont ω).comp (continuous_id.prodMk continuous_const)) continuous_const)
      hω
  -- 2. Time monotonicity `∀ᵐ ω, ∀ x, Monotone (fun t ↦ Y x t ω)`
  have hae_mono : ∀ᵐ ω ∂P, ∀ x : ℝ, Monotone (fun t : ℝ≥0 ↦ Y x t ω) := by
    have hrat : ∀ᵐ ω ∂P, ∀ (q r₁ r₂ : ℚ),
        (r₁ : ℝ).toNNReal ≤ (r₂ : ℝ).toNNReal →
          Y (q : ℝ) (r₁ : ℝ).toNNReal ω ≤ Y (q : ℝ) (r₂ : ℝ).toNNReal ω :=
      ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun r₁ ↦ ae_all_iff.mpr fun r₂ ↦ by
        by_cases hr : (r₁ : ℝ).toNNReal ≤ (r₂ : ℝ).toNNReal
        · exact (ae_le_of_tendsto_l1 (hY_meas q _) (hY_meas q _)
            (fun n ω ↦ tanakaSmoothOcc_mono (hW_cont ω)
              (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n) q hr)
            (hA_l1 q _).1 (hA_l1 q _).1 (hA_l1 q _).2 (hA_l1 q _).2).mono fun _ hω _ ↦ hω
        · exact .of_forall fun _ h ↦ absurd h hr
    filter_upwards [hrat] with ω hω x t₁ t₂ ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · have hex_q (k : ℕ) : ∃ q : ℚ, |(q : ℝ) - x| < 1 / ((k : ℝ) + 1) := by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (show x - 1 / ((k : ℝ) + 1) < x + 1 / ((k : ℝ) + 1) by
            have : 0 < 1 / ((k : ℝ) + 1) := by positivity
            linarith)
        exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      choose q_k hq_k using hex_q
      have hq_lim : Tendsto (fun k ↦ (q_k k : ℝ)) atTop (𝓝 x) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        filter_upwards [eventually_ge_atTop N] with k hk
        rw [Real.dist_eq]
        refine (hq_k k).trans ?_
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < ε * ((N : ℝ) + 1) := by
          have := (div_lt_iff₀ hε).mp hN; linarith
        nlinarith [(Nat.cast_le (α := ℝ)).mpr hk]
      have hex_r (k : ℕ) : ∃ r₁ r₂ : ℚ,
          (t₁ : ℝ) < (r₁ : ℝ) ∧ (r₁ : ℝ) < (t₁ : ℝ) + ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3) ∧
          (t₂ : ℝ) - ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3) < (r₂ : ℝ) ∧ (r₂ : ℝ) < (t₂ : ℝ) := by
        have hd : 0 < ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_rat_btwn (lt_add_of_pos_right (t₁ : ℝ) hd)
        obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_rat_btwn (sub_lt_self (t₂ : ℝ) hd)
        exact ⟨r₁, r₂, hr₁a, hr₁b, hr₂a, hr₂b⟩
      choose r₁_k r₂_k hr_k using hex_r
      have hr₁_nn (k : ℕ) : 0 ≤ (r₁_k k : ℝ) := t₁.coe_nonneg.trans (hr_k k).1.le
      have hr₁₂ (k : ℕ) : (r₁_k k : ℝ) ≤ (r₂_k k : ℝ) := by
        have hlt_coe : (t₁ : ℝ) < (t₂ : ℝ) := NNReal.coe_lt_coe.mpr hlt
        have hd : ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3) + ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3) ≤
            (t₂ : ℝ) - t₁ := by
          have h3 : 2 * (((t₂ : ℝ) - t₁) / ((k : ℝ) + 3)) ≤ (t₂ : ℝ) - t₁ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith
        linarith [(hr_k k).2.1, (hr_k k).2.2.1]
      have hr₂_nn (k : ℕ) : 0 ≤ (r₂_k k : ℝ) := (hr₁_nn k).trans (hr₁₂ k)
      have hr_le (k : ℕ) : (r₁_k k : ℝ).toNNReal ≤ (r₂_k k : ℝ).toNNReal :=
        Real.toNNReal_mono (hr₁₂ k)
      have hr₁_lim : Tendsto (fun k ↦ (r₁_k k : ℝ).toNNReal) atTop (𝓝 t₁) := by
        rw [← NNReal.tendsto_coe]
        have hhi : Tendsto (fun k : ℕ ↦ (t₁ : ℝ) + ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3))
            atTop (𝓝 (t₁ : ℝ)) := by
          have := (tendsto_add_atTop_iff_nat 3).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add (this.const_mul ((t₂ : ℝ) - t₁))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₁_nn k)]; exact (hr_k k).1.le)
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₁_nn k)]; exact (hr_k k).2.1.le)
      have hr₂_lim : Tendsto (fun k ↦ (r₂_k k : ℝ).toNNReal) atTop (𝓝 t₂) := by
        rw [← NNReal.tendsto_coe]
        have hlo : Tendsto (fun k : ℕ ↦ (t₂ : ℝ) - ((t₂ : ℝ) - t₁) / ((k : ℝ) + 3))
            atTop (𝓝 (t₂ : ℝ)) := by
          have := (tendsto_add_atTop_iff_nat 3).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (this.const_mul ((t₂ : ℝ) - t₁))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₂_nn k)]; exact (hr_k k).2.2.1.le)
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₂_nn k)]; exact (hr_k k).2.2.2.le)
      exact le_of_tendsto_of_tendsto
        ((hY_cont ω).tendsto (x, t₁) |>.comp (hq_lim.prodMk_nhds hr₁_lim))
        ((hY_cont ω).tendsto (x, t₂) |>.comp (hq_lim.prodMk_nhds hr₂_lim))
        (Eventually.of_forall fun k ↦ hω (q_k k) (r₁_k k) (r₂_k k) (hr_le k))
  -- 3. Excursion constancy `∀ᵐ ω, ∀ x u v, u ≤ v → (∀ s ∈ Icc u v, W s ω ≠ x) → Y x v ω = Y x u ω`
  have hae_supp : ∀ᵐ ω ∂P, ∀ x : ℝ, ∀ u v : ℝ≥0, u ≤ v →
      (∀ s ∈ Icc u v, W s ω ≠ x) → Y x v ω = Y x u ω := by
    let E_rat (q r₁ r₂ : ℚ) (m : ℕ) : Set Ω :=
      {ω | ∀ s ∈ Icc (r₁ : ℝ).toNNReal (r₂ : ℝ).toNNReal,
        1 / ((m : ℝ) + 1) ≤ |W s ω - q|}
    have hE_ms (q r₁ r₂ : ℚ) (m : ℕ) : MeasurableSet (E_rat q r₁ r₂ m) := by
      by_cases hr : (r₁ : ℝ).toNNReal ≤ (r₂ : ℝ).toNNReal
      · let t₁ := (r₁ : ℝ).toNNReal
        let t₂ := (r₂ : ℝ).toNNReal
        let clamp (p : ℚ) : ℝ≥0 := min (max (p : ℝ).toNNReal t₁) t₂
        have heq_inter : E_rat q r₁ r₂ m =
            ⋂ p : ℚ, {ω | 1 / ((m : ℝ) + 1) ≤ |W (clamp p) ω - q|} := by
          ext ω; simp only [E_rat, mem_iInter]; constructor
          · intro hω p
            exact hω (clamp p) ⟨le_min (le_max_right _ _) hr, min_le_right _ _⟩
          · intro hω s hs
            have hcl : IsClosed {u : ℝ≥0 | 1 / ((m : ℝ) + 1) ≤ |W u ω - q|} :=
              isClosed_le continuous_const (((hW_cont ω).sub continuous_const).abs)
            suffices hs_cl : s ∈ closure (range clamp) by
              exact hcl.closure_subset_iff.mpr (by rintro _ ⟨p, rfl⟩; exact hω p) hs_cl
            rw [Metric.mem_closure_iff]; intro δ hδ
            obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn
              (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
            refine ⟨clamp p, mem_range_self p, ?_⟩
            change |(s : ℝ) - ((clamp p : ℝ≥0) : ℝ)| < δ
            have hclamp_coe : ((clamp p : ℝ≥0) : ℝ) =
                min (max (max (p : ℝ) 0) (t₁ : ℝ)) (t₂ : ℝ) := by
              dsimp [clamp]
              rw [NNReal.coe_min, NNReal.coe_max, Real.coe_toNNReal']
            rw [hclamp_coe, abs_lt]
            have hs1 : (t₁ : ℝ) ≤ (s : ℝ) := hs.1
            have hs2 : (s : ℝ) ≤ (t₂ : ℝ) := hs.2
            have hlo : (s : ℝ) - δ < min (max (max (p : ℝ) 0) (t₁ : ℝ)) (t₂ : ℝ) :=
              lt_min (lt_of_lt_of_le (lt_of_lt_of_le hp1 (le_max_left _ _)) (le_max_left _ _))
                (by linarith)
            have hhi : min (max (max (p : ℝ) 0) (t₁ : ℝ)) (t₂ : ℝ) < (s : ℝ) + δ :=
              (min_le_left _ _).trans_lt (max_lt (max_lt hp2 (by linarith [s.coe_nonneg]))
                (by linarith))
            exact ⟨by linarith, by linarith⟩
        rw [heq_inter]
        exact MeasurableSet.iInter fun p ↦ measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hW_meas (clamp p)).sub measurable_const))
      · have heq_u : E_rat q r₁ r₂ m = univ := by
          ext ω; simp only [E_rat, mem_ofPred_eq, mem_univ, iff_true]
          intro s hs; exact absurd (hs.1.trans hs.2) hr
        rw [heq_u]; exact MeasurableSet.univ
    have hrat_supp : ∀ᵐ ω ∂P, ∀ (q r₁ r₂ : ℚ) (m : ℕ),
        (r₁ : ℝ).toNNReal ≤ (r₂ : ℝ).toNNReal → ω ∈ E_rat q r₁ r₂ m →
          Y (q : ℝ) (r₂ : ℝ).toNNReal ω = Y (q : ℝ) (r₁ : ℝ).toNNReal ω :=
      ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun r₁ ↦ ae_all_iff.mpr fun r₂ ↦
        ae_all_iff.mpr fun m ↦ by
          by_cases hr : (r₁ : ℝ).toNNReal ≤ (r₂ : ℝ).toNNReal
          · refine (ae_eq_on_of_tendsto_l1 (hE_ms q r₁ r₂ m) (hY_meas q _) (hY_meas q _)
              ?_ (hA_l1 q _).1 (hA_l1 q _).1 (hA_l1 q _).2 (hA_l1 q _).2).mono
              fun ω hω _ hmem ↦ hω hmem
            have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            filter_upwards [(tendsto_order.mp hpow).2 (1 / ((m : ℝ) + 1)) (by positivity)]
              with n hn ω hω
            exact tanakaSmoothOcc_eq_of_abs_sub_ge (hW_cont ω) (by positivity) q hr
              fun s hs ↦ hn.le.trans (hω s hs)
          · exact .of_forall fun _ h ↦ absurd h hr
    filter_upwards [hrat_supp] with ω hω x u v huv havoid
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr huv) (((hW_cont ω).sub continuous_const).abs.continuousOn)
      have hmin_pos : 0 < |W s₀ ω - x| := abs_pos.mpr (sub_ne_zero.mpr (havoid s₀ hs₀_mem))
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / |W s₀ ω - x|)
      have hm_le : ∀ s ∈ Icc u v, 2 / ((m : ℝ) + 1) ≤ |W s ω - x| := fun s hs ↦ by
        have h1 : 2 / ((m : ℝ) + 1) < |W s₀ ω - x| := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hmin_pos).mp hm
          nlinarith
        exact h1.le.trans (hs₀_min hs)
      have hex_q (j : ℕ) : ∃ q : ℚ,
          |(q : ℝ) - x| < min (1 / ((m : ℝ) + 1)) (1 / ((j : ℝ) + 1)) := by
        let δ := min (1 / ((m : ℝ) + 1)) (1 / ((j : ℝ) + 1))
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
        exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      choose q_j hq_j using hex_q
      have hq_lim : Tendsto (fun j ↦ (q_j j : ℝ)) atTop (𝓝 x) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        filter_upwards [eventually_ge_atTop N] with j hj
        rw [Real.dist_eq]
        refine ((hq_j j).trans_le (min_le_right _ _)).trans ?_
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN
        nlinarith [(Nat.cast_le (α := ℝ)).mpr hj]
      have hex_r (k : ℕ) : ∃ r₁ r₂ : ℚ,
          (u : ℝ) < (r₁ : ℝ) ∧ (r₁ : ℝ) < (u : ℝ) + ((v : ℝ) - u) / ((k : ℝ) + 3) ∧
          (v : ℝ) - ((v : ℝ) - u) / ((k : ℝ) + 3) < (r₂ : ℝ) ∧ (r₂ : ℝ) < (v : ℝ) := by
        have hd : 0 < ((v : ℝ) - u) / ((k : ℝ) + 3) :=
          div_pos (sub_pos.mpr hlt) (by positivity)
        obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_rat_btwn (lt_add_of_pos_right (u : ℝ) hd)
        obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_rat_btwn (sub_lt_self (v : ℝ) hd)
        exact ⟨r₁, r₂, hr₁a, hr₁b, hr₂a, hr₂b⟩
      choose r₁_k r₂_k hr_k using hex_r
      have hr₁_nn (k : ℕ) : 0 ≤ (r₁_k k : ℝ) := u.coe_nonneg.trans (hr_k k).1.le
      have hr₁₂ (k : ℕ) : (r₁_k k : ℝ) ≤ (r₂_k k : ℝ) := by
        have hlt_coe : (u : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr hlt
        have hd : ((v : ℝ) - u) / ((k : ℝ) + 3) + ((v : ℝ) - u) / ((k : ℝ) + 3) ≤
            (v : ℝ) - u := by
          have h2 : 2 * (((v : ℝ) - u) / ((k : ℝ) + 3)) ≤ (v : ℝ) - u := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith
        linarith [(hr_k k).2.1, (hr_k k).2.2.1]
      have hr₂_nn (k : ℕ) : 0 ≤ (r₂_k k : ℝ) := (hr₁_nn k).trans (hr₁₂ k)
      have h_eq_jk (j k : ℕ) :
          Y (q_j j : ℝ) (r₂_k k : ℝ).toNNReal ω = Y (q_j j : ℝ) (r₁_k k : ℝ).toNNReal ω := by
        refine hω (q_j j) (r₁_k k) (r₂_k k) m (Real.toNNReal_mono (hr₁₂ k)) fun s hs ↦ ?_
        have hs1 : u ≤ s := by
          rw [← NNReal.coe_le_coe]
          have hle1 : (r₁_k k : ℝ) ≤ (s : ℝ) := by
            simpa [Real.coe_toNNReal _ (hr₁_nn k)] using NNReal.coe_le_coe.mpr hs.1
          exact (hr_k k).1.le.trans hle1
        have hs2 : s ≤ v := by
          rw [← NNReal.coe_le_coe]
          have hle2 : (s : ℝ) ≤ (r₂_k k : ℝ) := by
            simpa [Real.coe_toNNReal _ (hr₂_nn k)] using NNReal.coe_le_coe.mpr hs.2
          exact hle2.trans (hr_k k).2.2.2.le
        have hws := hm_le s ⟨hs1, hs2⟩
        have hqj := ((hq_j j).trans_le (min_le_left _ _)).le
        have htri : |W s ω - x| ≤ |W s ω - q_j j| + |(q_j j : ℝ) - x| := by
          simpa [sub_add_sub_cancel] using abs_add_le (W s ω - q_j j) ((q_j j : ℝ) - x)
        have h21 : 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by ring
        linarith
      have h_eq_k (k : ℕ) :
          Y x (r₂_k k : ℝ).toNNReal ω = Y x (r₁_k k : ℝ).toNNReal ω :=
        tendsto_nhds_unique
          (((hY_cont ω).comp (continuous_id.prodMk continuous_const)).tendsto x |>.comp hq_lim)
          ((((hY_cont ω).comp (continuous_id.prodMk continuous_const)).tendsto x |>.comp
            hq_lim).congr fun j ↦ (h_eq_jk j k).symm)
      have hr₁_lim : Tendsto (fun k ↦ (r₁_k k : ℝ).toNNReal) atTop (𝓝 u) := by
        rw [← NNReal.tendsto_coe]
        have hhi : Tendsto (fun k : ℕ ↦ (u : ℝ) + ((v : ℝ) - u) / ((k : ℝ) + 3))
            atTop (𝓝 (u : ℝ)) := by
          have := (tendsto_add_atTop_iff_nat 3).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add (this.const_mul ((v : ℝ) - u))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₁_nn k)]; exact (hr_k k).1.le)
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₁_nn k)]; exact (hr_k k).2.1.le)
      have hr₂_lim : Tendsto (fun k ↦ (r₂_k k : ℝ).toNNReal) atTop (𝓝 v) := by
        rw [← NNReal.tendsto_coe]
        have hlo : Tendsto (fun k : ℕ ↦ (v : ℝ) - ((v : ℝ) - u) / ((k : ℝ) + 3))
            atTop (𝓝 (v : ℝ)) := by
          have := (tendsto_add_atTop_iff_nat 3).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (this.const_mul ((v : ℝ) - u))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₂_nn k)]; exact (hr_k k).2.2.1.le)
          (fun k ↦ by rw [Real.coe_toNNReal _ (hr₂_nn k)]; exact (hr_k k).2.2.2.le)
      exact tendsto_nhds_unique
        (((hY_cont ω).comp (continuous_const.prodMk continuous_id)).tendsto v |>.comp hr₂_lim)
        ((((hY_cont ω).comp (continuous_const.prodMk continuous_id)).tendsto u |>.comp
          hr₁_lim).congr fun k ↦ (h_eq_k k).symm)
  -- 4. Rational-rectangle occupation event
  have hae_occ_rat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ r : ℚ), (q₁ : ℝ) ≤ (q₂ : ℝ) → 0 ≤ (r : ℝ) →
      ∫ s in Ioc 0 (r : ℝ).toNNReal,
        (Ioc (q₁ : ℝ) (q₂ : ℝ)).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume =
      ∫ x in Icc (q₁ : ℝ) (q₂ : ℝ), Y x (r : ℝ).toNNReal ω ∂volume :=
    ae_all_iff.mpr fun q₁ ↦ ae_all_iff.mpr fun q₂ ↦ ae_all_iff.mpr fun r ↦ by
      by_cases hq : (q₁ : ℝ) ≤ (q₂ : ℝ)
      · by_cases hr : 0 ≤ (r : ℝ)
        · exact (ae_rat_rect_occ hW_cont hW_meas hY_meas hY_cont hY_sq_int hY_sq_le hY_sq_lim
            hq (r : ℝ).toNNReal).mono fun ω hω _ _ ↦ hω
        · exact .of_forall fun _ _ h ↦ absurd h hr
      · exact .of_forall fun _ h _ ↦ absurd h hq
  -- 5. Package `L : Ω → ℝ → StieltjesFunction ℝ≥0` on a measurable full-measure event
  let Good (ω : Ω) : Prop :=
    (∀ x : ℝ, Y x 0 ω = 0) ∧
    (∀ x : ℝ, Monotone (fun t : ℝ≥0 ↦ Y x t ω)) ∧
    (∀ x : ℝ, ∀ u v : ℝ≥0, u ≤ v → (∀ s ∈ Icc u v, W s ω ≠ x) → Y x v ω = Y x u ω) ∧
    (∀ (q₁ q₂ r : ℚ), (q₁ : ℝ) ≤ (q₂ : ℝ) → 0 ≤ (r : ℝ) →
      ∫ s in Ioc 0 (r : ℝ).toNNReal,
        (Ioc (q₁ : ℝ) (q₂ : ℝ)).indicator (1 : ℝ → ℝ) (W s ω) ∂nnvolume =
      ∫ x in Icc (q₁ : ℝ) (q₂ : ℝ), Y x (r : ℝ).toNNReal ω ∂volume)
  have hae_good : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [hae_zero, hae_mono, hae_supp, hae_occ_rat] with ω h0 hm hs ho
    exact ⟨h0, hm, hs, ho⟩
  let N : Set Ω := toMeasurable P {ω | ¬ Good ω}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P _
  have hN_null : P N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hae_good)
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := compl_mem_ae_iff.mpr hN_null
  let L : Ω → ℝ → StieltjesFunction ℝ≥0 := fun ω x ↦
    if hω : ω ∈ N then StieltjesFunction.const ℝ≥0 0
    else
      have hg : Good ω := by
        by_contra hng; exact hω (subset_toMeasurable P _ hng)
      { toFun := fun t ↦ Y x t ω
        mono' := hg.2.1 x
        right_continuous' := fun t ↦
          ((hY_cont ω).comp (continuous_const.prodMk continuous_id)).continuousWithinAt }
  have hL_good {ω : Ω} (hω : ω ∉ N) (x : ℝ) (t : ℝ≥0) : L ω x t = Y x t ω := by
    simp [L, hω]
  refine ⟨L, hprob, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasOccupationDensity_iff]
    filter_upwards [hN_ae, hBW] with ω hω hBWω g hg t
    have hg_ω : Good ω := by
      by_contra hng; exact hω (subset_toMeasurable P _ hng)
    have hW_occ := hasOccupationDensity_of_rat_rect (W := W) (L := L ω) (ω := ω) (hW_cont ω)
      (fun x ↦ by rw [hL_good hω]; exact hg_ω.1 x)
      (by
        have heq : (fun p : ℝ × ℝ≥0 ↦ L ω p.1 p.2) = fun p ↦ Y p.1 p.2 ω :=
          funext fun p ↦ hL_good hω p.1 p.2
        rw [heq]; exact hY_cont ω)
      (fun x u v huv havoid ↦ by
        rw [hL_good hω, hL_good hω]; exact hg_ω.2.2.1 x u v huv havoid)
      (fun q₁ q₂ r hq hr ↦ by
        simp_rw [hL_good hω]; exact hg_ω.2.2.2 q₁ q₂ r hq hr)
      g hg t
    simpa only [fun s ↦ hBWω s] using hW_occ
  · filter_upwards [hN_ae] with ω hω x
    have hg_ω : Good ω := by by_contra hng; exact hω (subset_toMeasurable P _ hng)
    rw [hL_good hω]; exact hg_ω.1 x
  · filter_upwards [hN_ae] with ω hω
    have heq : (fun p : ℝ × ℝ≥0 ↦ L ω p.1 p.2) = fun p ↦ Y p.1 p.2 ω :=
      funext fun p ↦ hL_good hω p.1 p.2
    rw [heq]; exact hY_cont ω
  · intro x t
    have heq : (fun ω ↦ L ω x t) = fun ω ↦ if ω ∈ N then 0 else Y x t ω := by
      ext ω; by_cases hω : ω ∈ N <;> simp [L, hω]
    rw [heq]
    exact Measurable.ite hN_meas measurable_const (hY_meas x t)
  · filter_upwards [hN_ae, hBW] with ω hω hBWω x u v huv havoid
    have hg_ω : Good ω := by by_contra hng; exact hω (subset_toMeasurable P _ hng)
    rw [hL_good hω, hL_good hω]
    exact hg_ω.2.2.1 x u v huv fun s hs heq ↦ havoid s hs (by rw [hBWω s, heq])

end ProbabilityTheory

end
end
