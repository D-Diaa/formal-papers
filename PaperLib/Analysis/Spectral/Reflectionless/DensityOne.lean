module

public import PaperLib.Analysis.Spectral.Reflectionless.EdgeProfile
public import PaperLib.Analysis.Spectral.Reflectionless.PointwiseFourier

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Interior Dirichlet Zeros, Density-One Edge Profiles, and Sharp Fourier Decay

Consequences of the endpoint residue expansion and weak homogeneity for reflectionless probability
measures on compact gap spectra under the summable square-root Craig condition: strict interiority
of canonical Dirichlet zeros and positivity of endpoint residues under an almost-everywhere density
floor, one-sided Lebesgue density-one square-root lower profiles at spectral edges, and direct
specializations of exact logarithmic time-averaged Fourier decay and sharp pointwise
inverse-square-root Fourier bounds (including measure-independent uniform constants and positive
lower floors).

## Main declarations

- `Reflectionless.tendsto_re_borelTransform_gapL_atBot`,
  `Reflectionless.tendsto_re_borelTransform_gapR_atTop`,
  `Reflectionless.dirichletZero_mem_Ioo_of_density_pos`,
  `Reflectionless.endpointBetaL_pos_of_density_pos`,
  `Reflectionless.endpointBetaR_pos_of_density_pos`:
  endpoint divergence `F_μ(a_k + s) → -∞` and `F_μ(b_k - s) → +∞`, strict interiority
  `ξ_k(μ) ∈ (a_k, b_k)`, and strict positivity `0 < β_{k,±}(μ)` under an a.e. positive density
  floor on `gapSpectrum`.
- `Reflectionless.tendsto_density_edge_left`, `Reflectionless.tendsto_density_edge_right`:
  one-sided Lebesgue density `1` of the square-root lower profile set
  `{E ∈ Σ ∩ (-∞, a_k') | β_{k,-}(μ) / (2 π √(a_k' - E)) ≤ w_μ(E)}` at `gapEndpointL`
  (and symmetrically at `gapEndpointR`) whenever `0 < β_{k,±}(μ)`.
- `Reflectionless.tendsto_avg_measureFourier_of_isReflectionlessOn`,
  `Reflectionless.l1_poissonSmooth_error_le_of_isReflectionlessOn`,
  `Reflectionless.norm_measureFourier_le_of_isReflectionlessOn`,
  `Reflectionless.norm_measureFourier_le_uniform_of_isReflectionlessOn`,
  `Reflectionless.limsup_sqrt_mul_norm_measureFourier_ge_of_isReflectionlessOn`:
  direct `SummableSqrtCraig` specializations of logarithmic time-averaged Fourier decay, `L¹`
  Poisson smoothing error, pointwise and uniform `O((1 + |t|)^{-1/2})` Fourier decay, and matching
  sharpness lower bounds with an explicit measure-independent positive floor.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal

namespace Reflectionless

/-! ### 1. Strict Interior Dirichlet Zeros and Positive Endpoint Residues -/

section InteriorDirichletZeros

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

private lemma integrable_and_integral_reflectionlessDensity {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    Integrable (reflectionlessDensity μ) volume ∧
      (∫ E : ℝ, reflectionlessDensity μ E) = 1 ∧
      ∀ᵐ E : ℝ ∂volume, E ∉ gapSpectrum b₀ a₀ K a b → reflectionlessDensity μ E = 0 := by
  classical
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  obtain ⟨_, hμw⟩ := absolutelyContinuous_of_isReflectionlessOn hcfg hcraig hμ
  have h1 : μ univ = 1 := measure_univ
  rw [hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hw_int : Integrable (reflectionlessDensity μ) volume :=
    ⟨(measurable_reflectionlessDensity μ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (reflectionlessDensity_nonneg μ))).mpr
        (h1 ▸ ENNReal.one_lt_top)⟩
  have hint_eq : (∫ E : ℝ, reflectionlessDensity μ E) = 1 := by
    have hp : μ.real univ = 1 := probReal_univ
    rw [Measure.real_def, hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall (reflectionlessDensity_nonneg μ))
        (measurable_reflectionlessDensity μ).aestronglyMeasurable] at hp
    exact hp
  have hae0 : ∀ᵐ E : ℝ ∂volume, E ∉ gapSpectrum b₀ a₀ K a b → reflectionlessDensity μ E = 0 := by
    filter_upwards [reflectionlessDensity_ae_le_envelope hcfg hcraig hμ] with E hE hnot
    exact le_antisymm (by simpa [Set.indicator_of_notMem hnot] using hE)
      (reflectionlessDensity_nonneg μ E)
  exact ⟨hw_int, hint_eq, hae0⟩

private lemma re_borelTransform_real_eq_setIntegral_density {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {x : ℝ}
    (hx : x ∉ gapSpectrum b₀ a₀ K a b) :
    IntegrableOn (fun E : ℝ ↦ (E - x)⁻¹ * reflectionlessDensity μ E)
      (gapSpectrum b₀ a₀ K a b) volume ∧
    (borelTransform μ (x : ℂ)).re =
      ∫ E in gapSpectrum b₀ a₀ K a b, (E - x)⁻¹ * reflectionlessDensity μ E := by
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  let specSet := gapSpectrum b₀ a₀ K a b
  have hSm : MeasurableSet specSet := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  obtain ⟨_, hμw⟩ := absolutelyContinuous_of_isReflectionlessOn hcfg hcraig hμ
  obtain ⟨hw_int, _, hae0⟩ := integrable_and_integral_reflectionlessDensity hcfg hcraig hμ
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_gapSpectrum b₀ a₀ K a b).isOpen_compl x hx
  have hdist : ∀ E ∈ specSet, δ ≤ |E - x| := fun E hES ↦ by
    by_contra! hlt; exact hball (by rwa [Metric.mem_ball, Real.dist_eq]) hES
  have hf_meas : Measurable fun E : ℝ ↦ (E - x)⁻¹ * reflectionlessDensity μ E :=
    (measurable_id.sub measurable_const).inv.mul (measurable_reflectionlessDensity μ)
  have hf_int : IntegrableOn (fun E : ℝ ↦ (E - x)⁻¹ * reflectionlessDensity μ E) specSet volume :=
    (hw_int.integrableOn.const_mul δ⁻¹).mono' hf_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem hSm fun E hES ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (reflectionlessDensity_nonneg μ E)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos (hdist E hES))
          (reflectionlessDensity_nonneg μ E))
  have hC_int : Integrable (fun E : ℝ ↦ ((E : ℂ) - (x : ℂ))⁻¹) μ := by
    refine Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable) δ⁻¹ ?_
    filter_upwards [compl_mem_ae_iff.mpr hμ_def.2.1] with E hES
    have hES' : E ∈ specSet := by simpa using hES
    rw [norm_inv, show (E : ℂ) - (x : ℂ) = ((E - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ hδ_pos (hdist E hES')
  have hre_μ : (borelTransform μ (x : ℂ)).re = ∫ E : ℝ, (E - x)⁻¹ ∂μ := by
    rw [borelTransform_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hC_int]
    refine integral_congr_ae (ae_of_all _ fun E ↦ ?_)
    simp only [Complex.reCLM_apply, show (E : ℂ) - (x : ℂ) = ((E - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  refine ⟨hf_int, ?_⟩
  conv_lhs => rw [hre_μ, hμw]
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_reflectionlessDensity μ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae_ind : (fun E : ℝ ↦
      (ENNReal.ofReal (reflectionlessDensity μ E)).toReal • (E - x)⁻¹) =ᵐ[volume]
      specSet.indicator (fun E : ℝ ↦ (E - x)⁻¹ * reflectionlessDensity μ E) := by
    filter_upwards [hae0] with E h0
    rw [ENNReal.toReal_ofReal (reflectionlessDensity_nonneg μ E), smul_eq_mul, mul_comm]
    by_cases hES : E ∈ specSet
    · rw [Set.indicator_of_mem hES]
    · rw [Set.indicator_of_notMem hES, h0 hES, mul_zero]
  rw [integral_congr_ae hae_ind, MeasureTheory.integral_indicator hSm]

private lemma exists_decreasing_seq_of_step {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {P : ℝ → Prop}
    (hstep : ∀ u : ℝ, ∃ v : ℝ, 0 < u → 0 < v ∧ v < u ∧ P v) :
    ∃ r_seq : ℕ → ℝ, r_seq 0 < γ₀ ∧ (∀ n, 0 < r_seq n) ∧
      (∀ n, r_seq (n + 1) < r_seq n / 4) ∧ ∀ n, P (r_seq n) := by
  choose next hnext using hstep
  let r_seq : ℕ → ℝ := Nat.rec (next γ₀) (fun _ prev ↦ next (prev / 4))
  have hr_pos : ∀ n, 0 < r_seq n := by
    intro n; induction n with
    | zero => exact (hnext γ₀ hγ₀).1
    | succ n ih => exact (hnext (r_seq n / 4) (by positivity)).1
  refine ⟨r_seq, (hnext γ₀ hγ₀).2.1, hr_pos, fun n ↦ (hnext _ (by linarith [hr_pos n])).2.1,
    fun n ↦ ?_⟩
  cases n with
  | zero => exact (hnext γ₀ hγ₀).2.2
  | succ n => exact (hnext _ (by linarith [hr_pos n])).2.2

private lemma exists_decreasing_shell_seq_left (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ K) :
    ∃ r_seq : ℕ → ℝ, r_seq 0 < (b k - a k) / 2 ∧ (∀ n, 0 < r_seq n) ∧
      (∀ n, r_seq (n + 1) < r_seq n / 4) ∧ ∀ n, r_seq n / 4 ≤
        (volume (gapSpectrum b₀ a₀ K a b ∩ Ioc (a k - r_seq n) (a k - r_seq (n + 1)))).toReal := by
  let specSet := gapSpectrum b₀ a₀ K a b
  have hγk : 0 < b k - a k := sub_pos.mpr (hcfg.2.2.1 k hk).2.1
  have hak_mem : a k ∈ specSet := by
    have hk0 : k ≠ 0 := fun h0 ↦ hcfg.2.1 (h0 ▸ hk)
    simpa [hk0] using gapEndpointL_mem_gapSpectrum hcfg (mem_insert_of_mem 0 hk)
  obtain ⟨r_seq, hr0, hr_pos, hr_step, hr_vol⟩ :=
    exists_decreasing_seq_of_step (half_pos hγk)
      (P := fun v ↦ v / 2 < (volume (specSet ∩ Ioo (a k - v) (a k))).toReal) fun u ↦ by
      by_cases hu : 0 < u
      · obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_dens⟩ :=
          (limsup_gapSpectrum_density_ge_half hcfg hcraig hak_mem).1 (1 / 4) (by norm_num)
            (min u (b k - a k)) (lt_min hu hγk)
        have ht_γ : t < b k - a k := ht_lt.trans_le (min_le_right _ _)
        have hvol_eq : volume (specSet ∩ Ioo (a k - t) (a k + t)) =
            volume (specSet ∩ Ioo (a k - t) (a k)) := by
          have hsub : (specSet ∩ Ioo (a k - t) (a k + t)) \
              (specSet ∩ Ioo (a k - t) (a k)) ⊆ {a k} := fun E ⟨⟨hES, hEI⟩, hnot⟩ ↦ by
            rw [mem_singleton_iff]; by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hnot ⟨hES, hEI.1, hlt⟩
            · exact hES.2 (mem_iUnion₂.mpr ⟨k, hk, hgt, by linarith [hEI.2]⟩)
          exact (measure_eq_measure_of_null_sdiff
            (inter_subset_inter_right _ (Ioo_subset_Ioo_right (by linarith)))
            (measure_mono_null hsub (measure_singleton _))).symm
        rw [hvol_eq] at ht_dens
        have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * t)).mp ht_dens
        exact ⟨t, fun _ ↦ ⟨ht_pos, ht_lt.trans_le (min_le_left _ _), by linarith⟩⟩
      · exact ⟨0, fun h ↦ absurd h hu⟩
  refine ⟨r_seq, hr0, hr_pos, hr_step, fun n ↦ ?_⟩
  have hsub : specSet ∩ Ioo (a k - r_seq n) (a k) ⊆
      (specSet ∩ Ioc (a k - r_seq n) (a k - r_seq (n + 1))) ∪
        Ioo (a k - r_seq (n + 1)) (a k) := fun E ⟨hES, h1, h2⟩ ↦
    (le_or_gt E (a k - r_seq (n + 1))).elim (fun hle ↦ Or.inl ⟨hES, h1, hle⟩)
      (fun hgt ↦ Or.inr ⟨hgt, h2⟩)
  have hfin1 : volume (specSet ∩ Ioc (a k - r_seq n) (a k - r_seq (n + 1))) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  have hfin2 : volume (Ioo (a k - r_seq (n + 1)) (a k)) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hm := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
    ((measure_mono hsub).trans (measure_union_le _ _))).trans_eq (ENNReal.toReal_add hfin1 hfin2)
  rw [Real.volume_Ioo, show a k - (a k - r_seq (n + 1)) = r_seq (n + 1) by ring,
    ENNReal.toReal_ofReal (hr_pos (n + 1)).le] at hm
  linarith [hr_vol n, hr_step n]

private lemma exists_decreasing_shell_seq_right (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) {k : ℤ} (hk : k ∈ K) :
    ∃ r_seq : ℕ → ℝ, r_seq 0 < (b k - a k) / 2 ∧ (∀ n, 0 < r_seq n) ∧
      (∀ n, r_seq (n + 1) < r_seq n / 4) ∧ ∀ n, r_seq n / 4 ≤
        (volume (gapSpectrum b₀ a₀ K a b ∩ Ico (b k + r_seq (n + 1)) (b k + r_seq n))).toReal := by
  let specSet := gapSpectrum b₀ a₀ K a b
  have hγk : 0 < b k - a k := sub_pos.mpr (hcfg.2.2.1 k hk).2.1
  have hbk_mem : b k ∈ specSet := by
    have hk0 : k ≠ 0 := fun h0 ↦ hcfg.2.1 (h0 ▸ hk)
    simpa [hk0] using gapEndpointR_mem_gapSpectrum hcfg (mem_insert_of_mem 0 hk)
  obtain ⟨r_seq, hr0, hr_pos, hr_step, hr_vol⟩ :=
    exists_decreasing_seq_of_step (half_pos hγk)
      (P := fun v ↦ v / 2 < (volume (specSet ∩ Ioo (b k) (b k + v))).toReal) fun u ↦ by
      by_cases hu : 0 < u
      · obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_dens⟩ :=
          (limsup_gapSpectrum_density_ge_half hcfg hcraig hbk_mem).1 (1 / 4) (by norm_num)
            (min u (b k - a k)) (lt_min hu hγk)
        have ht_γ : t < b k - a k := ht_lt.trans_le (min_le_right _ _)
        have hvol_eq : volume (specSet ∩ Ioo (b k - t) (b k + t)) =
            volume (specSet ∩ Ioo (b k) (b k + t)) := by
          have hsub : (specSet ∩ Ioo (b k - t) (b k + t)) \
              (specSet ∩ Ioo (b k) (b k + t)) ⊆ {b k} := fun E ⟨⟨hES, hEI⟩, hnot⟩ ↦ by
            rw [mem_singleton_iff]; by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hES.2 (mem_iUnion₂.mpr ⟨k, hk, by linarith [hEI.1], hlt⟩)
            · exact hnot ⟨hES, hgt, hEI.2⟩
          exact (measure_eq_measure_of_null_sdiff
            (inter_subset_inter_right _ (Ioo_subset_Ioo_left (by linarith)))
            (measure_mono_null hsub (measure_singleton _))).symm
        rw [hvol_eq] at ht_dens
        have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * t)).mp ht_dens
        exact ⟨t, fun _ ↦ ⟨ht_pos, ht_lt.trans_le (min_le_left _ _), by linarith⟩⟩
      · exact ⟨0, fun h ↦ absurd h hu⟩
  refine ⟨r_seq, hr0, hr_pos, hr_step, fun n ↦ ?_⟩
  have hsub : specSet ∩ Ioo (b k) (b k + r_seq n) ⊆
      (specSet ∩ Ico (b k + r_seq (n + 1)) (b k + r_seq n)) ∪
        Ioo (b k) (b k + r_seq (n + 1)) := fun E ⟨hES, h1, h2⟩ ↦
    (lt_or_ge E (b k + r_seq (n + 1))).elim (fun hlt ↦ Or.inr ⟨h1, hlt⟩)
      (fun hge ↦ Or.inl ⟨hES, hge, h2⟩)
  have hfin1 : volume (specSet ∩ Ico (b k + r_seq (n + 1)) (b k + r_seq n)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
  have hfin2 : volume (Ioo (b k) (b k + r_seq (n + 1))) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hm := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
    ((measure_mono hsub).trans (measure_union_le _ _))).trans_eq (ENNReal.toReal_add hfin1 hfin2)
  rw [Real.volume_Ioo, show b k + r_seq (n + 1) - b k = r_seq (n + 1) by ring,
    ENNReal.toReal_ofReal (hr_pos (n + 1)).le] at hm
  linarith [hr_vol n, hr_step n]

/-- **Left Gap Endpoint Divergence**: under `IsGapConfig`, `SummableSqrtCraig`,
`IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, and an a.e. positive density floor `0 < c` on
`gapSpectrum`, for every `k ∈ K` one has `(borelTransform μ (a k + s)).re → -∞` as `s ↓ 0`. -/
theorem tendsto_re_borelTransform_gapL_atBot {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᵐ E ∂(volume.restrict (gapSpectrum b₀ a₀ K a b)), c ≤ reflectionlessDensity μ E)
    {k : ℤ} (hk : k ∈ K) :
    Tendsto (fun s : ℝ ↦ (borelTransform μ ((a k + s : ℝ) : ℂ)).re) (𝓝[>] 0) atBot := by
  let specSet := gapSpectrum b₀ a₀ K a b
  have hSm : MeasurableSet specSet := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hγk : 0 < b k - a k := sub_pos.mpr (hcfg.2.2.1 k hk).2.1
  obtain ⟨hw_int, hint_w_eq, _⟩ := integrable_and_integral_reflectionlessDensity hcfg hcraig hμ
  obtain ⟨r_seq, _, hr_pos, hr_step, hr_shell⟩ := exists_decreasing_shell_seq_left hcfg hcraig hk
  have hr_strictAnti : StrictAnti r_seq := strictAnti_nat_of_succ_lt fun n ↦
    (hr_step n).trans (by linarith [hr_pos n])
  let shell : ℕ → Set ℝ := fun n ↦ specSet ∩ Ioc (a k - r_seq n) (a k - r_seq (n + 1))
  have hshell_m : ∀ n, MeasurableSet (shell n) := fun n ↦ hSm.inter measurableSet_Ioc
  have hshell_sub : ∀ n, shell n ⊆ specSet ∩ Iic (a k) := fun n E ⟨hES, _, h2⟩ ↦
    ⟨hES, h2.trans (by linarith [hr_pos (n + 1)])⟩
  have hshell_disj : Pairwise (Function.onFun Disjoint shell) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro E hEi hEj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hr_strictAnti.antitone (Nat.succ_le_of_lt hlt), hEi.2.2, hEj.2.1]
    · linarith [hr_strictAnti.antitone (Nat.succ_le_of_lt hgt), hEj.2.2, hEi.2.1]
  rw [Filter.tendsto_atBot]; intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 / (b k - a k) - B) / (c / 8))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hγk) (hr_pos N))] with s ⟨hs_pos, hs_lt⟩
  have hs_half : s < (b k - a k) / 2 := hs_lt.trans_le (min_le_left _ _)
  have hs_rN : s < r_seq N := hs_lt.trans_le (min_le_right _ _)
  have haks_not : a k + s ∉ specSet := fun hmem ↦
    hmem.2 (mem_iUnion₂.mpr ⟨k, hk, by linarith, by linarith⟩)
  obtain ⟨hf_int, hre_eq⟩ := re_borelTransform_real_eq_setIntegral_density hcfg hcraig hμ haks_not
  let g : ℝ → ℝ := fun E ↦ (E - (a k + s))⁻¹ * reflectionlessDensity μ E
  have hspec_eq : specSet = (specSet ∩ Iic (a k)) ∪ (specSet ∩ Ici (b k)) := by
    ext E; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    refine ⟨fun hES ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases le_or_gt E (a k) with hle | hgt
    · exact Or.inl ⟨hES, hle⟩
    · refine Or.inr ⟨hES, le_of_not_gt fun hlt ↦ hES.2 (mem_iUnion₂.mpr ⟨k, hk, hgt, hlt⟩)⟩
  have hdisj_LR : Disjoint (specSet ∩ Iic (a k)) (specSet ∩ Ici (b k)) :=
    Set.disjoint_left.mpr fun E hL hR ↦ by
      have h1 : E ≤ a k := hL.2; have h2 : b k ≤ E := hR.2; linarith
  have hint_split : ∫ E in specSet, g E =
      (∫ E in specSet ∩ Iic (a k), g E) + ∫ E in specSet ∩ Ici (b k), g E := by
    conv_lhs => rw [hspec_eq]
    exact setIntegral_union hdisj_LR (hSm.inter measurableSet_Ici)
      (hf_int.mono_set inter_subset_left) (hf_int.mono_set inter_subset_left)
  have hright_le : ∫ E in specSet ∩ Ici (b k), g E ≤ 2 / (b k - a k) := by
    have hpt : ∀ E ∈ specSet ∩ Ici (b k),
        g E ≤ (2 / (b k - a k)) * reflectionlessDensity μ E := fun E ⟨_, hEb⟩ ↦ by
      have hEb' : b k ≤ E := hEb
      have hinv : (E - (a k + s))⁻¹ ≤ 2 / (b k - a k) := by
        simpa [one_div, inv_div] using inv_anti₀ (half_pos hγk) (by linarith : (b k - a k) / 2 ≤ _)
      exact mul_le_mul_of_nonneg_right hinv (reflectionlessDensity_nonneg μ E)
    calc ∫ E in specSet ∩ Ici (b k), g E
        ≤ ∫ E in specSet ∩ Ici (b k), (2 / (b k - a k)) * reflectionlessDensity μ E :=
          setIntegral_mono_on (hf_int.mono_set inter_subset_left)
            (hw_int.const_mul _).integrableOn (hSm.inter measurableSet_Ici) hpt
      _ = (2 / (b k - a k)) * ∫ E in specSet ∩ Ici (b k), reflectionlessDensity μ E :=
          integral_const_mul _ _
      _ ≤ (2 / (b k - a k)) * ∫ E : ℝ, reflectionlessDensity μ E :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hw_int (.of_forall (reflectionlessDensity_nonneg μ)))
            (by positivity)
      _ = 2 / (b k - a k) := by rw [hint_w_eq, mul_one]
  let U_N : Set ℝ := ⋃ n ∈ Finset.range N, shell n
  have hUN_sub : U_N ⊆ specSet ∩ Iic (a k) := iUnion₂_subset fun n _ ↦ hshell_sub n
  have hleft_le_UN : ∫ E in specSet ∩ Iic (a k), g E ≤ ∫ E in U_N, g E := by
    have hmono : ∫ E in U_N, (-g E) ≤ ∫ E in specSet ∩ Iic (a k), (-g E) :=
      setIntegral_mono_set (hf_int.mono_set inter_subset_left).neg
        (ae_restrict_of_forall_mem (hSm.inter measurableSet_Iic) fun E ⟨_, hEle⟩ ↦ by
          dsimp [g]; have hEle' : E ≤ a k := hEle
          have hinv : (E - (a k + s))⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
          nlinarith [reflectionlessDensity_nonneg μ E]) hUN_sub.eventuallySubset
    rw [integral_neg, integral_neg] at hmono; linarith
  have hshell_bound : ∀ n ∈ Finset.range N, ∫ E in shell n, g E ≤ -(c / 8) := fun n hn ↦ by
    have hrn_pos : 0 < r_seq n := hr_pos n
    have hs_rn : s < r_seq n := hs_rN.trans_le (hr_strictAnti.antitone (Finset.mem_range.mp hn).le)
    have hfloor_sh : ∀ᵐ E ∂(volume.restrict (shell n)), c ≤ reflectionlessDensity μ E :=
      (ae_restrict_iff' (hshell_m n)).mpr
        (((ae_restrict_iff' hSm).mp hfloor).mono fun E hE hsh ↦ hE hsh.1)
    have hfin_sh : IsFiniteMeasure (volume.restrict (shell n)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono inter_subset_right)
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)⟩
    have hpt_ae : ∀ᵐ E ∂(volume.restrict (shell n)), g E ≤ -(c / (2 * r_seq n)) := by
      filter_upwards [ae_restrict_mem (hshell_m n), hfloor_sh] with E ⟨_, hE1, hE2⟩ hEc
      dsimp [g]; have hpos_sub : 0 < a k + s - E := by linarith [hr_pos (n + 1)]
      have hprod := mul_le_mul hEc (inv_anti₀ hpos_sub (by linarith : a k + s - E ≤ 2 * r_seq n))
        (by positivity) (reflectionlessDensity_nonneg μ E)
      rw [show E - (a k + s) = -(a k + s - E) by ring, inv_neg, neg_mul, mul_comm, div_eq_mul_inv]
      linarith
    calc ∫ E in shell n, g E
        ≤ ∫ _ in shell n, -(c / (2 * r_seq n)) :=
          integral_mono_ae (hf_int.mono_set ((hshell_sub n).trans inter_subset_left))
            (integrable_const _) hpt_ae
      _ = -(volume (shell n)).toReal * (c / (2 * r_seq n)) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]; ring
      _ ≤ -(r_seq n / 4) * (c / (2 * r_seq n)) := by
          linarith [mul_le_mul_of_nonneg_right (hr_shell n) (by positivity : 0 ≤ c / (2 * r_seq n))]
      _ = -(c / 8) := by field_simp [hrn_pos.ne']; ring
  have hUN_le : ∫ E in U_N, g E ≤ -(N : ℝ) * (c / 8) := by
    rw [integral_biUnion_finset (Finset.range N) (fun n _ ↦ hshell_m n)
      (fun i _ j _ hij ↦ hshell_disj hij)
      (fun n _ ↦ hf_int.mono_set ((hshell_sub n).trans inter_subset_left))]
    exact (Finset.sum_le_sum hshell_bound).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hN' : 2 / (b k - a k) - B < (N : ℝ) * (c / 8) :=
    (div_lt_iff₀ (by positivity : 0 < c / 8)).mp hN
  rw [hre_eq]; change ∫ E in specSet, g E ≤ B
  linarith [hint_split, hright_le, hleft_le_UN, hUN_le, hN']

/-- **Right Gap Endpoint Divergence**: under `IsGapConfig`, `SummableSqrtCraig`,
`IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, and an a.e. positive density floor `0 < c` on
`gapSpectrum`, for every `k ∈ K` one has `(borelTransform μ (b k - s)).re → +∞` as `s ↓ 0`. -/
theorem tendsto_re_borelTransform_gapR_atTop {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᵐ E ∂(volume.restrict (gapSpectrum b₀ a₀ K a b)), c ≤ reflectionlessDensity μ E)
    {k : ℤ} (hk : k ∈ K) :
    Tendsto (fun s : ℝ ↦ (borelTransform μ ((b k - s : ℝ) : ℂ)).re) (𝓝[>] 0) atTop := by
  let specSet := gapSpectrum b₀ a₀ K a b
  have hSm : MeasurableSet specSet := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hγk : 0 < b k - a k := sub_pos.mpr (hcfg.2.2.1 k hk).2.1
  obtain ⟨hw_int, hint_w_eq, _⟩ := integrable_and_integral_reflectionlessDensity hcfg hcraig hμ
  obtain ⟨r_seq, _, hr_pos, hr_step, hr_shell⟩ := exists_decreasing_shell_seq_right hcfg hcraig hk
  have hr_strictAnti : StrictAnti r_seq := strictAnti_nat_of_succ_lt fun n ↦
    (hr_step n).trans (by linarith [hr_pos n])
  let shell : ℕ → Set ℝ := fun n ↦ specSet ∩ Ico (b k + r_seq (n + 1)) (b k + r_seq n)
  have hshell_m : ∀ n, MeasurableSet (shell n) := fun n ↦ hSm.inter measurableSet_Ico
  have hshell_sub : ∀ n, shell n ⊆ specSet ∩ Ici (b k) := fun n E ⟨hES, h1, _⟩ ↦
    ⟨hES, (by linarith [hr_pos (n + 1)] : b k ≤ b k + r_seq (n + 1)).trans h1⟩
  have hshell_disj : Pairwise (Function.onFun Disjoint shell) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro E hEi hEj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hr_strictAnti.antitone (Nat.succ_le_of_lt hlt), hEi.2.1, hEj.2.2]
    · linarith [hr_strictAnti.antitone (Nat.succ_le_of_lt hgt), hEj.2.1, hEi.2.2]
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + 2 / (b k - a k)) / (c / 8))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hγk) (hr_pos N))] with s ⟨hs_pos, hs_lt⟩
  have hs_half : s < (b k - a k) / 2 := hs_lt.trans_le (min_le_left _ _)
  have hs_rN : s < r_seq N := hs_lt.trans_le (min_le_right _ _)
  have hbks_not : b k - s ∉ specSet := fun hmem ↦
    hmem.2 (mem_iUnion₂.mpr ⟨k, hk, by linarith, by linarith⟩)
  obtain ⟨hf_int, hre_eq⟩ := re_borelTransform_real_eq_setIntegral_density hcfg hcraig hμ hbks_not
  let g : ℝ → ℝ := fun E ↦ (E - (b k - s))⁻¹ * reflectionlessDensity μ E
  have hspec_eq : specSet = (specSet ∩ Iic (a k)) ∪ (specSet ∩ Ici (b k)) := by
    ext E; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    refine ⟨fun hES ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases le_or_gt E (a k) with hle | hgt
    · exact Or.inl ⟨hES, hle⟩
    · refine Or.inr ⟨hES, le_of_not_gt fun hlt ↦ hES.2 (mem_iUnion₂.mpr ⟨k, hk, hgt, hlt⟩)⟩
  have hdisj_LR : Disjoint (specSet ∩ Iic (a k)) (specSet ∩ Ici (b k)) :=
    Set.disjoint_left.mpr fun E hL hR ↦ by
      have h1 : E ≤ a k := hL.2; have h2 : b k ≤ E := hR.2; linarith
  have hint_split : ∫ E in specSet, g E =
      (∫ E in specSet ∩ Iic (a k), g E) + ∫ E in specSet ∩ Ici (b k), g E := by
    conv_lhs => rw [hspec_eq]
    exact setIntegral_union hdisj_LR (hSm.inter measurableSet_Ici)
      (hf_int.mono_set inter_subset_left) (hf_int.mono_set inter_subset_left)
  have hleft_ge : -(2 / (b k - a k)) ≤ ∫ E in specSet ∩ Iic (a k), g E := by
    have hpt : ∀ E ∈ specSet ∩ Iic (a k),
        -(2 / (b k - a k)) * reflectionlessDensity μ E ≤ g E := fun E ⟨_, hEa⟩ ↦ by
      dsimp [g]; have hEa' : E ≤ a k := hEa
      have hinv : ((b k - s) - E)⁻¹ ≤ 2 / (b k - a k) := by
        simpa [one_div, inv_div] using inv_anti₀ (half_pos hγk) (by linarith : (b k - a k) / 2 ≤ _)
      have hmul := mul_le_mul_of_nonneg_right hinv (reflectionlessDensity_nonneg μ E)
      rw [show E - (b k - s) = -((b k - s) - E) by ring, inv_neg, neg_mul]; linarith
    have hle_int : ∫ E in specSet ∩ Iic (a k), reflectionlessDensity μ E ≤ 1 :=
      (setIntegral_le_integral hw_int (.of_forall (reflectionlessDensity_nonneg μ))).trans_eq
        hint_w_eq
    calc -(2 / (b k - a k))
        ≤ -(2 / (b k - a k)) * ∫ E in specSet ∩ Iic (a k), reflectionlessDensity μ E := by
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hγk]
      _ = ∫ E in specSet ∩ Iic (a k), -(2 / (b k - a k)) * reflectionlessDensity μ E :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ E in specSet ∩ Iic (a k), g E :=
          setIntegral_mono_on (hw_int.const_mul _).integrableOn
            (hf_int.mono_set inter_subset_left) (hSm.inter measurableSet_Iic) hpt
  let U_N : Set ℝ := ⋃ n ∈ Finset.range N, shell n
  have hUN_sub : U_N ⊆ specSet ∩ Ici (b k) := iUnion₂_subset fun n _ ↦ hshell_sub n
  have hright_ge_UN : ∫ E in U_N, g E ≤ ∫ E in specSet ∩ Ici (b k), g E :=
    setIntegral_mono_set (hf_int.mono_set inter_subset_left)
      (ae_restrict_of_forall_mem (hSm.inter measurableSet_Ici) fun E ⟨_, hEge⟩ ↦ by
        dsimp [g]; have hEge' : b k ≤ E := hEge
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (reflectionlessDensity_nonneg μ E))
      hUN_sub.eventuallySubset
  have hshell_bound : ∀ n ∈ Finset.range N, c / 8 ≤ ∫ E in shell n, g E := fun n hn ↦ by
    have hrn_pos : 0 < r_seq n := hr_pos n
    have hs_rn : s < r_seq n := hs_rN.trans_le (hr_strictAnti.antitone (Finset.mem_range.mp hn).le)
    have hfloor_sh : ∀ᵐ E ∂(volume.restrict (shell n)), c ≤ reflectionlessDensity μ E :=
      (ae_restrict_iff' (hshell_m n)).mpr
        (((ae_restrict_iff' hSm).mp hfloor).mono fun E hE hsh ↦ hE hsh.1)
    have hfin_sh : IsFiniteMeasure (volume.restrict (shell n)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono inter_subset_right)
            (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)⟩
    have hpt_ae : ∀ᵐ E ∂(volume.restrict (shell n)), c / (2 * r_seq n) ≤ g E := by
      filter_upwards [ae_restrict_mem (hshell_m n), hfloor_sh] with E ⟨_, hE1, hE2⟩ hEc
      dsimp [g]; have hpos_sub : 0 < E - (b k - s) := by linarith [hr_pos (n + 1)]
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul (inv_anti₀ hpos_sub (by linarith)) hEc (by positivity)
        (inv_nonneg.mpr hpos_sub.le)
    calc c / 8
        = (r_seq n / 4) * (c / (2 * r_seq n)) := by field_simp [hrn_pos.ne']; ring
      _ ≤ (volume (shell n)).toReal * (c / (2 * r_seq n)) :=
          mul_le_mul_of_nonneg_right (hr_shell n) (by positivity)
      _ = ∫ _ in shell n, c / (2 * r_seq n) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ ∫ E in shell n, g E :=
          integral_mono_ae (integrable_const _)
            (hf_int.mono_set ((hshell_sub n).trans inter_subset_left)) hpt_ae
  have hUN_ge : (N : ℝ) * (c / 8) ≤ ∫ E in U_N, g E := by
    rw [integral_biUnion_finset (Finset.range N) (fun n _ ↦ hshell_m n)
      (fun i _ j _ hij ↦ hshell_disj hij)
      (fun n _ ↦ hf_int.mono_set ((hshell_sub n).trans inter_subset_left))]
    exact (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
      (N : ℝ) * (c / 8) = ∑ _ ∈ Finset.range N, (c / 8)).trans_le (Finset.sum_le_sum hshell_bound)
  have hN' : B + 2 / (b k - a k) < (N : ℝ) * (c / 8) :=
    (div_lt_iff₀ (by positivity : 0 < c / 8)).mp hN
  rw [hre_eq]; change B ≤ ∫ E in specSet, g E
  linarith [hint_split, hleft_ge, hright_ge_UN, hUN_ge, hN']

/-- **Strict Interiority of Canonical Gap Dirichlet Zeros**: under `IsGapConfig`,
`SummableSqrtCraig`, `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, and an a.e. positive
density floor `0 < c` on `gapSpectrum`, every canonical Dirichlet zero lies strictly inside its
open spectral gap: `dirichletZero μ (a k) (b k) ∈ Ioo (a k) (b k)` for all `k ∈ K`. -/
theorem dirichletZero_mem_Ioo_of_density_pos {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᵐ E ∂(volume.restrict (gapSpectrum b₀ a₀ K a b)), c ≤ reflectionlessDensity μ E)
    {k : ℤ} (hk : k ∈ K) :
    dirichletZero μ (a k) (b k) ∈ Ioo (a k) (b k) := by
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  have hγk : a k < b k := (hcfg.2.2.1 k hk).2.1
  have hgap : μ (Ioo (a k) (b k)) = 0 :=
    measure_mono_null (s := Ioo (a k) (b k)) (t := (gapSpectrum b₀ a₀ K a b)ᶜ)
      (fun E hE hES ↦ hES.2 (mem_iUnion₂.mpr ⟨k, hk, hE⟩)) hμ_def.2.1
  have hL := tendsto_re_borelTransform_gapL_atBot hcfg hcraig hμ hc hfloor hk
  have hR := tendsto_re_borelTransform_gapR_atTop hcfg hcraig hμ hc hfloor hk
  obtain ⟨s₁, hs₁_neg, hs₁_pos, hs₁_lt⟩ :=
    ((Filter.tendsto_atBot.mp hL (-1)).and (Ioo_mem_nhdsGT (sub_pos.mpr hγk))).exists
  let x₁ : ℝ := a k + s₁
  have hx₁_Ioo : x₁ ∈ Ioo (a k) (b k) := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  obtain ⟨s₂, hs₂_pos_val, hs₂_pos, hs₂_lt⟩ :=
    ((Filter.tendsto_atTop.mp hR 1).and (Ioo_mem_nhdsGT (sub_pos.mpr hx₁_Ioo.2))).exists
  let x₂ : ℝ := b k - s₂
  have hx₁₂ : x₁ ≤ x₂ := by dsimp [x₂]; linarith
  have hsub_Ioo : Icc x₁ x₂ ⊆ Ioo (a k) (b k) := fun t ht ↦
    ⟨hx₁_Ioo.1.trans_le ht.1, ht.2.trans_lt (by dsimp [x₂]; linarith)⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ (borelTransform μ (t : ℂ)).re) (Icc x₁ x₂) :=
    fun t ht ↦ (hasDerivAt_re_borelTransform_of_gap μ hgap
      (hsub_Ioo ht)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_Icc, hξ_zero⟩ := intermediate_value_Icc hx₁₂ hcont
    (⟨by dsimp [x₁]; linarith, by dsimp [x₂]; linarith⟩ :
      (0 : ℝ) ∈ Icc ((borelTransform μ (x₁ : ℂ)).re) ((borelTransform μ (x₂ : ℂ)).re))
  rw [(dirichletZero_eq_iff_re_eq_zero μ hgap (hsub_Ioo hξ_Icc)).mpr hξ_zero]
  exact hsub_Ioo hξ_Icc

/-- **Strict Positivity of Left Endpoint Residues under a Positive Density Floor**: if
`c ≤ reflectionlessDensity μ E` for a.e. `E ∈ gapSpectrum b₀ a₀ K a b` with `0 < c`, then
`0 < endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k` for all
`k ∈ gapIndexSet K`. -/
theorem endpointBetaL_pos_of_density_pos {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᵐ E ∂(volume.restrict (gapSpectrum b₀ a₀ K a b)), c ≤ reflectionlessDensity μ E)
    {k : ℤ} (hk : k ∈ gapIndexSet K) :
    0 < endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k := by
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  let ξ := fun j ↦ dirichletZero μ (a j) (b j)
  have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
  rw [gapIndexSet_def] at hk
  rcases mem_insert_iff.mp hk with rfl | hkK
  · have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
    have hcf : 0 < craigFactor b₀ a₀ K a b 0 := craigFactor_pos b₀ a₀ K a b 0
    exact lt_of_lt_of_le (by positivity) (endpointBetaL_zero_ge hcfg hcraig hξ)
  · have hξ_in := dirichletZero_mem_Ioo_of_density_pos hcfg hcraig hμ hc hfloor hkK
    obtain ⟨hb₀_lt, hak_lt_bk, hbk_lt⟩ := hcfg.2.2.1 k hkK
    have hnum : 0 < ξ k - a k := sub_pos.mpr hξ_in.1
    have hden1 : 0 < Real.sqrt (b k - a k) := Real.sqrt_pos.mpr (sub_pos.mpr hak_lt_bk)
    have hden2 : 0 < Real.sqrt ((a k - b₀) * (a₀ - a k)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hb₀_lt) (sub_pos.mpr (hak_lt_bk.trans hbk_lt)))
    have hcf : 0 < craigFactor b₀ a₀ K a b k := craigFactor_pos b₀ a₀ K a b k
    exact lt_of_lt_of_le (by positivity) (endpointBetaL_ge hcfg hcraig hξ hkK)

/-- **Strict Positivity of Right Endpoint Residues under a Positive Density Floor**: if
`c ≤ reflectionlessDensity μ E` for a.e. `E ∈ gapSpectrum b₀ a₀ K a b` with `0 < c`, then
`0 < endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k` for all
`k ∈ gapIndexSet K`. -/
theorem endpointBetaR_pos_of_density_pos {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᵐ E ∂(volume.restrict (gapSpectrum b₀ a₀ K a b)), c ≤ reflectionlessDensity μ E)
    {k : ℤ} (hk : k ∈ gapIndexSet K) :
    0 < endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k := by
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  let ξ := fun j ↦ dirichletZero μ (a j) (b j)
  have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
  rw [gapIndexSet_def] at hk
  rcases mem_insert_iff.mp hk with rfl | hkK
  · have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
    have hcf : 0 < craigFactor b₀ a₀ K a b 0 := craigFactor_pos b₀ a₀ K a b 0
    exact lt_of_lt_of_le (by positivity) (endpointBetaR_zero_ge hcfg hcraig hξ)
  · have hξ_in := dirichletZero_mem_Ioo_of_density_pos hcfg hcraig hμ hc hfloor hkK
    obtain ⟨hb₀_lt, hak_lt_bk, hbk_lt⟩ := hcfg.2.2.1 k hkK
    have hnum : 0 < b k - ξ k := sub_pos.mpr hξ_in.2
    have hden1 : 0 < Real.sqrt (b k - a k) := Real.sqrt_pos.mpr (sub_pos.mpr hak_lt_bk)
    have hden2 : 0 < Real.sqrt ((b k - b₀) * (a₀ - b k)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hb₀_lt.trans hak_lt_bk)) (sub_pos.mpr hbk_lt))
    have hcf : 0 < craigFactor b₀ a₀ K a b k := craigFactor_pos b₀ a₀ K a b k
    exact lt_of_lt_of_le (by positivity) (endpointBetaR_ge hcfg hcraig hξ hkK)

end InteriorDirichletZeros

/-! ### 2. One-Sided Lebesgue Density-One Lower Profiles at Spectral Edges -/

section DensityOneProfiles

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

private lemma tendsto_density_one_of_compl_null {U : Set ℝ} (hU : MeasurableSet U)
    {a_int b_int : ℝ → ℝ} (hlen : ∀ {r : ℝ}, 0 < r → b_int r - a_int r = r)
    (hcompl : Tendsto (fun r : ℝ ↦ (volume (Ioo (a_int r) (b_int r) \ U)).toReal / r)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ (volume (U ∩ Ioo (a_int r) (b_int r))).toReal / r) (𝓝[>] 0) (𝓝 1) := by
  have hsub_lim : Tendsto (fun r : ℝ ↦ 1 - (volume (Ioo (a_int r) (b_int r) \ U)).toReal / r)
      (𝓝[>] 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub hcompl
  rw [sub_zero] at hsub_lim
  refine hsub_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hfin_Ioo : volume (Ioo (a_int r) (b_int r)) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hfin1 : volume (U ∩ Ioo (a_int r) (b_int r)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) (lt_top_iff_ne_top.mpr hfin_Ioo))
  have hfin2 : volume (Ioo (a_int r) (b_int r) \ U) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) (lt_top_iff_ne_top.mpr hfin_Ioo))
  have hpart : volume (Ioo (a_int r) (b_int r)) =
      volume (U ∩ Ioo (a_int r) (b_int r)) + volume (Ioo (a_int r) (b_int r) \ U) := by
    rw [inter_comm, measure_inter_add_sdiff _ hU]
  have htoReal := congrArg ENNReal.toReal hpart
  rw [Real.volume_Ioo, hlen hr, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_add hfin1 hfin2]
    at htoReal
  field_simp [hr.ne']; linarith

/-- **One-Sided Lebesgue Density-One Lower Profile at Left Spectral Edges**: under `IsGapConfig`,
`SummableSqrtCraig`, and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, whenever
`k ∈ gapIndexSet K` satisfies `0 < β_{k,-}(μ)`, the measurable set of spectral points
`E < gapEndpointL b₀ a₀ a k` where `reflectionlessDensity μ E` dominates half the leading
square-root profile `β_{k,-}(μ) / (2 π √(gapEndpointL b₀ a₀ a k - E))` has left Lebesgue density
`1` at `gapEndpointL b₀ a₀ a k`. -/
theorem tendsto_density_edge_left {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {k : ℤ} (hk : k ∈ gapIndexSet K)
    (hβ_pos : 0 < endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k) :
    let eL := gapEndpointL b₀ a₀ a k
    let βL := endpointBetaL b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k
    let U := {E ∈ gapSpectrum b₀ a₀ K a b ∩ Iio eL |
      βL / (2 * Real.pi * Real.sqrt (eL - E)) ≤ reflectionlessDensity μ E}
    MeasurableSet U ∧
      Tendsto (fun r : ℝ ↦ (volume (U ∩ Ioo (eL - r) eL)).toReal / r) (𝓝[>] 0) (𝓝 1) := by
  classical
  intro eL βL U
  have hSm : MeasurableSet (gapSpectrum b₀ a₀ K a b) :=
    (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hU_meas : MeasurableSet U :=
    (hSm.inter measurableSet_Iio).inter
      (measurableSet_le (by fun_prop) (measurable_reflectionlessDensity μ))
  refine ⟨hU_meas, tendsto_density_one_of_compl_null hU_meas (fun _ ↦ by ring) ?_⟩
  obtain ⟨hw_int, _, hae_out⟩ := integrable_and_integral_reflectionlessDensity hcfg hcraig hμ
  obtain ⟨err, herr_lim, herr_bd⟩ := (tendsto_sup_edge_l1_left hcfg hcraig hk).1
  refine squeeze_zero'
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ div_nonneg ENNReal.toReal_nonneg hr.le)
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_)
    (by simpa using herr_lim.const_mul (2 * Real.pi / βL))
  let B : Set ℝ := Ioo (eL - r) eL \ U
  have hB_meas : MeasurableSet B := measurableSet_Ioo.diff hU_meas
  have hB_sub : B ⊆ Ioo (eL - r) eL := sdiff_subset
  let fE : ℝ → ℝ := fun E ↦ |reflectionlessDensity μ E - βL / (Real.pi * Real.sqrt (eL - E))|
  have hfE_int : IntegrableOn fE (Ioo (eL - r) eL) volume := by
    have hprof_ii : IntervalIntegrable (fun E : ℝ ↦ βL / (Real.pi * Real.sqrt (eL - E)))
        volume (eL - r) eL := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 r :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := (h1.const_mul (βL / Real.pi)).symm.comp_sub_left eL
      rw [sub_zero] at h2
      refine h2.congr fun E hE ↦ ?_
      rw [uIoc_of_le (by linarith)] at hE
      rw [Real.rpow_neg (by linarith [hE.2]), ← Real.sqrt_eq_rpow]
      field_simp [Real.pi_ne_zero]
    have hprof_int : IntegrableOn (fun E : ℝ ↦ βL / (Real.pi * Real.sqrt (eL - E)))
        (Ioo (eL - r) eL) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hprof_ii
    exact (hw_int.integrableOn.sub hprof_int).norm
  have hchg : (Real.sqrt r)⁻¹ * ∫ E in Ioo (eL - r) eL, fE E =
      ∫ s in Ioo (0 : ℝ) 1,
        |Real.sqrt r * reflectionlessDensity μ (eL - r * s) - βL / (Real.pi * Real.sqrt s)| := by
    have h1 : ∫ s in Ioo (0 : ℝ) 1,
        |Real.sqrt r * reflectionlessDensity μ (eL - r * s) - βL / (Real.pi * Real.sqrt s)| =
        ∫ s in (0 : ℝ)..1, Real.sqrt r * fE (eL - r * s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, _⟩ ↦ ?_
      dsimp [fE]
      rw [show eL - (eL - r * s) = r * s by ring, Real.sqrt_mul hr.le]
      have heq_in : Real.sqrt r * (reflectionlessDensity μ (eL - r * s) -
          βL / (Real.pi * (Real.sqrt r * Real.sqrt s))) =
          Real.sqrt r * reflectionlessDensity μ (eL - r * s) -
            βL / (Real.pi * Real.sqrt s) := by
        rw [mul_sub]; congr 1
        field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hs0).ne', Real.pi_ne_zero]
      rw [← heq_in, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hr)]
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_mul fE hr.ne' eL]
    simp only [mul_one, mul_zero, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← mul_assoc]
    congr 1
    calc (Real.sqrt r)⁻¹ = Real.sqrt r * (Real.sqrt r * Real.sqrt r)⁻¹ := by
          rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']
      _ = Real.sqrt r * r⁻¹ := by rw [Real.mul_self_sqrt hr.le]
  have hpt_B : ∀ᵐ E : ℝ ∂(volume.restrict B), βL / (2 * Real.pi * Real.sqrt r) ≤ fE E := by
    filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hae_out] with E ⟨hEI, hnotU⟩ h0
    have hE1 : eL - r < E := hEI.1
    have hE2 : E < eL := hEI.2
    have hpos : 0 < eL - E := by linarith
    let halfProf : ℝ := βL / (2 * Real.pi * Real.sqrt (eL - E))
    have hhalf_pos : 0 < halfProf :=
      div_pos hβ_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hpos))
    have hw_lt : reflectionlessDensity μ E < halfProf := by
      by_cases hES : E ∈ gapSpectrum b₀ a₀ K a b
      · by_contra! hge
        exact hnotU ⟨⟨hES, hE2⟩, hge⟩
      · rw [h0 hES]; exact hhalf_pos
    have hhalf : βL / (Real.pi * Real.sqrt (eL - E)) = 2 * halfProf := by
      dsimp [halfProf]; field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hpos).ne']
    have hdiff : halfProf ≤ fE E := by
      dsimp [fE]
      rw [hhalf, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hmono : βL / (2 * Real.pi * Real.sqrt r) ≤ halfProf := by
      have hsq : Real.sqrt (eL - E) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
      exact div_le_div_of_nonneg_left hβ_pos.le
        (mul_pos (by positivity) (Real.sqrt_pos.mpr hpos))
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    exact hmono.trans hdiff
  have hfin_B : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hB_sub)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)⟩
  have hcheb : (volume B).toReal * (βL / (2 * Real.pi * Real.sqrt r)) ≤
      ∫ E in Ioo (eL - r) eL, fE E := by
    calc (volume B).toReal * (βL / (2 * Real.pi * Real.sqrt r))
        = ∫ _ in B, βL / (2 * Real.pi * Real.sqrt r) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ ∫ E in B, fE E :=
          integral_mono_ae (integrable_const _) (hfE_int.mono_set hB_sub) hpt_B
      _ ≤ ∫ E in Ioo (eL - r) eL, fE E :=
          setIntegral_mono_set hfE_int (.of_forall fun _ ↦ abs_nonneg _) hB_sub.eventuallySubset
  have hident : (volume B).toReal / r =
      ((volume B).toReal * (βL / (2 * Real.pi * Real.sqrt r))) *
        ((2 * Real.pi / βL) * (Real.sqrt r)⁻¹) := by
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne', hβ_pos.ne', Real.pi_ne_zero]
    rw [hsq, mul_div_cancel_right₀ _ hβ_pos.ne']
  rw [hident]
  calc ((volume B).toReal * (βL / (2 * Real.pi * Real.sqrt r))) *
        ((2 * Real.pi / βL) * (Real.sqrt r)⁻¹)
      ≤ (∫ E in Ioo (eL - r) eL, fE E) * ((2 * Real.pi / βL) * (Real.sqrt r)⁻¹) :=
        mul_le_mul_of_nonneg_right hcheb (by positivity)
    _ = (2 * Real.pi / βL) * ((Real.sqrt r)⁻¹ * ∫ E in Ioo (eL - r) eL, fE E) := by ring
    _ ≤ (2 * Real.pi / βL) * err r := by
        rw [hchg]; exact mul_le_mul_of_nonneg_left (herr_bd hr hμ) (by positivity)

/-- **One-Sided Lebesgue Density-One Lower Profile at Right Spectral Edges**: under `IsGapConfig`,
`SummableSqrtCraig`, and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, whenever
`k ∈ gapIndexSet K` satisfies `0 < β_{k,+}(μ)`, the measurable set of spectral points
`E > gapEndpointR b₀ a₀ b k` where `reflectionlessDensity μ E` dominates half the leading
square-root profile `β_{k,+}(μ) / (2 π √(E - gapEndpointR b₀ a₀ b k))` has right Lebesgue density
`1` at `gapEndpointR b₀ a₀ b k`. -/
theorem tendsto_density_edge_right {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {k : ℤ} (hk : k ∈ gapIndexSet K)
    (hβ_pos : 0 < endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k) :
    let eR := gapEndpointR b₀ a₀ b k
    let βR := endpointBetaR b₀ a₀ K a b (fun j ↦ dirichletZero μ (a j) (b j)) k
    let U := {E ∈ gapSpectrum b₀ a₀ K a b ∩ Ioi eR |
      βR / (2 * Real.pi * Real.sqrt (E - eR)) ≤ reflectionlessDensity μ E}
    MeasurableSet U ∧
      Tendsto (fun r : ℝ ↦ (volume (U ∩ Ioo eR (eR + r))).toReal / r) (𝓝[>] 0) (𝓝 1) := by
  classical
  intro eR βR U
  have hSm : MeasurableSet (gapSpectrum b₀ a₀ K a b) :=
    (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hU_meas : MeasurableSet U :=
    (hSm.inter measurableSet_Ioi).inter
      (measurableSet_le (by fun_prop) (measurable_reflectionlessDensity μ))
  refine ⟨hU_meas, tendsto_density_one_of_compl_null hU_meas (fun _ ↦ by ring) ?_⟩
  obtain ⟨hw_int, _, hae_out⟩ := integrable_and_integral_reflectionlessDensity hcfg hcraig hμ
  obtain ⟨err, herr_lim, herr_bd⟩ := (tendsto_sup_edge_l1_right hcfg hcraig hk).1
  refine squeeze_zero'
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ div_nonneg ENNReal.toReal_nonneg hr.le)
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_)
    (by simpa using herr_lim.const_mul (2 * Real.pi / βR))
  let B : Set ℝ := Ioo eR (eR + r) \ U
  have hB_meas : MeasurableSet B := measurableSet_Ioo.diff hU_meas
  have hB_sub : B ⊆ Ioo eR (eR + r) := sdiff_subset
  let fE : ℝ → ℝ := fun E ↦ |reflectionlessDensity μ E - βR / (Real.pi * Real.sqrt (E - eR))|
  have hfE_int : IntegrableOn fE (Ioo eR (eR + r)) volume := by
    have hprof_ii : IntervalIntegrable (fun E : ℝ ↦ βR / (Real.pi * Real.sqrt (E - eR)))
        volume eR (eR + r) := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 r :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := (h1.const_mul (βR / Real.pi)).comp_sub_right eR
      rw [zero_add, add_comm r eR] at h2
      refine h2.congr fun E hE ↦ ?_
      rw [uIoc_of_le (by linarith)] at hE
      rw [Real.rpow_neg (by linarith [hE.1]), ← Real.sqrt_eq_rpow]
      field_simp [Real.pi_ne_zero]
    have hprof_int : IntegrableOn (fun E : ℝ ↦ βR / (Real.pi * Real.sqrt (E - eR)))
        (Ioo eR (eR + r)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hprof_ii
    exact (hw_int.integrableOn.sub hprof_int).norm
  have hchg : (Real.sqrt r)⁻¹ * ∫ E in Ioo eR (eR + r), fE E =
      ∫ s in Ioo (0 : ℝ) 1,
        |Real.sqrt r * reflectionlessDensity μ (eR + r * s) - βR / (Real.pi * Real.sqrt s)| := by
    have h1 : ∫ s in Ioo (0 : ℝ) 1,
        |Real.sqrt r * reflectionlessDensity μ (eR + r * s) - βR / (Real.pi * Real.sqrt s)| =
        ∫ s in (0 : ℝ)..1, Real.sqrt r * fE (eR + r * s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s ⟨hs0, _⟩ ↦ ?_
      dsimp [fE]
      rw [show eR + r * s - eR = r * s by ring, Real.sqrt_mul hr.le]
      have heq_in : Real.sqrt r * (reflectionlessDensity μ (eR + r * s) -
          βR / (Real.pi * (Real.sqrt r * Real.sqrt s))) =
          Real.sqrt r * reflectionlessDensity μ (eR + r * s) -
            βR / (Real.pi * Real.sqrt s) := by
        rw [mul_sub]; congr 1
        field_simp [(Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr hs0).ne', Real.pi_ne_zero]
      rw [← heq_in, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hr)]
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_mul fE hr.ne' eR]
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← mul_assoc]
    congr 1
    calc (Real.sqrt r)⁻¹ = Real.sqrt r * (Real.sqrt r * Real.sqrt r)⁻¹ := by
          rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']
      _ = Real.sqrt r * r⁻¹ := by rw [Real.mul_self_sqrt hr.le]
  have hpt_B : ∀ᵐ E : ℝ ∂(volume.restrict B), βR / (2 * Real.pi * Real.sqrt r) ≤ fE E := by
    filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae hae_out] with E ⟨hEI, hnotU⟩ h0
    have hE1 : eR < E := hEI.1
    have hE2 : E < eR + r := hEI.2
    have hpos : 0 < E - eR := by linarith
    let halfProf : ℝ := βR / (2 * Real.pi * Real.sqrt (E - eR))
    have hhalf_pos : 0 < halfProf :=
      div_pos hβ_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hpos))
    have hw_lt : reflectionlessDensity μ E < halfProf := by
      by_cases hES : E ∈ gapSpectrum b₀ a₀ K a b
      · by_contra! hge
        exact hnotU ⟨⟨hES, hE1⟩, hge⟩
      · rw [h0 hES]; exact hhalf_pos
    have hhalf : βR / (Real.pi * Real.sqrt (E - eR)) = 2 * halfProf := by
      dsimp [halfProf]; field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hpos).ne']
    have hdiff : halfProf ≤ fE E := by
      dsimp [fE]
      rw [hhalf, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hmono : βR / (2 * Real.pi * Real.sqrt r) ≤ halfProf := by
      have hsq : Real.sqrt (E - eR) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
      exact div_le_div_of_nonneg_left hβ_pos.le
        (mul_pos (by positivity) (Real.sqrt_pos.mpr hpos))
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    exact hmono.trans hdiff
  have hfin_B : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hB_sub)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)⟩
  have hcheb : (volume B).toReal * (βR / (2 * Real.pi * Real.sqrt r)) ≤
      ∫ E in Ioo eR (eR + r), fE E := by
    calc (volume B).toReal * (βR / (2 * Real.pi * Real.sqrt r))
        = ∫ _ in B, βR / (2 * Real.pi * Real.sqrt r) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ ∫ E in B, fE E :=
          integral_mono_ae (integrable_const _) (hfE_int.mono_set hB_sub) hpt_B
      _ ≤ ∫ E in Ioo eR (eR + r), fE E :=
          setIntegral_mono_set hfE_int (.of_forall fun _ ↦ abs_nonneg _) hB_sub.eventuallySubset
  have hident : (volume B).toReal / r =
      ((volume B).toReal * (βR / (2 * Real.pi * Real.sqrt r))) *
        ((2 * Real.pi / βR) * (Real.sqrt r)⁻¹) := by
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne', hβ_pos.ne', Real.pi_ne_zero]
    rw [hsq, mul_div_cancel_right₀ _ hβ_pos.ne']
  rw [hident]
  calc ((volume B).toReal * (βR / (2 * Real.pi * Real.sqrt r))) *
        ((2 * Real.pi / βR) * (Real.sqrt r)⁻¹)
      ≤ (∫ E in Ioo eR (eR + r), fE E) * ((2 * Real.pi / βR) * (Real.sqrt r)⁻¹) :=
        mul_le_mul_of_nonneg_right hcheb (by positivity)
    _ = (2 * Real.pi / βR) * ((Real.sqrt r)⁻¹ * ∫ E in Ioo eR (eR + r), fE E) := by ring
    _ ≤ (2 * Real.pi / βR) * err r := by
        rw [hchg]; exact mul_le_mul_of_nonneg_left (herr_bd hr hμ) (by positivity)

end DensityOneProfiles

/-! ### 3. Direct `SummableSqrtCraig` Specializations of Averaged and Sharp Fourier Decay -/

section FourierDecaySpecializations

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

private lemma poleExpansion_of_isReflectionlessOn [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    IsProbabilityMeasure μ ∧
      μ (Icc b₀ a₀)ᶜ = 0 ∧
      μ = volume.withDensity (fun E ↦ ENNReal.ofReal (reflectionlessDensity μ E)) ∧
      (∀ k ∈ gapIndexSet K, 0 ≤ βL k) ∧
      (∀ k ∈ gapIndexSet K, 0 ≤ βR k) ∧
      Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k + βR k else 0) ∧
      Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0) ∧
      (∀ z : ℂ, 0 < z.im →
        (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
          ∑' k : ℤ, if k ∈ gapIndexSet K then
            (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
              (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
          else 0) ∧
      (∀ᵐ x : ℝ ∂volume, reflectionlessDensity μ x = 0 ∨
        Real.pi ^ 2 * reflectionlessDensity μ x ^ 2 =
          ∑' k : ℤ, if k ∈ gapIndexSet K then
            βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) + βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k)
          else 0) := by
  intro ξ βL βR
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
  have hsupp : μ (Icc b₀ a₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (gapSpectrum_subset_Icc b₀ a₀ K a b)) hμ_def.2.1
  have hμw := (absolutelyContinuous_of_isReflectionlessOn hcfg hcraig hμ).2
  have hβL_nn : ∀ k ∈ gapIndexSet K, 0 ≤ βL k := fun k hk ↦
    endpointBetaL_nonneg hξ (by rwa [gapIndexSet_def] at hk)
  have hβR_nn : ∀ k ∈ gapIndexSet K, 0 ≤ βR k := fun k hk ↦
    endpointBetaR_nonneg hξ (by rwa [gapIndexSet_def] at hk)
  have hsum1 := summable_endpointBeta_add hcfg hcraig hξ
  have hsum2 := summable_endpointBeta_sq_add hcfg hcraig hξ
  have hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0 := fun z hz ↦ by
    rw [← borelTransform_def]
    exact (borelTransform_sq_eq_tsum hcfg hcraig hμ
      (fun E _ h ↦ hz.ne' (by simpa using congrArg Complex.im h))).2
  have hdens := (sq_reflectionlessDensity_ae_eq hcfg hcraig hμ).2.mono fun _ h ↦ h.2.2
  exact ⟨hμ_def.1, hsupp, hμw, hβL_nn, hβR_nn, hsum1, hsum2, hpf, hdens⟩

private lemma two_div_le_tsum_endpointBeta_sq [DecidablePred (· ∈ gapIndexSet K)] {ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) :
    2 / ((a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) ≤
      ∑' k : ℤ, if k ∈ gapIndexSet K then
        endpointBetaL b₀ a₀ K a b ξ k ^ 2 + endpointBetaR b₀ a₀ K a b ξ k ^ 2 else 0 := by
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have hcf0 : 0 < craigFactor b₀ a₀ K a b 0 := craigFactor_pos b₀ a₀ K a b 0
  have h0_mem : (0 : ℤ) ∈ gapIndexSet K := by rw [gapIndexSet_def]; exact mem_insert 0 K
  have hsum2 := summable_endpointBeta_sq_add hcfg hcraig hξ
  have hle_tsum := hsum2.le_tsum 0 fun k _ ↦ by split_ifs <;> positivity
  simp only [h0_mem, ↓reduceIte] at hle_tsum
  have hL := pow_le_pow_left₀ (by positivity) (endpointBetaL_zero_ge hcfg hcraig hξ) 2
  have hR := pow_le_pow_left₀ (by positivity) (endpointBetaR_zero_ge hcfg hcraig hξ) 2
  have hsq : (Real.sqrt (a₀ - b₀) * craigFactor b₀ a₀ K a b 0)⁻¹ ^ 2 =
      1 / ((a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) := by
    rw [inv_pow, mul_pow, Real.sq_sqrt hγ0.le, one_div]
  rw [hsq] at hL hR
  have htwo : 2 / ((a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) =
      1 / ((a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) +
        1 / ((a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) := by ring
  linarith

/-- **Exact Logarithmic Time-Averaged Fourier Decay for Reflectionless Measures**: under
`IsGapConfig`, `SummableSqrtCraig`, and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`,
`(log T)⁻¹ ∫_0^T ‖measureFourier μ t‖² dt` converges as `T → +∞` to
`π⁻¹ ∑_{k ∈ K₀} (β_{k,-}(μ)² + β_{k,+}(μ)²)`, which is bounded below uniformly by
`2 / (π (a₀ - b₀) C₀²) > 0`. -/
theorem tendsto_avg_measureFourier_of_isReflectionlessOn [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2) atTop
      (𝓝 (Real.pi⁻¹ * ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)) ∧
      2 / (Real.pi * (a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) ≤
        Real.pi⁻¹ * (∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0) ∧
      0 < Real.pi⁻¹ * ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0 := by
  intro ξ βL βR
  obtain ⟨hprob, hsupp, _, _, _, _, hsum2, hpf, _⟩ :=
    poleExpansion_of_isReflectionlessOn hcfg hcraig hμ
  let _ : IsProbabilityMeasure μ := hprob
  have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
  obtain ⟨htend, hpos⟩ :=
    tendsto_integral_norm_sq_measureFourier_div_log_of_poleExpansion hcfg μ hsupp hsum2 hpf
  have hfloor := mul_le_mul_of_nonneg_left (two_div_le_tsum_endpointBeta_sq hcfg hcraig hξ)
    (inv_nonneg.mpr Real.pi_pos.le)
  have heq : Real.pi⁻¹ * (2 / ((a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2)) =
      2 / (Real.pi * (a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2) := by
    field_simp [Real.pi_ne_zero]
  rw [heq] at hfloor
  exact ⟨htend, hfloor, hpos⟩

/-- **Sharp `L¹` Poisson Smoothing Error for Reflectionless Measures**: under `IsGapConfig`,
`SummableSqrtCraig`, and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, for every `y > 0`,
`∫ x, |reflectionlessDensity μ x - poissonSmooth μ y x| ≤`
`(16 / π) √y ∑_{k ∈ K₀} (β_{k,-} + β_{k,+})`. -/
theorem l1_poissonSmooth_error_le_of_isReflectionlessOn [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {y : ℝ} (hy : 0 < y) :
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    ∫ x : ℝ, |reflectionlessDensity μ x - poissonSmooth μ y x| ≤
      (16 / Real.pi) * Real.sqrt y *
        ∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0 := by
  intro ξ βL βR
  obtain ⟨hprob, _, hμw, hβL, hβR, hsum1, _, hpf, hdens⟩ :=
    poleExpansion_of_isReflectionlessOn hcfg hcraig hμ
  let _ : IsProbabilityMeasure μ := hprob
  exact l1_poissonSmooth_error_le_of_poleExpansion (b₀ := b₀) (a₀ := a₀) (a := a) (b := b)
    μ (measurable_reflectionlessDensity μ) (reflectionlessDensity_nonneg μ) hμw
    hβL hβR hsum1 hpf hdens hy

/-- **Sharp Pointwise Inverse-Square-Root Fourier Decay for Reflectionless Measures**: under
`IsGapConfig`, `SummableSqrtCraig`, and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, for every
`t : ℝ` with `1 ≤ |t|`,
`‖measureFourier μ t‖ ≤ (16 / (π (1 - e⁻¹))) (∑_{k ∈ K₀} (β_{k,-} + β_{k,+})) (√|t|)⁻¹`. -/
theorem norm_measureFourier_le_of_isReflectionlessOn [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {t : ℝ} (ht : 1 ≤ |t|) :
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    ‖measureFourier μ t‖ ≤
      (16 / (Real.pi * (1 - Real.exp (-1)))) *
        (∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0) * (Real.sqrt |t|)⁻¹ := by
  intro ξ βL βR
  obtain ⟨hprob, _, hμw, hβL, hβR, hsum1, _, hpf, hdens⟩ :=
    poleExpansion_of_isReflectionlessOn hcfg hcraig hμ
  let _ : IsProbabilityMeasure μ := hprob
  have ht_pos : 0 < |t| := lt_of_lt_of_le one_pos ht
  have hbd := norm_measureFourier_le_of_poleExpansion (b₀ := b₀) (a₀ := a₀) (a := a) (b := b)
    μ (measurable_reflectionlessDensity μ) (reflectionlessDensity_nonneg μ) hμw
    hβL hβR hsum1 hpf hdens ht
  rwa [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow] at hbd

/-- **Uniform Measure-Independent `O((1 + |t|)^{-1/2})` Fourier Decay**: under `IsGapConfig` and
`SummableSqrtCraig`, the explicit constant
`C_Σ' = max √2 ((8 / (1 - e⁻¹)) * craigEnvelopeConst b₀ a₀ K a b)` depends **only** on the gap
geometry `(b₀, a₀, K, a, b)` (via `∑_{k ∈ K₀} √γ_k C_k`) and satisfies
`‖measureFourier μ t‖ ≤ C_Σ' * (1 + |t|)^{-1/2}` for **every** reflectionless measure `μ` on
`gapSpectrum b₀ a₀ K a b` and **every** `t ∈ ℝ`. -/
theorem norm_measureFourier_le_uniform_of_isReflectionlessOn
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b) :
    let C_unif := max (Real.sqrt 2) ((8 / (1 - Real.exp (-1))) * craigEnvelopeConst b₀ a₀ K a b)
    0 < C_unif ∧
      ∀ {μ : Measure ℝ}, IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b) →
        ∀ t : ℝ, ‖measureFourier μ t‖ ≤ C_unif * (1 + |t|) ^ (-(1 / 2 : ℝ)) := by
  classical
  intro C_unif
  refine ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) (le_max_left _ _), fun {μ} hμ t ↦ ?_⟩
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  have h1_pos : 0 < 1 + |t| := by positivity
  have hrpow_eq : (1 + |t|) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + |t|))⁻¹ := by
    rw [Real.rpow_neg h1_pos.le, Real.sqrt_eq_rpow]
  rw [hrpow_eq]
  rcases lt_or_ge |t| 1 with ht_lt | ht_ge
  · have hsqrt_le : Real.sqrt (1 + |t|) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    have hinv_ge : (Real.sqrt 2)⁻¹ ≤ (Real.sqrt (1 + |t|))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr h1_pos) hsqrt_le
    calc ‖measureFourier μ t‖
        ≤ μ.real univ := norm_measureFourier_le μ t
      _ = 1 := probReal_univ
      _ = Real.sqrt 2 * (Real.sqrt 2)⁻¹ :=
          (mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne').symm
      _ ≤ C_unif * (Real.sqrt (1 + |t|))⁻¹ :=
          mul_le_mul (le_max_left _ _) hinv_ge (by positivity) (by positivity)
  · have hpt := norm_measureFourier_le_of_isReflectionlessOn hcfg hcraig hμ ht_ge
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    have hξ : IsDirichletData K a b ξ := fun j hj ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 j hj).2.1
    have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
    have hc_exp : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hsum1 := summable_endpointBeta_add hcfg hcraig hξ
    have hsum_craig := summable_sqrt_gapLength_mul_craigFactor hcraig
    let wt : ℤ → ℝ := fun k ↦
      if k ∈ gapIndexSet K then
        Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0
    have hwt_nn : ∀ k, 0 ≤ wt k := fun k ↦ by
      dsimp [wt]; split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le
      · exact le_rfl
    have htsum_le : (∑' k : ℤ, if k ∈ gapIndexSet K then
          endpointBetaL b₀ a₀ K a b ξ k + endpointBetaR b₀ a₀ K a b ξ k else 0) ≤
        (2 * Real.sqrt 2 / (a₀ - b₀)) * ∑' k : ℤ, wt k := by
      rw [← tsum_mul_left]
      refine hsum1.tsum_le_tsum (fun k ↦ ?_) (hsum_craig.mul_left _)
      dsimp [wt]; split_ifs with hk
      · have hk' : k ∈ insert 0 K := by rwa [← gapIndexSet_def]
        have hL := endpointBetaL_le hcfg hcraig hξ hk'
        have hR := endpointBetaR_le hcfg hcraig hξ hk'
        have hrhs : 2 * Real.sqrt 2 / (a₀ - b₀) *
            (Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k) =
            2 * (Real.sqrt 2 / (a₀ - b₀) * Real.sqrt (gapLength b₀ a₀ a b k) *
              craigFactor b₀ a₀ K a b k) := by ring
        linarith
      · simp
    have hsqrt_t : (Real.sqrt |t|)⁻¹ ≤ Real.sqrt 2 * (Real.sqrt (1 + |t|))⁻¹ := by
      have hsq : Real.sqrt (1 + |t|) ≤ Real.sqrt 2 * Real.sqrt |t| :=
        (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_mul (by norm_num) |t|)
      have hinv := inv_anti₀ (Real.sqrt_pos.mpr h1_pos) hsq
      rw [mul_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg 2)
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul] at hmul
    have hconst_eq : (16 / (Real.pi * (1 - Real.exp (-1)))) *
        ((2 * Real.sqrt 2 / (a₀ - b₀)) * ∑' k : ℤ, wt k) *
        Real.sqrt 2 = (8 / (1 - Real.exp (-1))) * craigEnvelopeConst b₀ a₀ K a b := by
      rw [craigEnvelopeConst_eq_tsum]
      change (16 / (Real.pi * (1 - Real.exp (-1)))) *
        ((2 * Real.sqrt 2 / (a₀ - b₀)) * ∑' k : ℤ, wt k) * Real.sqrt 2 =
        (8 / (1 - Real.exp (-1))) * ((8 / (Real.pi * (a₀ - b₀))) * ∑' k : ℤ, wt k)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.pi_ne_zero, hc_exp.ne', hγ0.ne']
      rw [hsq2]; ring
    calc ‖measureFourier μ t‖
        ≤ (16 / (Real.pi * (1 - Real.exp (-1)))) *
            (∑' k : ℤ, if k ∈ gapIndexSet K then
              endpointBetaL b₀ a₀ K a b ξ k + endpointBetaR b₀ a₀ K a b ξ k else 0) *
            (Real.sqrt |t|)⁻¹ := hpt
      _ ≤ (16 / (Real.pi * (1 - Real.exp (-1)))) *
            ((2 * Real.sqrt 2 / (a₀ - b₀)) * ∑' k : ℤ, wt k) *
            (Real.sqrt 2 * (Real.sqrt (1 + |t|))⁻¹) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left htsum_le (by positivity)) hsqrt_t
            (by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg hwt_nn)))
      _ = ((8 / (1 - Real.exp (-1))) * craigEnvelopeConst b₀ a₀ K a b) *
            (Real.sqrt (1 + |t|))⁻¹ := by rw [← mul_assoc, hconst_eq]
      _ ≤ C_unif * (Real.sqrt (1 + |t|))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Sharpness Lower Bound for Pointwise Fourier Decay of Reflectionless Measures**: under
`IsGapConfig`, `SummableSqrtCraig`, and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`,
`limsup_{|t| → ∞} √|t| ‖measureFourier μ t‖ ≥ √(π⁻¹ ∑_{k ∈ K₀} (β_{k,-}² + β_{k,+}²))`, expressed
both in elementary `∀ M < L_♯, ∀ T₀, ∃ t` form and as an `EReal` `Filter.limsup` inequality,
together with the explicit `μ`-independent positive floor
`0 < √(2 / (π (a₀ - b₀) C₀²)) ≤ L_♯`. -/
theorem limsup_sqrt_mul_norm_measureFourier_ge_of_isReflectionlessOn
    [DecidablePred (· ∈ gapIndexSet K)] {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    let ξ := fun j ↦ dirichletZero μ (a j) (b j)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    let L_sharp := Real.sqrt
      (Real.pi⁻¹ * ∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)
    let c_floor := Real.sqrt (2 / (Real.pi * (a₀ - b₀) * craigFactor b₀ a₀ K a b 0 ^ 2))
    0 < c_floor ∧
      c_floor ≤ L_sharp ∧
      (∀ M < L_sharp, ∀ T₀ : ℝ, ∃ t : ℝ, T₀ ≤ |t| ∧ M < Real.sqrt |t| * ‖measureFourier μ t‖) ∧
      ((L_sharp : ℝ) : EReal) ≤
        Filter.limsup (fun t : ℝ ↦ ((Real.sqrt |t| * ‖measureFourier μ t‖ : ℝ) : EReal))
          (Filter.comap abs atTop) := by
  intro ξ βL βR L_sharp c_floor
  have hμ_def := (isReflectionlessOn_iff μ (gapSpectrum b₀ a₀ K a b)).mp hμ
  let _ : IsProbabilityMeasure μ := hμ_def.1
  obtain ⟨havg, hfloor_sq, hpos_sq⟩ :=
    tendsto_avg_measureFourier_of_isReflectionlessOn hcfg hcraig hμ
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have hcf0 : 0 < craigFactor b₀ a₀ K a b 0 := craigFactor_pos b₀ a₀ K a b 0
  have hc_pos : 0 < c_floor := Real.sqrt_pos.mpr (by positivity)
  have hc_le : c_floor ≤ L_sharp := Real.sqrt_le_sqrt hfloor_sq
  obtain ⟨_, habs_form, hereal⟩ :=
    limsup_sqrt_mul_norm_measureFourier_ge_of_avg μ hpos_sq.le havg
  exact ⟨hc_pos, hc_le, habs_form, hereal⟩

end FourierDecaySpecializations

end Reflectionless
