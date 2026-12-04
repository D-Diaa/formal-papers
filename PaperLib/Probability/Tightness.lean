module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Tight Families of Random Variables, Truncated Expectations, and Change-of-Measure Criteria

This module develops general Layer 3 probability infrastructure for tightness of filter-indexed
families of random variables, supremum-norm tightness on compact intervals `[0, t]`, truncated
expectation characterizations of convergence in measure, and change-of-measure (Girsanov-type)
$L^r$ tightness and convergence-in-probability criteria.

## Main declarations

- `ProbabilityTheory.IsTightENormFamily`, `ProbabilityTheory.isTightENormFamily_iff_ennreal`,
  `ProbabilityTheory.isTightENormFamily_iff_tendsto_limsup`,
  `ProbabilityTheory.isTightENormFamily_of_lintegral_rpow_le`:
  extended-nonnegative tightness along an arbitrary filter `l`, limsup characterization, and Markov
  $L^r$ criterion.
- `ProbabilityTheory.IsTightFamily`, `ProbabilityTheory.isTightFamily_iff_tendsto_limsup`,
  `ProbabilityTheory.isTightFamily_principal_iff_isTightMeasureSet_image`,
  `ProbabilityTheory.isTightFamily_top_iff_isTightMeasureSet_range`,
  `ProbabilityTheory.IsTightFamily.of_tendstoInMeasure`,
  `ProbabilityTheory.IsTightFamily.tendstoInMeasure_smul_zero`,
  `ProbabilityTheory.isTightFamily_inv_smul_of_lintegral_rpow_le`:
  normed-space tightness along a filter, exact equivalence with Mathlib's `IsTightMeasureSet` on
  proper normed spaces, algebraic closure, dominance, and convergence-in-measure bridges.
- `ProbabilityTheory.supENormIcc`, `ProbabilityTheory.supENormIcc_smul`,
  `ProbabilityTheory.supENormIcc_eq_ofReal_sSup`, `ProbabilityTheory.IsTightSupNormIcc`,
  `ProbabilityTheory.isTightSupNormIcc_smul_iff`, `ProbabilityTheory.IsTightSupNormIcc.eval`,
  `ProbabilityTheory.IsTightSupNormIcc.eval_random_time`:
  junk-free `ℝ≥0∞`-valued pathwise supremum norm on `[0, t]` and supremum-norm tightness.
- `ProbabilityTheory.tendstoInMeasure_zero_iff_tendsto_lintegral_min_rpow_one`,
  `ProbabilityTheory.tendstoInMeasure_zero_iff_tendsto_integral_min_rpow_one`,
  `ProbabilityTheory.tendstoInMeasure_zero_iff_tendsto_integral_min_norm_one`,
  `ProbabilityTheory.tendstoInMeasure_zero_iff_tendsto_integral_norm_div_one_add`,
  `ProbabilityTheory.IsTightFamily.tendsto_integral_min_smul_one`:
  truncated expectation and Ky Fan rational metric characterizations of convergence in measure.
- `ProbabilityTheory.exists_pos_measure_le_of_ae_pos`,
  `ProbabilityTheory.exists_pos_eventually_measure_le_of_tendstoInMeasure_one`,
  `ProbabilityTheory.isTightENormFamily_of_tilted_lintegral_le`,
  `ProbabilityTheory.isTightENormFamily_of_withDensity_lintegral_le`,
  `ProbabilityTheory.tendstoInMeasure_zero_of_withDensity_lintegral_tendsto_zero`,
  `ProbabilityTheory.isTightFamily_of_bdd_integral_rpow_mul`,
  `ProbabilityTheory.isTightFamily_inv_smul_of_integral_rpow_mul_le`,
  `ProbabilityTheory.isTightFamily_of_tendstoInMeasure_one_integral_rpow_mul`,
  `ProbabilityTheory.tendstoInMeasure_zero_of_tendstoInMeasure_one_integral_rpow_mul`:
  change-of-measure $L^r$ tightness and convergence-in-probability criteria for both fixed a.s.
  positive densities and varying Radon–Nikodym densities.
- `ProbabilityTheory.isTightFamily_dirac_const`, `ProbabilityTheory.isTightSupNormIcc_dirac_const`,
  `ProbabilityTheory.not_isTightFamily_nat_cast`,
  `ProbabilityTheory.exists_tilted_integral_zero_not_isTightFamily`:
  non-vacuity witnesses and sharpness counterexample for the change-of-measure positivity
  hypothesis.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Section 1: Extended-Nonnegative Tight Families -/

section ENormTight

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- A family of extended-nonnegative random variables `f : ι → Ω → ℝ≥0∞` on `(Ω, μ)` is
*tight along a filter `l`* if for every `ε > 0`, there exists a threshold `M ≥ 0` such that
eventually along `l`, `μ {ω | ENNReal.ofReal M < f i ω} ≤ ENNReal.ofReal ε`. -/
def IsTightENormFamily (μ : Measure Ω) (l : Filter ι) (f : ι → Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | ENNReal.ofReal M < f i ω} ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsTightENormFamily`. -/
theorem isTightENormFamily_def (μ : Measure Ω) (l : Filter ι) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ l f =
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | ENNReal.ofReal M < f i ω} ≤ ENNReal.ofReal ε :=
  rfl

/-- Characterization of `IsTightENormFamily` using `ℝ≥0∞` tolerance parameters. -/
theorem isTightENormFamily_iff_ennreal (μ : Measure Ω) (l : Filter ι) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ l f ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | ENNReal.ofReal M < f i ω} ≤ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)⟩
  by_cases htop : ε = ⊤
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ ↦ htop ▸ le_top⟩
  · obtain ⟨M, hM, hEv⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    exact ⟨M, hM, by rwa [ENNReal.ofReal_toReal htop] at hEv⟩

/-- Characterization of `IsTightENormFamily` with non-strict tail threshold `M ≤ f i ω`. -/
theorem isTightENormFamily_iff_le (μ : Measure Ω) (l : Filter ι) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ l f ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | ENNReal.ofReal M ≤ f i ω} ≤ ENNReal.ofReal ε := by
  constructor
  · intro h ε hε
    obtain ⟨M, hM, hEv⟩ := h ε hε
    refine ⟨M + 1, by linarith, hEv.mono fun i hi ↦ (measure_mono fun ω (hω : _) ↦ ?_).trans hi⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le hω
  · intro h ε hε
    obtain ⟨M, hM, hEv⟩ := h ε hε
    refine ⟨M, hM, hEv.mono fun i hi ↦ (measure_mono fun ω hω ↦ ?_).trans hi⟩
    exact le_of_lt (Set.mem_ofPred_eq.mp hω)

/-- Characterization of `IsTightENormFamily` via the `atTop` limit of `limsup` tail
probabilities along `l`. -/
theorem isTightENormFamily_iff_tendsto_limsup (μ : Measure Ω) (l : Filter ι) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ l f ↔
      Tendsto (fun M : ℝ ↦ limsup (fun i ↦ μ {ω | ENNReal.ofReal M < f i ω}) l) atTop (𝓝 0) := by
  rw [isTightENormFamily_iff_ennreal, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    obtain ⟨M₀, -, hEv⟩ := h ε hε
    refine eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
    exact Filter.limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ (hEv.mono fun i hi ↦
      (measure_mono fun _ (hω : _) ↦ (ENNReal.ofReal_le_ofReal hM).trans_lt hω).trans hi)
  · intro h ε hε
    by_cases htop : ε = ⊤
    · exact ⟨0, le_rfl, Eventually.of_forall fun _ ↦ htop ▸ le_top⟩
    · obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h (ε / 2) (ENNReal.div_pos hε.ne' (by simp)))
      refine ⟨max M₀ 0, le_max_right _ _, ?_⟩
      have hlt : limsup (fun i ↦ μ {ω | ENNReal.ofReal (max M₀ 0) < f i ω}) l < ε :=
        (hM₀ (max M₀ 0) (le_max_left _ _)).trans_lt (ENNReal.half_lt_self hε.ne' htop)
      exact (Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)).mono
        fun _ hi ↦ hi.le

/-- Characterization of uniform tightness over a subset `T : Set ι` via `⨆ i ∈ T`. -/
theorem isTightENormFamily_principal_iff (μ : Measure Ω) (T : Set ι) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ (𝓟 T) f ↔
      Tendsto (fun M : ℝ ↦ ⨆ i ∈ T, μ {ω | ENNReal.ofReal M < f i ω}) atTop (𝓝 0) := by
  rw [isTightENormFamily_iff_tendsto_limsup]
  have heq : ∀ M : ℝ, limsup (fun i ↦ μ {ω | ENNReal.ofReal M < f i ω}) (𝓟 T) =
      ⨆ i ∈ T, μ {ω | ENNReal.ofReal M < f i ω} := fun M ↦ by
    rw [Filter.limsup_eq]
    simp_rw [Filter.eventually_principal]
    exact le_antisymm (sInf_le fun i hi ↦ le_biSup (fun j ↦ μ {ω | ENNReal.ofReal M < f j ω}) hi)
      (le_sInf fun _ hb ↦ iSup₂_le hb)
  simp_rw [heq]

/-- Characterization of uniform tightness over all indices (`l = ⊤`) via `⨆ i`. -/
theorem isTightENormFamily_top_iff (μ : Measure Ω) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ ⊤ f ↔
      Tendsto (fun M : ℝ ↦ ⨆ i, μ {ω | ENNReal.ofReal M < f i ω}) atTop (𝓝 0) := by
  simpa using isTightENormFamily_principal_iff μ (Set.univ : Set ι) f

@[simp]
theorem isTightENormFamily_bot (μ : Measure Ω) (f : ι → Ω → ℝ≥0∞) :
    IsTightENormFamily μ ⊥ f := fun _ _ ↦ ⟨0, le_rfl, by simp⟩

/-- Tightness is antitone in the filter `l`. -/
theorem IsTightENormFamily.mono_filter {μ : Measure Ω} {l₁ l₂ : Filter ι} {f : ι → Ω → ℝ≥0∞}
    (hf : IsTightENormFamily μ l₂ f) (hl : l₁ ≤ l₂) : IsTightENormFamily μ l₁ f := fun ε hε ↦
  let ⟨M, hM, hEv⟩ := hf ε hε; ⟨M, hM, hEv.filter_mono hl⟩

/-- Pullback of tightness along a map tending to `l`. -/
theorem IsTightENormFamily.comp {μ : Measure Ω} {l : Filter ι} {l' : Filter κ}
    {f : ι → Ω → ℝ≥0∞} {g : κ → ι} (hf : IsTightENormFamily μ l f) (hg : Tendsto g l' l) :
    IsTightENormFamily μ l' (f ∘ g) := fun ε hε ↦
  let ⟨M, hM, hEv⟩ := hf ε hε; ⟨M, hM, hg.eventually hEv⟩

/-- Dominance: if `g i ≤ f i` a.e. eventually along `l` and `f` is tight, then `g` is tight. -/
theorem IsTightENormFamily.of_le {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ≥0∞}
    (hf : IsTightENormFamily μ l f) (hle : ∀ᶠ i in l, ∀ᵐ ω ∂μ, g i ω ≤ f i ω) :
    IsTightENormFamily μ l g := fun ε hε ↦ by
  obtain ⟨M, hM, hEv⟩ := hf ε hε
  exact ⟨M, hM, (hEv.and hle).mono fun _ ⟨hi, hgi⟩ ↦
    (measure_mono_ae (hgi.mono fun _ hω hlt ↦ lt_of_lt_of_le hlt hω)).trans hi⟩

/-- Congruence under eventual a.e. equality along `l`. -/
theorem IsTightENormFamily.congr' {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ≥0∞}
    (hf : IsTightENormFamily μ l f) (hfg : ∀ᶠ i in l, f i =ᵐ[μ] g i) :
    IsTightENormFamily μ l g :=
  hf.of_le (hfg.mono fun _ h ↦ h.mono fun _ hω ↦ hω.symm.le)

/-- Constant finite scalar multiplication preserves extended-nonnegative tightness. -/
theorem IsTightENormFamily.const_mul {μ : Measure Ω} {l : Filter ι} {f : ι → Ω → ℝ≥0∞}
    (hf : IsTightENormFamily μ l f) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsTightENormFamily μ l (fun i ω ↦ c * f i ω) := fun ε hε ↦ by
  obtain ⟨M, hM, hEv⟩ := hf ε hε
  refine ⟨c.toReal * M, mul_nonneg ENNReal.toReal_nonneg hM, hEv.mono fun i hi ↦ ?_⟩
  refine (measure_mono fun ω (hω : _) ↦ ?_).trans hi
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc] at hω
  by_contra hle
  simp only [Set.mem_ofPred_eq, not_lt] at hle
  exact not_lt_of_ge (mul_le_mul_right hle c) hω

/-- Sum of two tight extended-nonnegative families is tight. -/
theorem IsTightENormFamily.add {μ : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ≥0∞}
    (hf : IsTightENormFamily μ l f) (hg : IsTightENormFamily μ l g) :
    IsTightENormFamily μ l (fun i ω ↦ f i ω + g i ω) := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, hEv₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨M₂, hM₂, hEv₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, (hEv₁.and hEv₂).mono fun i ⟨h₁, h₂⟩ ↦ ?_⟩
  have hsub : {ω | ENNReal.ofReal (M₁ + M₂) < f i ω + g i ω} ⊆
      {ω | ENNReal.ofReal M₁ < f i ω} ∪ {ω | ENNReal.ofReal M₂ < g i ω} := fun ω (hω : _) ↦ by
    rw [ENNReal.ofReal_add hM₁ hM₂] at hω
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hmem
    exact not_lt_of_ge (add_le_add hmem.1 hmem.2) hω
  calc μ {ω | ENNReal.ofReal (M₁ + M₂) < f i ω + g i ω}
      ≤ μ {ω | ENNReal.ofReal M₁ < f i ω} + μ {ω | ENNReal.ofReal M₂ < g i ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Multiplying a tight extended-nonnegative family by deterministic weights tending to `0`
yields convergence to `0` in `μ`-measure. -/
theorem IsTightENormFamily.tendsto_measure_mul_zero {μ : Measure Ω} {l : Filter ι}
    {f : ι → Ω → ℝ≥0∞} {c : ι → ℝ≥0∞} (hf : IsTightENormFamily μ l f)
    (hc : Tendsto c l (𝓝 0)) {η : ℝ≥0∞} (hη : 0 < η) :
    Tendsto (fun i ↦ μ {ω | η ≤ c i * f i ω}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, -, hEv⟩ := (isTightENormFamily_iff_ennreal μ l f).mp hf ε hε
  let M' : ℝ := max M 1
  by_cases hη_top : η = ⊤
  · refine (hEv.and ((ENNReal.tendsto_nhds_zero.mp hc) 1 one_pos)).mono fun i ⟨hi, hci⟩ ↦ ?_
    refine (measure_mono fun ω (hω : _) ↦ ?_).trans hi
    change ENNReal.ofReal M < f i ω
    have hf_top : f i ω = ⊤ := by
      by_contra hne
      exact not_lt_of_ge (hη_top ▸ hω)
        (ENNReal.mul_lt_top (lt_of_le_of_lt hci ENNReal.one_lt_top) (lt_top_iff_ne_top.mpr hne))
    rw [hf_top]; exact ENNReal.ofReal_lt_top
  · have hc_ev : ∀ᶠ i in l, c i < η / ENNReal.ofReal M' :=
      hc.eventually (Iio_mem_nhds (ENNReal.div_pos hη.ne' ENNReal.ofReal_ne_top))
    refine (hEv.and hc_ev).mono fun i ⟨hi, hci⟩ ↦ (measure_mono fun ω (hω : _) ↦ ?_).trans hi
    have hlt : ENNReal.ofReal M' < f i ω := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge hω
        ((mul_le_mul_right hle (c i)).trans_lt (ENNReal.mul_lt_of_lt_div hci))
    exact (ENNReal.ofReal_le_ofReal (le_max_left M 1)).trans_lt hlt

/-- Markov's $L^r$ tightness criterion for extended-nonnegative families: if `r > 0` and
`∫⁻ ω, (f i ω) ^ r ∂μ` is eventually bounded by a finite constant `C`, then `f` is tight. -/
theorem isTightENormFamily_of_lintegral_rpow_le {μ : Measure Ω} {l : Filter ι}
    {f : ι → Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hf_meas : ∀ᶠ i in l, AEMeasurable (f i) μ)
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in l, ∫⁻ ω, (f i ω) ^ r ∂μ ≤ C) :
    IsTightENormFamily μ l f := fun ε hε ↦ by
  obtain ⟨C, hC_top, hC_ev⟩ := hC
  set M : ℝ := (C.toReal / ε + 1) ^ r⁻¹
  have hM_pos : 0 < M := by positivity
  have hMr : M ^ r = C.toReal / ε + 1 := by
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  refine ⟨M, hM_pos.le, (hf_meas.and hC_ev).mono fun i ⟨hm, hci⟩ ↦ ?_⟩
  have hMr_eq : ENNReal.ofReal M ^ r = ENNReal.ofReal (M ^ r) := ENNReal.ofReal_rpow_of_pos hM_pos
  have hM_rpow_pos : 0 < ENNReal.ofReal M ^ r := hMr_eq ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have hM_rpow_ne_top : ENNReal.ofReal M ^ r ≠ ⊤ := hMr_eq ▸ ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal M < f i ω} ⊆ {ω | ENNReal.ofReal M ^ r ≤ f i ω ^ r} :=
    fun _ hω ↦ ENNReal.rpow_le_rpow hω.le hr.le
  have hle1 : ENNReal.ofReal M ^ r * μ {ω | ENNReal.ofReal M < f i ω} ≤ C :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ (hm.pow_const r) (ENNReal.ofReal M ^ r)).trans hci)
  have hle2 : μ {ω | ENNReal.ofReal M < f i ω} ≤ C / ENNReal.ofReal M ^ r :=
    (ENNReal.le_div_iff_mul_le (Or.inl hM_rpow_pos.ne') (Or.inl hM_rpow_ne_top)).mpr
      (by rwa [mul_comm])
  refine hle2.trans ?_
  rw [hMr_eq, hMr]
  nth_rw 1 [← ENNReal.ofReal_toReal hC_top]
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr ?_)
  have h1 : C.toReal ≤ (C.toReal / ε) * ε := by rw [div_mul_cancel₀ _ hε.ne']
  nlinarith

end ENormTight

/-! ### Section 2: Tight Families of Normed-Space Random Variables and `IsTightMeasureSet` Bridge -/

section NormedTight

private lemma setOf_norm_gt_eq_enorm {Ω E : Type*} [SeminormedAddCommGroup E] {M : ℝ} (hM : 0 ≤ M)
    (f : Ω → E) :
    {ω | M < ‖f ω‖} = {ω | ENNReal.ofReal M < ‖f ω‖ₑ} := by
  ext ω
  simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM]

private lemma setOf_norm_ge_eq_enorm {Ω E : Type*} [SeminormedAddCommGroup E] (M : ℝ) (f : Ω → E) :
    {ω | M ≤ ‖f ω‖} = {ω | ENNReal.ofReal M ≤ ‖f ω‖ₑ} := by
  ext ω
  simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]

variable {Ω ι κ E : Type*} [MeasurableSpace Ω]

/-- A family of random elements `X : ι → Ω → E` on `(Ω, μ)` is *tight along a filter `l`* if for
every `ε > 0`, there exists `M ≥ 0` such that eventually along `l`,
`μ {ω | M < ‖X i ω‖} ≤ ENNReal.ofReal ε`. -/
def IsTightFamily [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | M < ‖X i ω‖} ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsTightFamily`. -/
theorem isTightFamily_def [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) :
    IsTightFamily μ l X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | M < ‖X i ω‖} ≤ ENNReal.ofReal ε :=
  rfl

/-- Equivalence between `IsTightFamily` and `IsTightENormFamily` on `fun i ω ↦ ‖X i ω‖ₑ`. -/
theorem isTightFamily_iff_isTightENormFamily [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) :
    IsTightFamily μ l X ↔ IsTightENormFamily μ l (fun i ω ↦ ‖X i ω‖ₑ) := by
  refine forall₂_congr fun _ _ ↦ exists_congr fun M ↦ and_congr_right fun hM ↦ ?_
  simp_rw [setOf_norm_gt_eq_enorm hM]

/-- Characterization of `IsTightFamily` using `ℝ≥0∞` tolerance parameters. -/
theorem isTightFamily_iff_ennreal [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) :
    IsTightFamily μ l X ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | M < ‖X i ω‖} ≤ ε := by
  rw [isTightFamily_iff_isTightENormFamily, isTightENormFamily_iff_ennreal]
  refine forall₂_congr fun _ _ ↦ exists_congr fun M ↦ and_congr_right fun hM ↦ ?_
  simp_rw [setOf_norm_gt_eq_enorm hM]

/-- Characterization of `IsTightFamily` with non-strict tail threshold `M ≤ ‖X i ω‖`. -/
theorem isTightFamily_iff_le [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) :
    IsTightFamily μ l X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, μ {ω | M ≤ ‖X i ω‖} ≤ ENNReal.ofReal ε := by
  rw [isTightFamily_iff_isTightENormFamily, isTightENormFamily_iff_le]
  refine forall₂_congr fun _ _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  simp_rw [setOf_norm_ge_eq_enorm M]

/-- Characterization of `IsTightFamily` via the `atTop` limit of `limsup` tail probabilities. -/
theorem isTightFamily_iff_tendsto_limsup [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) :
    IsTightFamily μ l X ↔
      Tendsto (fun M : ℝ ↦ limsup (fun i ↦ μ {ω | M < ‖X i ω‖}) l) atTop (𝓝 0) := by
  rw [isTightFamily_iff_isTightENormFamily, isTightENormFamily_iff_tendsto_limsup]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  simp_rw [setOf_norm_gt_eq_enorm hM]

/-- Characterization of uniform tightness over `T : Set ι` via `⨆ i ∈ T`. -/
theorem isTightFamily_principal_iff [SeminormedAddCommGroup E]
    (μ : Measure Ω) (T : Set ι) (X : ι → Ω → E) :
    IsTightFamily μ (𝓟 T) X ↔
      Tendsto (fun M : ℝ ↦ ⨆ i ∈ T, μ {ω | M < ‖X i ω‖}) atTop (𝓝 0) := by
  rw [isTightFamily_iff_isTightENormFamily, isTightENormFamily_principal_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  simp_rw [setOf_norm_gt_eq_enorm hM]

/-- Characterization of uniform tightness over all indices (`l = ⊤`) via `⨆ i`. -/
theorem isTightFamily_top_iff [SeminormedAddCommGroup E]
    (μ : Measure Ω) (X : ι → Ω → E) :
    IsTightFamily μ ⊤ X ↔
      Tendsto (fun M : ℝ ↦ ⨆ i, μ {ω | M < ‖X i ω‖}) atTop (𝓝 0) := by
  simpa using isTightFamily_principal_iff μ (Set.univ : Set ι) X

@[simp]
theorem isTightFamily_bot [SeminormedAddCommGroup E] (μ : Measure Ω) (X : ι → Ω → E) :
    IsTightFamily μ ⊥ X :=
  (isTightFamily_iff_isTightENormFamily ..).mpr (isTightENormFamily_bot μ _)

@[simp]
theorem isTightFamily_zero [SeminormedAddCommGroup E] (μ : Measure Ω) (l : Filter ι) :
    IsTightFamily μ l (0 : ι → Ω → E) := fun _ _ ↦
  ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩

@[simp]
theorem isTightFamily_norm_iff [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (X : ι → Ω → E) :
    IsTightFamily μ l (fun i ω ↦ ‖X i ω‖) ↔ IsTightFamily μ l X := by
  simp only [isTightFamily_def, norm_norm]

/-- Tightness is antitone in the filter `l`. -/
theorem IsTightFamily.mono_filter [SeminormedAddCommGroup E] {μ : Measure Ω}
    {l₁ l₂ : Filter ι} {X : ι → Ω → E} (hX : IsTightFamily μ l₂ X) (hl : l₁ ≤ l₂) :
    IsTightFamily μ l₁ X :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (((isTightFamily_iff_isTightENormFamily ..).mp hX).mono_filter hl)

/-- Pullback of tightness along a map tending to `l`. -/
theorem IsTightFamily.comp [SeminormedAddCommGroup E] {μ : Measure Ω}
    {l : Filter ι} {l' : Filter κ} {X : ι → Ω → E} {g : κ → ι}
    (hX : IsTightFamily μ l X) (hg : Tendsto g l' l) : IsTightFamily μ l' (X ∘ g) :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (((isTightFamily_iff_isTightENormFamily ..).mp hX).comp hg)

/-- Congruence of `IsTightFamily` under eventual a.e. equality. -/
theorem IsTightFamily.congr' [SeminormedAddCommGroup E] {μ : Measure Ω}
    {l : Filter ι} {X Y : ι → Ω → E} (hX : IsTightFamily μ l X)
    (hXY : ∀ᶠ i in l, X i =ᵐ[μ] Y i) : IsTightFamily μ l Y :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (((isTightFamily_iff_isTightENormFamily ..).mp hX).congr'
      (hXY.mono fun _ h ↦ h.mono fun _ hω ↦ congrArg (‖·‖ₑ) hω))

/-- On any normed group with Borel measurability, tightness of the pushforward measure set
`{μ.map (X i) | i ∈ T}` implies `IsTightFamily μ (𝓟 T) X`. -/
theorem isTightFamily_principal_of_isTightMeasureSet_image
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {T : Set ι} {X : ι → Ω → E}
    (hX : ∀ i ∈ T, AEMeasurable (X i) μ)
    (hS : IsTightMeasureSet ((fun i ↦ μ.map (X i)) '' T)) :
    IsTightFamily μ (𝓟 T) X := by
  rw [isTightFamily_principal_iff]
  refine (tendsto_measure_norm_gt_of_isTightMeasureSet hS).congr fun M ↦ ?_
  rw [iSup_image]
  refine iSup_congr fun i ↦ iSup_congr fun hi ↦ ?_
  exact Measure.map_apply_of_aemeasurable (hX i hi)
    (isOpen_lt continuous_const continuous_norm).measurableSet

/-- Exact equivalence between `IsTightFamily μ (𝓟 T) X` and Mathlib's `IsTightMeasureSet` for
the family of pushforward laws `{μ.map (X i) | i ∈ T}` in any proper normed group (in particular,
every finite-dimensional real normed space). -/
theorem isTightFamily_principal_iff_isTightMeasureSet_image
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {T : Set ι} {X : ι → Ω → E}
    (hX : ∀ i ∈ T, AEMeasurable (X i) μ) :
    IsTightFamily μ (𝓟 T) X ↔ IsTightMeasureSet ((fun i ↦ μ.map (X i)) '' T) := by
  rw [isTightFamily_principal_iff, isTightMeasureSet_iff_tendsto_measure_norm_gt]
  refine tendsto_congr fun M ↦ ?_
  rw [iSup_image]
  refine iSup_congr fun i ↦ iSup_congr fun hi ↦ ?_
  exact (Measure.map_apply_of_aemeasurable (hX i hi)
    (isOpen_lt continuous_const continuous_norm).measurableSet).symm

/-- Exact equivalence between uniform tightness `IsTightFamily μ ⊤ X` and Mathlib's
`IsTightMeasureSet (Set.range (fun i ↦ μ.map (X i)))` in any proper normed group (in particular,
every finite-dimensional real normed space). -/
theorem isTightFamily_top_iff_isTightMeasureSet_range
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {X : ι → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) :
    IsTightFamily μ ⊤ X ↔ IsTightMeasureSet (Set.range (fun i ↦ μ.map (X i))) := by
  simpa only [principal_univ, Set.image_univ] using
    isTightFamily_principal_iff_isTightMeasureSet_image (T := Set.univ) (fun i _ ↦ hX i)

/-- Dominance: if `‖Y i ω‖ ≤ C * ‖X i ω‖` a.e. eventually along `l` with `0 ≤ C` and `X` is tight,
then `Y` is tight. -/
theorem IsTightFamily.of_norm_le_mul {F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → E} {Y : ι → Ω → F} {C : ℝ} (hC : 0 ≤ C)
    (hX : IsTightFamily μ l X) (hle : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ C * ‖X i ω‖) :
    IsTightFamily μ l Y := by
  rw [isTightFamily_iff_isTightENormFamily] at hX ⊢
  refine (hX.const_mul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top).of_le
    (hle.mono fun _ hi ↦ hi.mono fun _ hω ↦ ?_)
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hω

/-- Constant scalar multiplication preserves tightness. -/
theorem IsTightFamily.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E}
    (hX : IsTightFamily μ l X) (c : 𝕜) : IsTightFamily μ l (fun i ω ↦ c • X i ω) :=
  hX.of_norm_le_mul (norm_nonneg c)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_smul_le c _)

/-- Sum of two tight families is tight. -/
theorem IsTightFamily.add [SeminormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι}
    {X Y : ι → Ω → E} (hX : IsTightFamily μ l X) (hY : IsTightFamily μ l Y) :
    IsTightFamily μ l (fun i ω ↦ X i ω + Y i ω) := by
  rw [isTightFamily_iff_isTightENormFamily] at hX hY ⊢
  exact (hX.add hY).of_le
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ eNorm_add_le _ _)

/-- Negation preserves tightness. -/
theorem IsTightFamily.neg [SeminormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → E} (hX : IsTightFamily μ l X) : IsTightFamily μ l (fun i ω ↦ -X i ω) := by
  simpa only [isTightFamily_def, norm_neg] using hX

/-- Difference of two tight families is tight. -/
theorem IsTightFamily.sub [SeminormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι}
    {X Y : ι → Ω → E} (hX : IsTightFamily μ l X) (hY : IsTightFamily μ l Y) :
    IsTightFamily μ l (fun i ω ↦ X i ω - Y i ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- On a finite measure space, a single random variable with a.e. measurable norm forms a tight
constant family along every filter `l`. -/
theorem isTightFamily_const [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (l : Filter ι) {Y : Ω → E} (hY : AEMeasurable (fun ω ↦ ‖Y ω‖) μ) :
    IsTightFamily μ l (fun _ ↦ Y) := fun ε hε ↦ by
  have hmeas : ∀ n : ℕ, NullMeasurableSet {ω | (n : ℝ) < ‖Y ω‖} μ := fun _ ↦
    hY.nullMeasurable measurableSet_Ioi
  have hanti : Antitone (fun n : ℕ ↦ {ω | (n : ℝ) < ‖Y ω‖}) := fun m n hmn ω hω ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hmn) (Set.mem_ofPred_eq.mp hω)
  have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < ‖Y ω‖}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge ‖Y ω‖
  have htend : Tendsto (fun n : ℕ ↦ μ {ω | (n : ℝ) < ‖Y ω‖}) atTop (𝓝 0) := by
    simpa [Function.comp_def, hinter] using
      tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
  exact ⟨(N : ℝ), Nat.cast_nonneg N, Eventually.of_forall fun _ ↦ hN N le_rfl⟩

/-- On a finite measure space, any family converging in measure to a random variable with a.e.
measurable norm is tight along `l`. -/
theorem IsTightFamily.of_tendstoInMeasure [SeminormedAddCommGroup E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E} {Y : Ω → E}
    (hXY : TendstoInMeasure μ X l Y) (hY : AEMeasurable (fun ω ↦ ‖Y ω‖) μ) :
    IsTightFamily μ l X := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, hY_top⟩ := isTightFamily_const (ι := Unit) ⊤ hY (ε / 2) (by positivity)
  have hY₁ : μ {ω | M₁ < ‖Y ω‖} ≤ ENNReal.ofReal (ε / 2) := hY_top ()
  have hdiff : ∀ᶠ i in l, μ {ω | (1 : ℝ) ≤ ‖X i ω - Y ω‖} ≤ ENNReal.ofReal (ε / 2) :=
    ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hXY) 1 one_pos)
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨M₁ + 1, by linarith, hdiff.mono fun i hi ↦ ?_⟩
  have hsub : {ω | M₁ + 1 < ‖X i ω‖} ⊆
      {ω | (1 : ℝ) ≤ ‖X i ω - Y ω‖} ∪ {ω | M₁ < ‖Y ω‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hmem
    linarith [norm_le_norm_sub_add (X i ω) (Y ω)]
  calc μ {ω | M₁ + 1 < ‖X i ω‖}
      ≤ μ {ω | (1 : ℝ) ≤ ‖X i ω - Y ω‖} + μ {ω | M₁ < ‖Y ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hi hY₁
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Scaling a tight family by deterministic scalars converging to `0` yields convergence to `0`
in `μ`-measure. -/
theorem IsTightFamily.tendstoInMeasure_smul_zero {𝕜 : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {f : ι → 𝕜}
    (hX : IsTightFamily μ l X) (hf : Tendsto f l (𝓝 0)) :
    TendstoInMeasure μ (fun i ω ↦ f i • X i ω) l 0 := by
  rw [tendstoInMeasure_iff_eNorm]
  intro η hη _
  have hf' : Tendsto (fun i ↦ ‖f i‖ₑ) l (𝓝 0) := by
    simpa [eNorm_zero, Function.comp_def] using (continuous_eNorm.tendsto (0 : 𝕜)).comp hf
  have ht := ((isTightFamily_iff_isTightENormFamily μ l X).mp hX).tendsto_measure_mul_zero hf' hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le)
    fun i ↦ measure_mono fun ω (hω : _) ↦ ?_
  simp only [Pi.zero_apply, sub_zero] at hω
  exact hω.trans eNorm_smul_le

/-- Markov's $L^r$ tightness criterion for normed-space families. -/
theorem isTightFamily_of_lintegral_rpow_le [SeminormedAddCommGroup E] {μ : Measure Ω}
    {l : Filter ι} {X : ι → Ω → E} {r : ℝ} (hr : 0 < r)
    (hX_meas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ)
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in l, ∫⁻ ω, ‖X i ω‖ₑ ^ r ∂μ ≤ C) :
    IsTightFamily μ l X :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (isTightENormFamily_of_lintegral_rpow_le hr hX_meas hC)

/-- Markov $L^r$ rate transfer: if `∫⁻ ω, ‖X i ω‖ₑ ^ r ∂μ ≤ C * (ENNReal.ofReal (φ i)) ^ r` with
`0 < φ i` eventually along `l`, then `(φ i)⁻¹ • X i` is tight along `l` (i.e. `X i = O_P(φ i)`). -/
theorem isTightFamily_inv_smul_of_lintegral_rpow_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {φ : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hφ : ∀ᶠ i in l, 0 < φ i)
    (hX_meas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ)
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ᶠ i in l, ∫⁻ ω, ‖X i ω‖ₑ ^ r ∂μ ≤ C * ENNReal.ofReal (φ i) ^ r) :
    IsTightFamily μ l (fun i ω ↦ (φ i)⁻¹ • X i ω) := by
  obtain ⟨C, hC_top, hC_ev⟩ := hC
  refine isTightFamily_of_lintegral_rpow_le hr
    (hX_meas.mono fun i hi ↦ by simpa only [eNorm_smul] using hi.const_mul ‖(φ i)⁻¹‖ₑ)
    ⟨C, hC_top, (hφ.and hC_ev).mono fun i ⟨hφi, hci⟩ ↦ ?_⟩
  have hnorm : ∀ ω, ‖(φ i)⁻¹ • X i ω‖ₑ ^ r = (ENNReal.ofReal (φ i))⁻¹ ^ r * ‖X i ω‖ₑ ^ r :=
    fun ω ↦ by
      rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ofReal_norm,
        Real.norm_of_nonneg (inv_nonneg.mpr hφi.le), ENNReal.ofReal_inv_of_pos hφi]
  simp_rw [hnorm]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr hφi).ne'))]
  calc (ENNReal.ofReal (φ i))⁻¹ ^ r * ∫⁻ ω, ‖X i ω‖ₑ ^ r ∂μ
      ≤ (ENNReal.ofReal (φ i))⁻¹ ^ r * (C * ENNReal.ofReal (φ i) ^ r) := mul_le_mul_right hci _
    _ = C * ((ENNReal.ofReal (φ i))⁻¹ ^ r * ENNReal.ofReal (φ i) ^ r) := by ring
    _ = C := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hφi).ne' ENNReal.ofReal_ne_top,
          ENNReal.one_rpow, mul_one]

end NormedTight

/-! ### Section 3: Supremum-Norm Tightness on `[0, t]` -/

section SupENormIcc

variable {Ω ι E : Type*}

/-- The extended supremum norm of a process `X : ℝ → Ω → E` on `[0, t]`, valued in `ℝ≥0∞` so
that unbounded trajectories evaluate canonically to `∞` without a real `sSup` default value. -/
noncomputable def supENormIcc [SeminormedAddCommGroup E]
    (X : ℝ → Ω → E) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Icc (0 : ℝ) t, ‖X s ω‖ₑ

/-- Definitional unfolding of `supENormIcc`. -/
theorem supENormIcc_def [SeminormedAddCommGroup E] (X : ℝ → Ω → E) (t : ℝ) (ω : Ω) :
    supENormIcc X t ω = ⨆ s ∈ Set.Icc (0 : ℝ) t, ‖X s ω‖ₑ := rfl

theorem le_supENormIcc [SeminormedAddCommGroup E] (X : ℝ → Ω → E) {t s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) (ω : Ω) : ‖X s ω‖ₑ ≤ supENormIcc X t ω :=
  le_biSup (fun u ↦ ‖X u ω‖ₑ) hs

@[simp, grind =]
theorem supENormIcc_le_iff [SeminormedAddCommGroup E] (X : ℝ → Ω → E) (t : ℝ) (ω : Ω)
    (a : ℝ≥0∞) : supENormIcc X t ω ≤ a ↔ ∀ s ∈ Set.Icc (0 : ℝ) t, ‖X s ω‖ₑ ≤ a :=
  iSup₂_le_iff

theorem lt_supENormIcc_iff [SeminormedAddCommGroup E] (X : ℝ → Ω → E) (t : ℝ) (ω : Ω)
    (a : ℝ≥0∞) : a < supENormIcc X t ω ↔ ∃ s ∈ Set.Icc (0 : ℝ) t, a < ‖X s ω‖ₑ := by
  simp only [supENormIcc_def, lt_iSup_iff, exists_prop]

@[simp]
theorem supENormIcc_zero [SeminormedAddCommGroup E] (t : ℝ) (ω : Ω) :
    supENormIcc (0 : ℝ → Ω → E) t ω = 0 := by simp [supENormIcc_def]

@[simp]
theorem supENormIcc_neg [SeminormedAddCommGroup E] (X : ℝ → Ω → E) (t : ℝ) (ω : Ω) :
    supENormIcc (fun s ω ↦ -X s ω) t ω = supENormIcc X t ω := by simp [supENormIcc_def]

/-- Monotonicity of `supENormIcc` in the horizon `t`. -/
theorem supENormIcc_mono [SeminormedAddCommGroup E] (X : ℝ → Ω → E) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (ω : Ω) : supENormIcc X t₁ ω ≤ supENormIcc X t₂ ω :=
  iSup₂_le fun _ hs ↦ le_supENormIcc X ⟨hs.1, hs.2.trans ht⟩ ω

/-- Subadditivity of `supENormIcc`. -/
theorem supENormIcc_add_le [SeminormedAddCommGroup E] (X Y : ℝ → Ω → E) (t : ℝ) (ω : Ω) :
    supENormIcc (fun s ω ↦ X s ω + Y s ω) t ω ≤ supENormIcc X t ω + supENormIcc Y t ω :=
  iSup₂_le fun s hs ↦ (eNorm_add_le (X s ω) (Y s ω)).trans
    (add_le_add (le_supENormIcc X hs ω) (le_supENormIcc Y hs ω))

/-- Exact positive homogeneity of `supENormIcc` under scalar multiplication. -/
theorem supENormIcc_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) (X : ℝ → Ω → E) (t : ℝ) (ω : Ω) :
    supENormIcc (fun s ω ↦ c • X s ω) t ω = ‖c‖ₑ * supENormIcc X t ω := by
  simp only [supENormIcc_def, eNorm_smul, ENNReal.mul_iSup]

/-- For a path bounded on `[0, t]` with `0 ≤ t`, `supENormIcc` agrees with `ENNReal.ofReal` of the
real supremum norm `sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 t)`. -/
theorem supENormIcc_eq_ofReal_sSup [SeminormedAddCommGroup E] (X : ℝ → Ω → E) {t : ℝ}
    (ht : 0 ≤ t) (ω : Ω) (hbdd : BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ) t)) :
    supENormIcc X t ω = ENNReal.ofReal (sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ) t)) := by
  apply le_antisymm
  · exact iSup₂_le fun s hs ↦
      ofReal_norm (X s ω) ▸ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  · have hne : ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ) t).Nonempty :=
      ⟨‖X 0 ω‖, 0, Set.left_mem_Icc.mpr ht, rfl⟩
    by_cases htop : supENormIcc X t ω = ⊤
    · exact htop ▸ le_top
    · rw [← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal (csSup_le hne ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (ofReal_norm (X s ω) ▸ le_supENormIcc X hs ω)

/-- A family of stochastic processes `X : ι → ℝ → Ω → E` is *tight in the supremum norm on
`[0, t]` along `l`* if `fun i ω ↦ supENormIcc (X i) t ω` is tight along `l`. -/
def IsTightSupNormIcc [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (t : ℝ) (X : ι → ℝ → Ω → E) : Prop :=
  IsTightENormFamily μ l (fun i ω ↦ supENormIcc (X i) t ω)

/-- Definitional unfolding of `IsTightSupNormIcc`. -/
theorem isTightSupNormIcc_def [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (t : ℝ) (X : ι → ℝ → Ω → E) :
    IsTightSupNormIcc μ l t X = IsTightENormFamily μ l (fun i ω ↦ supENormIcc (X i) t ω) := rfl

/-- Characterization of `IsTightSupNormIcc` in terms of extended-nonnegative tightness. -/
theorem isTightSupNormIcc_iff [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (l : Filter ι) (t : ℝ) (X : ι → ℝ → Ω → E) :
    IsTightSupNormIcc μ l t X ↔ IsTightENormFamily μ l (fun i ω ↦ supENormIcc (X i) t ω) := Iff.rfl

/-- Supremum-norm tightness is preserved when shrinking the time horizon `[0, t₁] ⊆ [0, t₂]`. -/
theorem IsTightSupNormIcc.mono_time [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {t₁ t₂ : ℝ} {X : ι → ℝ → Ω → E}
    (hX : IsTightSupNormIcc μ l t₂ X) (ht : t₁ ≤ t₂) : IsTightSupNormIcc μ l t₁ X :=
  hX.of_le (Eventually.of_forall fun i ↦ Eventually.of_forall fun ω ↦ supENormIcc_mono (X i) ht ω)

/-- Equivalence between supremum-norm tightness of a rescaled process family `c i • X i` and
tightness of the rescaled extended supremum norms `‖c i‖ₑ * supENormIcc (X i) t`. -/
theorem isTightSupNormIcc_smul_iff {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (μ : Measure Ω) (l : Filter ι) (t : ℝ) (c : ι → 𝕜) (X : ι → ℝ → Ω → E) :
    IsTightSupNormIcc μ l t (fun i s ω ↦ c i • X i s ω) ↔
      IsTightENormFamily μ l (fun i ω ↦ ‖c i‖ₑ * supENormIcc (X i) t ω) := by
  simp only [isTightSupNormIcc_iff, supENormIcc_smul]

/-- Supremum-norm tightness on `[0, t]` implies pointwise tightness at every `s ∈ [0, t]`. -/
theorem IsTightSupNormIcc.eval [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {t s : ℝ} {X : ι → ℝ → Ω → E}
    (hX : IsTightSupNormIcc μ l t X) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    IsTightFamily μ l (fun i ω ↦ X i s ω) :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (hX.of_le (Eventually.of_forall fun i ↦ Eventually.of_forall fun ω ↦ le_supENormIcc (X i) hs ω))

/-- Supremum-norm tightness on `[0, t]` implies tightness of evaluations at any random time
`τ : Ω → ℝ` taking values in `[0, t]` almost everywhere. -/
theorem IsTightSupNormIcc.eval_random_time [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {t : ℝ} {X : ι → ℝ → Ω → E} {τ : Ω → ℝ}
    (hX : IsTightSupNormIcc μ l t X) (hτ : ∀ᵐ ω ∂μ, τ ω ∈ Set.Icc (0 : ℝ) t) :
    IsTightFamily μ l (fun i ω ↦ X i (τ ω) ω) :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (hX.of_le (Eventually.of_forall fun i ↦ hτ.mono fun ω hω ↦ le_supENormIcc (X i) hω ω))

end SupENormIcc

/-! ### Section 4: Truncated Expectation Characterizations of Convergence in Measure -/

section TruncatedExpectation

variable {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- On a finite measure space, a family `X` with eventually a.e. measurable extended norms converges
to `0` in `μ`-measure along `l` if and only if the truncated Lebesgue integrals
`∫⁻ ω, min (‖X i ω‖ₑ ^ r) 1 ∂μ` tend to `0` along `l` (for any `r > 0`). -/
theorem tendstoInMeasure_zero_iff_tendsto_lintegral_min_rpow_one
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E} {r : ℝ} (hr : 0 < r)
    (hX : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ) :
    TendstoInMeasure μ X l 0 ↔
      Tendsto (fun i ↦ ∫⁻ ω, min (‖X i ω‖ₑ ^ r) 1 ∂μ) l (𝓝 0) := by
  constructor
  · intro htm
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · exact Eventually.of_forall fun _ ↦ hε_top ▸ le_top
    have hμ_ne_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    set δ : ℝ≥0∞ := (ε / 2) / (μ Set.univ + 1)
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.div_pos hε.ne' (by simp)).ne'
      (ENNReal.add_ne_top.mpr ⟨hμ_ne_top, by simp⟩)
    have hδ_ne_top : δ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hε_top (by simp)) (by simp)
    have hδ_mul : δ * μ Set.univ ≤ ε / 2 :=
      (mul_le_mul_right le_self_add δ).trans
        (ENNReal.div_mul_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hμ_ne_top, by simp⟩)).le
    have htail : ∀ᶠ i in l, μ {ω | δ ^ r⁻¹ ≤ ‖X i ω‖ₑ} ≤ ε / 2 := by
      have h := (tendstoInMeasure_iff_eNorm.mp htm) (δ ^ r⁻¹) (ENNReal.rpow_pos hδ_pos hδ_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hr.le) hδ_ne_top)
      simpa only [Pi.zero_apply, sub_zero] using
        (ENNReal.tendsto_nhds_zero.mp h) (ε / 2) (ENNReal.div_pos hε.ne' (by simp))
    refine (hX.and htail).mono fun i ⟨hm, hti⟩ ↦ ?_
    let S : Set Ω := {ω | δ ≤ ‖X i ω‖ₑ ^ r}
    have hS_null : NullMeasurableSet S μ := (hm.pow_const r).nullMeasurable measurableSet_Ici
    have hS_eq : S = {ω | δ ^ r⁻¹ ≤ ‖X i ω‖ₑ} := by
      ext ω; simp only [S, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (ENNReal.rpow_le_rpow h (inv_nonneg.mpr hr.le)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]),
        fun h ↦ (by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] :
          δ = (δ ^ r⁻¹) ^ r).trans_le (ENNReal.rpow_le_rpow h hr.le)⟩
    have hpt : ∀ ω, min (‖X i ω‖ₑ ^ r) 1 ≤ δ + S.indicator (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω, Pi.one_apply]
        exact (min_le_right _ _).trans le_add_self
      · simp only [Set.indicator_of_notMem hω, add_zero]
        exact (min_le_left _ _).trans (not_le.mp hω).le
    calc ∫⁻ ω, min (‖X i ω‖ₑ ^ r) 1 ∂μ
        ≤ ∫⁻ _, δ ∂μ + ∫⁻ ω, S.indicator (1 : Ω → ℝ≥0∞) ω ∂μ :=
          (lintegral_mono hpt).trans_eq (lintegral_add_left measurable_const _)
      _ = δ * μ Set.univ + μ S := by rw [lintegral_const, lintegral_indicator_one₀ hS_null]
      _ ≤ ε / 2 + ε / 2 := add_le_add hδ_mul (hS_eq ▸ hti)
      _ = ε := ENNReal.add_halves ε
  · intro htend
    rw [tendstoInMeasure_iff_eNorm]
    intro η hη hη_top
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    set c : ℝ≥0∞ := min (η ^ r) 1
    have hc_pos : 0 < c := lt_min (ENNReal.rpow_pos hη hη_top) one_pos
    have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hlin_ev : ∀ᶠ i in l, ∫⁻ ω, min (‖X i ω‖ₑ ^ r) 1 ∂μ ≤ c * ε :=
      (ENNReal.tendsto_nhds_zero.mp htend) (c * ε) (ENNReal.mul_pos hc_pos.ne' hε.ne')
    refine (hX.and hlin_ev).mono fun i ⟨hm, hli⟩ ↦ ?_
    have hsub : {ω | η ≤ ‖X i ω - (0 : Ω → E) ω‖ₑ} ⊆ {ω | c ≤ min (‖X i ω‖ₑ ^ r) 1} :=
      fun _ hω ↦ by
        simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq] at hω ⊢
        exact min_le_min_right 1 (ENNReal.rpow_le_rpow hω hr.le)
    exact (ENNReal.mul_le_mul_iff_right hc_pos.ne' hc_ne_top).mp
      ((mul_le_mul_right (measure_mono hsub) c).trans
        ((mul_meas_ge_le_lintegral₀ ((hm.pow_const r).min aemeasurable_const) c).trans hli))

/-- Specialization of `tendstoInMeasure_zero_iff_tendsto_lintegral_min_rpow_one` to `r = 1`. -/
theorem tendstoInMeasure_zero_iff_tendsto_lintegral_min_enorm_one
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E}
    (hX : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ) :
    TendstoInMeasure μ X l 0 ↔ Tendsto (fun i ↦ ∫⁻ ω, min ‖X i ω‖ₑ 1 ∂μ) l (𝓝 0) := by
  simpa only [ENNReal.rpow_one] using
    tendstoInMeasure_zero_iff_tendsto_lintegral_min_rpow_one one_pos hX

/-- Bochner-integral characterization of convergence in measure: for `r > 0` on a finite measure
space, `TendstoInMeasure μ X l 0` holds iff `∫ ω, min (‖X i ω‖ ^ r) 1 ∂μ → 0` along `l`. -/
theorem tendstoInMeasure_zero_iff_tendsto_integral_min_rpow_one
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E} {r : ℝ} (hr : 0 < r)
    (hX : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖) μ) :
    TendstoInMeasure μ X l 0 ↔
      Tendsto (fun i ↦ ∫ ω, min (‖X i ω‖ ^ r) 1 ∂μ) l (𝓝 0) := by
  have hX_e : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ :=
    hX.mono fun _ hi ↦ by simpa only [ofReal_norm] using hi.ennreal_ofReal
  rw [tendstoInMeasure_zero_iff_tendsto_lintegral_min_rpow_one hr hX_e]
  have heq : ∀ᶠ i in l,
      ENNReal.ofReal (∫ ω, min (‖X i ω‖ ^ r) 1 ∂μ) = ∫⁻ ω, min (‖X i ω‖ₑ ^ r) 1 ∂μ := by
    refine hX.mono fun i hi ↦ ?_
    have hnn : ∀ ω, 0 ≤ min (‖X i ω‖ ^ r) 1 := fun _ ↦
      le_min (Real.rpow_nonneg (norm_nonneg _) r) zero_le_one
    have hint : Integrable (fun ω ↦ min (‖X i ω‖ ^ r) 1) μ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        ((hi.pow_const r).min aemeasurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hnn ω)]; exact min_le_right _ _)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    congr 1; ext ω
    rw [Monotone.map_min ENNReal.ofReal_mono, ENNReal.ofReal_one,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  constructor
  · intro h
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (h.congr' (heq.mono fun _ hi ↦ hi.symm))
    simp only [Function.comp_def, ENNReal.toReal_zero] at hto
    exact hto.congr fun _ ↦ ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ le_min (Real.rpow_nonneg (norm_nonneg _) r) zero_le_one)
  · intro h
    have hof : Tendsto (fun i ↦ ENNReal.ofReal (∫ ω, min (‖X i ω‖ ^ r) 1 ∂μ)) l (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
    exact hof.congr' heq

/-- Bochner-integral characterization of convergence in measure via `min ‖X i ω‖ 1`. -/
theorem tendstoInMeasure_zero_iff_tendsto_integral_min_norm_one
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E}
    (hX : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖) μ) :
    TendstoInMeasure μ X l 0 ↔ Tendsto (fun i ↦ ∫ ω, min ‖X i ω‖ 1 ∂μ) l (𝓝 0) := by
  simpa only [Real.rpow_one] using
    tendstoInMeasure_zero_iff_tendsto_integral_min_rpow_one one_pos hX

/-- Ky Fan rational-metric characterization of convergence in measure on a finite measure space:
`TendstoInMeasure μ X l 0` holds iff `∫ ω, ‖X i ω‖ / (1 + ‖X i ω‖) ∂μ → 0` along `l`. -/
theorem tendstoInMeasure_zero_iff_tendsto_integral_norm_div_one_add
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E}
    (hX : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖) μ) :
    TendstoInMeasure μ X l 0 ↔
      Tendsto (fun i ↦ ∫ ω, ‖X i ω‖ / (1 + ‖X i ω‖) ∂μ) l (𝓝 0) := by
  rw [tendstoInMeasure_zero_iff_tendsto_integral_min_norm_one hX]
  have hpt : ∀ x : ℝ, 0 ≤ x → (1 / 2 : ℝ) * min x 1 ≤ x / (1 + x) ∧ x / (1 + x) ≤ min x 1 := by
    intro x hx
    refine ⟨(le_div_iff₀ (by linarith)).mpr ?_, (div_le_iff₀ (by linarith)).mpr ?_⟩
    · rcases le_total x 1 with hle | hle <;> [rw [min_eq_left hle]; rw [min_eq_right hle]] <;>
        nlinarith
    · rcases le_total x 1 with hle | hle <;> [rw [min_eq_left hle]; rw [min_eq_right hle]] <;>
        nlinarith
  have hbounds : ∀ᶠ i in l,
      (1 / 2 : ℝ) * (∫ ω, min ‖X i ω‖ 1 ∂μ) ≤ ∫ ω, ‖X i ω‖ / (1 + ‖X i ω‖) ∂μ ∧
        (∫ ω, ‖X i ω‖ / (1 + ‖X i ω‖) ∂μ) ≤ ∫ ω, min ‖X i ω‖ 1 ∂μ := by
    refine hX.mono fun i hi ↦ ?_
    have hint₁ : Integrable (fun ω ↦ min ‖X i ω‖ 1) μ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hi.min aemeasurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]; exact min_le_right _ _)
    have hint₂ : Integrable (fun ω ↦ ‖X i ω‖ / (1 + ‖X i ω‖)) μ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hi.div (aemeasurable_const.add hi)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by linarith [norm_nonneg (X i ω)]))]
          exact (hpt ‖X i ω‖ (norm_nonneg _)).2.trans (min_le_right _ _))
    constructor
    · rw [← integral_const_mul]
      exact integral_mono (hint₁.const_mul _) hint₂ fun ω ↦ (hpt ‖X i ω‖ (norm_nonneg _)).1
    · exact integral_mono hint₂ hint₁ fun ω ↦ (hpt ‖X i ω‖ (norm_nonneg _)).2
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun i ↦ integral_nonneg fun ω ↦
        div_nonneg (norm_nonneg _) (by linarith [norm_nonneg (X i ω)]))
      (hbounds.mono fun _ hb ↦ hb.2),
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul 2)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ le_min (norm_nonneg _) zero_le_one)
      (hbounds.mono fun _ hb ↦ by linarith [hb.1])⟩

/-- If `X` is tight along `l` and `φ i → 0` in `ℝ`, then the truncated expectations
`∫ ω, min ‖φ i • X i ω‖ 1 ∂μ` tend to `0` along `l`. -/
theorem IsTightFamily.tendsto_integral_min_smul_one [Module ℝ E] [IsBoundedSMul ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E} {φ : ι → ℝ}
    (hX : IsTightFamily μ l X) (hφ : Tendsto φ l (𝓝 0))
    (hmeas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖φ i • X i ω‖) μ) :
    Tendsto (fun i ↦ ∫ ω, min ‖φ i • X i ω‖ 1 ∂μ) l (𝓝 0) :=
  (tendstoInMeasure_zero_iff_tendsto_integral_min_norm_one hmeas).mp
    (hX.tendstoInMeasure_smul_zero hφ)

end TruncatedExpectation

/-! ### Section 5: Change-of-Measure $L^r$ Tightness and Convergence-in-Measure Criteria -/

section ChangeOfMeasure

variable {Ω ι E : Type*} [MeasurableSpace Ω]

/-- On a finite measure space, an a.e. positive measurable density `D : Ω → ℝ≥0∞` has arbitrarily
small lower-tail probability `μ {ω | D ω ≤ ENNReal.ofReal δ}` as `δ ↓ 0`. -/
theorem exists_pos_measure_le_of_ae_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Ω → ℝ≥0∞} (hD_meas : AEMeasurable D μ) (hD_pos : ∀ᵐ ω ∂μ, 0 < D ω) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ μ {ω | D ω ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hmeas : ∀ n : ℕ, NullMeasurableSet {ω | D ω ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)} μ := fun _ ↦
    hD_meas.nullMeasurable measurableSet_Iic
  have hanti : Antitone (fun n : ℕ ↦ {ω | D ω ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)}) :=
    fun _ _ hmn _ (hω : _) ↦ hω.trans (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)))
  have hnull : μ (⋂ n : ℕ, {ω | D ω ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)}) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hD_pos)
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
    by_contra hne
    by_cases htop : D ω = ⊤
    · exact not_lt_of_ge (htop ▸ hω 0) ENNReal.ofReal_lt_top
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne htop)
      have hle := hω n
      rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
      rw [one_div] at hn; linarith
  have htend : Tendsto (fun n : ℕ ↦ μ {ω | D ω ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)}) atTop (𝓝 0) := by
    simpa [Function.comp_def, hnull] using
      tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
  exact ⟨((N + 1 : ℝ)⁻¹), by positivity, hN N le_rfl⟩

/-- If real densities `D i` converge in `μ`-measure to `1` along `l`, then `ENNReal.ofReal ∘ D i`
satisfies the uniform lower-tail tightness condition away from `0`. -/
theorem exists_pos_eventually_measure_le_of_tendstoInMeasure_one {μ : Measure Ω} {l : Filter ι}
    {D : ι → Ω → ℝ} (hD : TendstoInMeasure μ D l (fun _ ↦ (1 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, μ {ω | ENNReal.ofReal (D i ω) ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε := by
  intro ε hε
  refine ⟨1 / 2, by positivity, ?_⟩
  have h2 := (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hD) (1 / 2)
    (by positivity))) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine h2.mono fun i hi ↦ (measure_mono fun ω (hω : _) ↦ ?_).trans hi
  have hle : D i ω ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hω
  change (1 / 2 : ℝ) ≤ ‖D i ω - 1‖
  rw [Real.norm_eq_abs]; linarith [neg_abs_le (D i ω - 1)]

/-- Master change-of-measure $L^r$ tightness criterion for extended-nonnegative families:
if the densities `D i : Ω → ℝ≥0∞` do not lose mass at `0` along `l` and the tilted $L^r$ integrals
`∫⁻ ω, D i ω * (f i ω) ^ r ∂μ` are eventually bounded by a finite constant `C`, then `f` is tight
under `μ` along `l`. -/
theorem isTightENormFamily_of_tilted_lintegral_le {μ : Measure Ω} {l : Filter ι}
    {f D : ι → Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ D i ω * (f i ω) ^ r) μ)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, μ {ω | D i ω ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε)
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in l, ∫⁻ ω, D i ω * (f i ω) ^ r ∂μ ≤ C) :
    IsTightENormFamily μ l f := fun ε hε ↦ by
  obtain ⟨C, hC_top, hC_ev⟩ := hC
  obtain ⟨δ, hδ, hD_ev⟩ := hD (ε / 2) (by positivity)
  set M : ℝ := (2 * C.toReal / (δ * ε) + 1) ^ r⁻¹
  have hM_pos : 0 < M := by positivity
  have hMr : M ^ r = 2 * C.toReal / (δ * ε) + 1 := by
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  refine ⟨M, hM_pos.le, (hmeas.and (hD_ev.and hC_ev)).mono fun i ⟨hm, hdi, hci⟩ ↦ ?_⟩
  set a : ℝ≥0∞ := ENNReal.ofReal δ * ENNReal.ofReal M ^ r
  have ha_eq : a = ENNReal.ofReal (δ * M ^ r) := by
    simp only [a, ENNReal.ofReal_rpow_of_pos hM_pos, ← ENNReal.ofReal_mul hδ.le]
  have ha_pos : 0 < a := ha_eq ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have ha_ne_top : a ≠ ⊤ := ha_eq ▸ ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal M < f i ω} ⊆
      {ω | D i ω ≤ ENNReal.ofReal δ} ∪ {ω | a ≤ D i ω * f i ω ^ r} := fun ω (hω : _) ↦ by
    by_cases hle : D i ω ≤ ENNReal.ofReal δ
    · exact Or.inl hle
    · exact Or.inr (mul_le_mul' (not_le.mp hle).le (ENNReal.rpow_le_rpow hω.le hr.le))
  have htail : μ {ω | a ≤ D i ω * f i ω ^ r} ≤ ENNReal.ofReal (ε / 2) := by
    have hdiv : μ {ω | a ≤ D i ω * f i ω ^ r} ≤ C / a :=
      (ENNReal.le_div_iff_mul_le (Or.inl ha_pos.ne') (Or.inl ha_ne_top)).mpr
        (by rw [mul_comm]; exact (mul_meas_ge_le_lintegral₀ hm a).trans hci)
    refine hdiv.trans ?_
    rw [ha_eq]
    nth_rw 1 [← ENNReal.ofReal_toReal hC_top]
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [hMr]
    have hcancel : δ * (2 * C.toReal / (δ * ε)) * (ε / 2) = C.toReal := by field_simp
    have hde_pos : 0 < δ * (ε / 2) := by positivity
    nlinarith
  calc μ {ω | ENNReal.ofReal M < f i ω}
      ≤ μ {ω | D i ω ≤ ENNReal.ofReal δ} + μ {ω | a ≤ D i ω * f i ω ^ r} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hdi htail
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Change-of-measure $L^r$ tightness criterion expressed directly via tilted measures
`μ.withDensity (D i)`. -/
theorem isTightENormFamily_of_withDensity_lintegral_le {μ : Measure Ω} {l : Filter ι}
    {f D : ι → Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hf_meas : ∀ᶠ i in l, AEMeasurable (f i) μ)
    (hD_meas : ∀ᶠ i in l, AEMeasurable (D i) μ)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, μ {ω | D i ω ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε)
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in l, ∫⁻ ω, (f i ω) ^ r ∂(μ.withDensity (D i)) ≤ C) :
    IsTightENormFamily μ l f := by
  obtain ⟨C, hC_top, hC_ev⟩ := hC
  refine isTightENormFamily_of_tilted_lintegral_le hr
    ((hf_meas.and hD_meas).mono fun _ ⟨hf, hd⟩ ↦ hd.mul (hf.pow_const r)) hD
    ⟨C, hC_top, (hf_meas.and (hD_meas.and hC_ev)).mono fun _ ⟨hf, hd, hc⟩ ↦ ?_⟩
  rwa [lintegral_withDensity_eq_lintegral_mul₀ hd (hf.pow_const r)] at hc

/-- Change-of-measure $L^r$ zero-limit criterion for extended-nonnegative families: if the densities
`D i` satisfy lower-tail tightness and `∫⁻ ω, D i ω * (f i ω) ^ r ∂μ → 0`, then for every `η > 0`,
`μ {ω | ENNReal.ofReal η ≤ f i ω} → 0` along `l`. -/
theorem tendsto_measure_enorm_of_tilted_lintegral_tendsto_zero {μ : Measure Ω} {l : Filter ι}
    {f D : ι → Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ D i ω * (f i ω) ^ r) μ)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, μ {ω | D i ω ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε)
    (hzero : Tendsto (fun i ↦ ∫⁻ ω, D i ω * (f i ω) ^ r ∂μ) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i ↦ μ {ω | ENNReal.ofReal η ≤ f i ω}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · exact Eventually.of_forall fun _ ↦ hε_top ▸ le_top
  set εr : ℝ := ε.toReal
  have hεr : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨δ, hδ, hD_ev⟩ := hD (εr / 2) (by positivity)
  set a : ℝ≥0∞ := ENNReal.ofReal δ * ENNReal.ofReal η ^ r
  have ha_eq : a = ENNReal.ofReal (δ * η ^ r) := by
    simp only [a, ENNReal.ofReal_rpow_of_pos hη, ← ENNReal.ofReal_mul hδ.le]
  have ha_pos : 0 < a := ha_eq ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have ha_ne_top : a ≠ ⊤ := ha_eq ▸ ENNReal.ofReal_ne_top
  have hlin_ev : ∀ᶠ i in l, ∫⁻ ω, D i ω * f i ω ^ r ∂μ ≤ a * ENNReal.ofReal (εr / 2) :=
    (ENNReal.tendsto_nhds_zero.mp hzero) (a * ENNReal.ofReal (εr / 2))
      (ENNReal.mul_pos ha_pos.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  refine (hmeas.and (hD_ev.and hlin_ev)).mono fun i ⟨hm, hdi, hli⟩ ↦ ?_
  have hsub : {ω | ENNReal.ofReal η ≤ f i ω} ⊆
      {ω | D i ω ≤ ENNReal.ofReal δ} ∪ {ω | a ≤ D i ω * f i ω ^ r} := fun ω (hω : _) ↦ by
    by_cases hle : D i ω ≤ ENNReal.ofReal δ
    · exact Or.inl hle
    · exact Or.inr (mul_le_mul' (not_le.mp hle).le (ENNReal.rpow_le_rpow hω hr.le))
  have htail : μ {ω | a ≤ D i ω * f i ω ^ r} ≤ ENNReal.ofReal (εr / 2) :=
    (ENNReal.mul_le_mul_iff_right ha_pos.ne' ha_ne_top).mp
      ((mul_meas_ge_le_lintegral₀ hm a).trans hli)
  calc μ {ω | ENNReal.ofReal η ≤ f i ω}
      ≤ μ {ω | D i ω ≤ ENNReal.ofReal δ} + μ {ω | a ≤ D i ω * f i ω ^ r} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (εr / 2) + ENNReal.ofReal (εr / 2) := add_le_add hdi htail
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_toReal hε_top]

/-- Change-of-measure $L^r$ tightness criterion for normed-space families under `μ.withDensity`. -/
theorem isTightFamily_of_withDensity_lintegral_le [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {D : ι → Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hX_meas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ)
    (hD_meas : ∀ᶠ i in l, AEMeasurable (D i) μ)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, μ {ω | D i ω ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε)
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in l, ∫⁻ ω, ‖X i ω‖ₑ ^ r ∂(μ.withDensity (D i)) ≤ C) :
    IsTightFamily μ l X :=
  (isTightFamily_iff_isTightENormFamily ..).mpr
    (isTightENormFamily_of_withDensity_lintegral_le hr hX_meas hD_meas hD hC)

/-- Change-of-measure $L^r$ convergence-in-measure criterion under `μ.withDensity (D i)`. -/
theorem tendstoInMeasure_zero_of_withDensity_lintegral_tendsto_zero [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {D : ι → Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hX_meas : ∀ᶠ i in l, AEMeasurable (fun ω ↦ ‖X i ω‖ₑ) μ)
    (hD_meas : ∀ᶠ i in l, AEMeasurable (D i) μ)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, μ {ω | D i ω ≤ ENNReal.ofReal δ} ≤ ENNReal.ofReal ε)
    (hzero : Tendsto (fun i ↦ ∫⁻ ω, ‖X i ω‖ₑ ^ r ∂(μ.withDensity (D i))) l (𝓝 0)) :
    TendstoInMeasure μ X l 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  have hzero' : Tendsto (fun i ↦ ∫⁻ ω, D i ω * ‖X i ω‖ₑ ^ r ∂μ) l (𝓝 0) :=
    hzero.congr' ((hX_meas.and hD_meas).mono fun _ ⟨hx, hd⟩ ↦
      lintegral_withDensity_eq_lintegral_mul₀ hd (hx.pow_const r))
  have ht := tendsto_measure_enorm_of_tilted_lintegral_tendsto_zero hr
    ((hX_meas.and hD_meas).mono fun _ ⟨hx, hd⟩ ↦ hd.mul (hx.pow_const r)) hD hzero' hη
  refine ht.congr fun i ↦ ?_
  simpa only [Pi.zero_apply, sub_zero] using congrArg μ (setOf_norm_ge_eq_enorm η (X i)).symm

private lemma ofReal_rpow_mul_ae_eq [SeminormedAddCommGroup E] {μ : Measure Ω} {X : Ω → E}
    {D : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hD_nn : 0 ≤ᵐ[μ] D) :
    (fun ω ↦ ENNReal.ofReal (‖X ω‖ ^ r * D ω)) =ᵐ[μ]
      (fun ω ↦ ENNReal.ofReal (D ω) * ‖X ω‖ₑ ^ r) :=
  hD_nn.mono fun ω hω ↦ by
    dsimp only
    rw [mul_comm, ENNReal.ofReal_mul hω, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
      ofReal_norm]

/-- Bochner-integral change-of-measure $L^r$ tightness criterion with a fixed a.s. positive weight
`M : Ω → ℝ`: if `∫ ω, ‖X i ω‖ ^ r * M ω ∂μ` is eventually bounded above along `l` for some
`r > 0`, then `X` is tight under `μ` along `l`. -/
theorem isTightFamily_of_bdd_integral_rpow_mul [SeminormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E}
    {M : Ω → ℝ} (hM_meas : AEMeasurable M μ) (hM_pos : ∀ᵐ ω ∂μ, 0 < M ω)
    {r : ℝ} (hr : 0 < r)
    (h_int : ∀ᶠ i in l, Integrable (fun ω ↦ ‖X i ω‖ ^ r * M ω) μ)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, (∫ ω, ‖X i ω‖ ^ r * M ω ∂μ) ≤ C) :
    IsTightFamily μ l X := by
  obtain ⟨C, hC_ev⟩ := hC
  rw [isTightFamily_iff_isTightENormFamily]
  have hM_nn : 0 ≤ᵐ[μ] M := hM_pos.mono fun _ hω ↦ hω.le
  have hD := exists_pos_measure_le_of_ae_pos hM_meas.ennreal_ofReal
    (hM_pos.mono fun _ hω ↦ ENNReal.ofReal_pos.mpr hω)
  refine isTightENormFamily_of_tilted_lintegral_le hr
    (h_int.mono fun i hi ↦
      hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.congr (ofReal_rpow_mul_ae_eq hr hM_nn))
    (fun ε hε ↦ let ⟨δ, hδ, h⟩ := hD ε hε; ⟨δ, hδ, Eventually.of_forall fun _ ↦ h⟩)
    ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, (h_int.and hC_ev).mono fun i ⟨hi, hci⟩ ↦ ?_⟩
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ ‖X i ω‖ ^ r * M ω :=
    hM_nn.mono fun _ hω ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) hω
  rw [← lintegral_congr_ae (ofReal_rpow_mul_ae_eq hr hM_nn),
    ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact ENNReal.ofReal_le_ofReal hci

/-- Rate-transfer Bochner-integral change-of-measure criterion: if `M > 0` a.e., `a i > 0`, and
`∫ ω, ‖X i ω‖ ^ r * M ω ∂μ ≤ C * (a i) ^ r` eventually along `l`, then `(a i)⁻¹ • X i` is tight
under `μ` along `l`. -/
theorem isTightFamily_inv_smul_of_integral_rpow_mul_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → E} {a : ι → ℝ}
    {M : Ω → ℝ} (hM_meas : AEMeasurable M μ) (hM_pos : ∀ᵐ ω ∂μ, 0 < M ω)
    {r : ℝ} (hr : 0 < r) (ha : ∀ᶠ i in l, 0 < a i)
    (h_int : ∀ᶠ i in l, Integrable (fun ω ↦ ‖X i ω‖ ^ r * M ω) μ)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, (∫ ω, ‖X i ω‖ ^ r * M ω ∂μ) ≤ C * (a i) ^ r) :
    IsTightFamily μ l (fun i ω ↦ (a i)⁻¹ • X i ω) := by
  obtain ⟨C, hC_ev⟩ := hC
  have hscale : ∀ᶠ i in l, ∀ ω,
      ‖(a i)⁻¹ • X i ω‖ ^ r * M ω = (a i ^ r)⁻¹ * (‖X i ω‖ ^ r * M ω) :=
    ha.mono fun i hai ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hai.le),
        Real.mul_rpow (inv_nonneg.mpr hai.le) (norm_nonneg _), Real.inv_rpow hai.le, mul_assoc]
  refine isTightFamily_of_bdd_integral_rpow_mul hM_meas hM_pos hr
    ((hscale.and h_int).mono fun _ ⟨hs, hi⟩ ↦ by simp_rw [hs]; exact hi.const_mul _)
    ⟨C, (ha.and (hscale.and hC_ev)).mono fun i ⟨hai, hs, hci⟩ ↦ ?_⟩
  simp_rw [hs]; rw [integral_const_mul]
  have hpos : 0 < a i ^ r := Real.rpow_pos_of_pos hai r
  exact (mul_le_mul_of_nonneg_left hci (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp)

/-- Bochner-integral change-of-measure $L^r$ tightness criterion for varying nonnegative densities
`D i` converging to `1` in `μ`-measure along `l`. -/
theorem isTightFamily_of_tendstoInMeasure_one_integral_rpow_mul [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {D : ι → Ω → ℝ}
    (hD_nn : ∀ᶠ i in l, 0 ≤ᵐ[μ] D i) (hD_one : TendstoInMeasure μ D l (fun _ ↦ (1 : ℝ)))
    {r : ℝ} (hr : 0 < r)
    (h_int : ∀ᶠ i in l, Integrable (fun ω ↦ ‖X i ω‖ ^ r * D i ω) μ)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, (∫ ω, ‖X i ω‖ ^ r * D i ω ∂μ) ≤ C) :
    IsTightFamily μ l X := by
  obtain ⟨C, hC_ev⟩ := hC
  rw [isTightFamily_iff_isTightENormFamily]
  refine isTightENormFamily_of_tilted_lintegral_le hr
    ((h_int.and hD_nn).mono fun _ ⟨hi, hdi⟩ ↦
      hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.congr (ofReal_rpow_mul_ae_eq hr hdi))
    (exists_pos_eventually_measure_le_of_tendstoInMeasure_one hD_one)
    ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top,
      (hD_nn.and (h_int.and hC_ev)).mono fun i ⟨hdi, hi, hci⟩ ↦ ?_⟩
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ ‖X i ω‖ ^ r * D i ω :=
    hdi.mono fun _ hω ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) hω
  rw [← lintegral_congr_ae (ofReal_rpow_mul_ae_eq hr hdi),
    ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact ENNReal.ofReal_le_ofReal hci

/-- Bochner-integral change-of-measure $L^r$ convergence-in-measure criterion for varying
nonnegative densities `D i` converging to `1` in `μ`-measure along `l`. -/
theorem tendstoInMeasure_zero_of_tendstoInMeasure_one_integral_rpow_mul [SeminormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {D : ι → Ω → ℝ}
    (hD_nn : ∀ᶠ i in l, 0 ≤ᵐ[μ] D i) (hD_one : TendstoInMeasure μ D l (fun _ ↦ (1 : ℝ)))
    {r : ℝ} (hr : 0 < r)
    (h_int : ∀ᶠ i in l, Integrable (fun ω ↦ ‖X i ω‖ ^ r * D i ω) μ)
    (hzero : Tendsto (fun i ↦ ∫ ω, ‖X i ω‖ ^ r * D i ω ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ X l 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  have hlin_zero : Tendsto (fun i ↦ ∫⁻ ω, ENNReal.ofReal (D i ω) * ‖X i ω‖ₑ ^ r ∂μ) l (𝓝 0) := by
    have hof : Tendsto (fun i ↦ ENNReal.ofReal (∫ ω, ‖X i ω‖ ^ r * D i ω ∂μ)) l (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hzero
    refine hof.congr' ((hD_nn.and h_int).mono fun i ⟨hdi, hi⟩ ↦ ?_)
    have hnn : 0 ≤ᵐ[μ] fun ω ↦ ‖X i ω‖ ^ r * D i ω :=
      hdi.mono fun _ hω ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) hω
    rw [ofReal_integral_eq_lintegral_ofReal hi hnn,
      lintegral_congr_ae (ofReal_rpow_mul_ae_eq hr hdi)]
  have ht := tendsto_measure_enorm_of_tilted_lintegral_tendsto_zero hr
    ((h_int.and hD_nn).mono fun _ ⟨hi, hdi⟩ ↦
      hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.congr (ofReal_rpow_mul_ae_eq hr hdi))
    (exists_pos_eventually_measure_le_of_tendstoInMeasure_one hD_one) hlin_zero hη
  refine ht.congr fun i ↦ ?_
  simpa only [Pi.zero_apply, sub_zero] using congrArg μ (setOf_norm_ge_eq_enorm η (X i)).symm

end ChangeOfMeasure

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on the nontrivial probability space `(ℝ, Measure.dirac 0)`: the constant
unit sequence is tight along `atTop`. -/
theorem isTightFamily_dirac_const :
    IsTightFamily (Measure.dirac (0 : ℝ)) atTop (fun (_ : ℕ) (_ : ℝ) ↦ (1 : ℝ)) :=
  isTightFamily_const atTop aemeasurable_const

/-- Positive witness for `IsTightSupNormIcc` on `(ℝ, Measure.dirac 0)`: the deterministic
linear trajectory `s ↦ s` is tight in supremum norm on `[0, 1]`. -/
theorem isTightSupNormIcc_dirac_const :
    IsTightSupNormIcc (Measure.dirac (0 : ℝ)) atTop 1 (fun (_ : ℕ) (s : ℝ) (_ : ℝ) ↦ s) :=
  fun _ _ ↦ ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by
    have hempty : {ω : ℝ | ENNReal.ofReal 1 < supENormIcc (fun s _ ↦ s) 1 ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, supENormIcc_le_iff]
      intro s hs
      rw [← ofReal_norm, Real.norm_of_nonneg hs.1]
      exact ENNReal.ofReal_le_ofReal hs.2
    rw [hempty, measure_empty]
    exact bot_le⟩

/-- Negative witness on any probability space `(Ω, μ)`: the deterministic diverging sequence
`X n _ = (n : ℝ)` is not tight along `atTop`. -/
theorem not_isTightFamily_nat_cast {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬ IsTightFamily μ atTop (fun (n : ℕ) (_ : Ω) ↦ (n : ℝ)) := by
  intro h
  obtain ⟨M, -, hEv⟩ := h (1 / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  obtain ⟨k, hk⟩ := exists_nat_gt (max M N)
  have hkM : M < (k : ℝ) := (le_max_left M N).trans_lt hk
  have hle := hN k (Nat.le_of_lt (Nat.cast_lt.mp ((le_max_right M N).trans_lt hk)))
  have huniv : {ω : Ω | M < ‖(k : ℝ)‖} = Set.univ := by ext; simp [hkM]
  rw [huniv, measure_univ] at hle
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact not_lt_of_ge hle hlt

/-- Concrete negative witness on the nontrivial probability space `(ℝ, Measure.dirac 0)`. -/
theorem not_isTightFamily_dirac_nat_cast :
    ¬ IsTightFamily (Measure.dirac (0 : ℝ)) atTop (fun (n : ℕ) (_ : ℝ) ↦ (n : ℝ)) :=
  not_isTightFamily_nat_cast (Measure.dirac (0 : ℝ))

/-- Sharpness counterexample for the change-of-measure $L^r$ tightness criterion: on the fair
two-point probability space `(Bool, μ)` with a genuine probability density `D ≥ 0` (`∫ D ∂μ = 1`)
that vanishes on `{false}`, there exists a sequence `X : ℕ → Bool → ℝ` whose tilted $L^r$ moments
`∫ b, ‖X n b‖ ^ r * D b ∂μ` are identically `0` for every `r > 0` and every `n : ℕ`, yet `X` is
not tight under `μ` along `atTop`. -/
theorem exists_tilted_integral_zero_not_isTightFamily :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (D : Bool → ℝ) (X : ℕ → Bool → ℝ),
      (∀ b, 0 ≤ D b) ∧ (∫ b, D b ∂μ = 1) ∧
      (∀ r : ℝ, 0 < r → ∀ n : ℕ, ∫ b, ‖X n b‖ ^ r * D b ∂μ = 0) ∧
      ¬ IsTightFamily μ atTop X := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  let D : Bool → ℝ := fun b ↦ if b then 2 else 0
  let X : ℕ → Bool → ℝ := fun n b ↦ if b then 0 else (n : ℝ)
  refine ⟨μ, hprob, D, X, fun b ↦ by cases b <;> norm_num [D], ?_, ?_, ?_⟩
  · have hμ₁ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (true : Bool)) := ⟨by simp⟩
    have hμ₂ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (false : Bool)) := ⟨by simp⟩
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [D]
  · intro r hr n
    have hzero : ∀ b : Bool, ‖X n b‖ ^ r * D b = 0 := fun b ↦ by
      cases b <;> simp [X, D, Real.zero_rpow hr.ne']
    simp_rw [hzero]
    exact integral_zero _ _
  · intro htight
    obtain ⟨M, -, hEv⟩ := htight (1 / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
    obtain ⟨k, hk⟩ := exists_nat_gt (max M N)
    have hkM : M < (k : ℝ) := (le_max_left M N).trans_lt hk
    have hle := hN k (Nat.le_of_lt (Nat.cast_lt.mp ((le_max_right M N).trans_lt hk)))
    have hfalse_mem : false ∈ {b : Bool | M < ‖X k b‖} := by simp [X, hkM]
    have hge : (1 / 2 : ℝ≥0∞) ≤ μ {b : Bool | M < ‖X k b‖} := by
      calc (1 / 2 : ℝ≥0∞)
          = ((1 / 2 : ℝ≥0∞) • Measure.dirac false) {b : Bool | M < ‖X k b‖} := by
            rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hfalse_mem,
              Pi.one_apply, mul_one]
        _ ≤ μ {b : Bool | M < ‖X k b‖} := by
            rw [FunLike.coe_add, Pi.add_apply]; exact le_add_self
    have hlt : ENNReal.ofReal (1 / 4 : ℝ) < (1 / 2 : ℝ≥0∞) := by
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [hhalf]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact not_lt_of_ge (hge.trans hle) hlt

end Witnesses

end ProbabilityTheory
