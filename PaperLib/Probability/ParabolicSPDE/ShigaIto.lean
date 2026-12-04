module

public import PaperLib.Probability.ParabolicSPDE.ShigaParseval

/-!
# Limit Martingale and Cross-Variation Identification

This module passes the pre-limit asymptotic martingale and Brownian cross-variation limits
(`ShigaCross`) through weak convergence `shigaCanonLaw ... (φ_sub j) → P` on `ShigaPathSpace`,
using the continuous adapted box surrogates from `ShigaSurrogate` and `L^p` integrability
results from `ShigaParseval`.

## Main declarations

* `ProbabilityTheory.Shiga.tendsto_integral_shigaCanonLaw_of_sq_bound`: uniform-`L²` weak-limit
  integral transfer along `shigaCanonLaw`.
* `ProbabilityTheory.Shiga.memLp_shigaLimBeta_even`, `memLp_shigaLimW_even`: `L^{2p}(P)`
  integrability of the limit cylindrical Brownian coordinates.
* `ProbabilityTheory.Shiga.condExp_shigaLimMart`: `shigaLimMart u₀ φ` is a `shigaFiltration`-
  martingale under `P`.
* `ProbabilityTheory.Shiga.condExp_shigaLimMart_mul_beta`,
  `ProbabilityTheory.Shiga.condExp_shigaLimMart_mul_w`: exact limit cross-variations of
  `shigaLimMart u₀ φ` against `shigaLimBeta k` and `shigaLimW k`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory PaperLib.Probability.ParabolicSPDE
  ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Weak-Limit Integral Transfer, Brownian Moments, and Pre-Limit `L²` Bounds -/

section WeakTransferAndMoments

/-- Uniform-`L²` weak-limit integral transfer along a weakly convergent subsequence
`shigaCanonLaw ... (φ_sub j) → P`. -/
lemma tendsto_integral_shigaCanonLaw_of_sq_bound
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    {g : ShigaPathSpace → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hint : ∀ j : ℕ,
      Integrable (fun ω ↦ (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
        hh_meas hh_bdd (φ_sub j) ω)) ^ 2) shigaCoinMeasure)
    (hC : ∀ j : ℕ,
      ∫ ω, (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) ^ 2
        ∂shigaCoinMeasure ≤ C) :
    Integrable g (P : Measure ShigaPathSpace) ∧
      Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure)
        atTop (𝓝 (∫ z, g z ∂(P : Measure ShigaPathSpace))) := by
  let μs : ℕ → ProbabilityMeasure ShigaPathSpace := fun j ↦
    ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j), inferInstance⟩
  have htend_fin : Tendsto (fun j ↦ (μs j).toFiniteMeasure) atTop (𝓝 P.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hweak
  have hsq_bd : ∀ᶠ j in atTop,
      ∫⁻ z, ENNReal.ofReal ((g z) ^ 2) ∂((μs j).toFiniteMeasure : Measure ShigaPathSpace) ≤
        (Real.toNNReal C : ℝ≥0∞) := .of_forall fun j ↦ by
    have hmeas_sq : Measurable (fun z : ShigaPathSpace ↦ ENNReal.ofReal ((g z) ^ 2)) :=
      (hg.pow 2).measurable.ennreal_ofReal
    change ∫⁻ z, ENNReal.ofReal ((g z) ^ 2)
      ∂(shigaCoinMeasure.map (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
        hh_meas hh_bdd (φ_sub j))) ≤ _
    rw [lintegral_map hmeas_sq
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)),
      ← ofReal_integral_eq_lintegral_ofReal (hint j) (.of_forall fun _ ↦ sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (hC j)).trans_eq
      (by rw [ENNReal.ofReal_eq_coe_nnreal hC0]; congr 1; ext; exact (Real.coe_toNNReal C hC0).symm)
  obtain ⟨hP_int, htend⟩ :=
    tendsto_integral_of_continuous_of_sq_bound htend_fin hg (C := Real.toNNReal C) hsq_bd
  refine ⟨hP_int, ?_⟩
  have hmap : ∀ j : ℕ,
      ∫ z, g z ∂((μs j).toFiniteMeasure : Measure ShigaPathSpace) =
        ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure := fun j ↦ by
    change ∫ z, g z ∂(shigaCoinMeasure.map (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j))) = _
    exact integral_map
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)).aemeasurable
      hg.aestronglyMeasurable
  exact htend.congr fun j ↦ hmap j

/-- Even-order `L^{2p}(P)` membership of `shigaLimBeta k t` under any weak limit `P`. -/
lemma memLp_shigaLimBeta_even
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    (k : ℕ) (t : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    MemLp (shigaLimBeta k t) ((2 * p : ℕ) : ℝ≥0∞) (P : Measure ShigaPathSpace) := by
  let μs : ℕ → ProbabilityMeasure ShigaPathSpace := fun j ↦
    ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j), inferInstance⟩
  have htend_fin : Tendsto (fun j ↦ (μs j).toFiniteMeasure) atTop (𝓝 P.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hweak
  let g : ShigaPathSpace → ℝ≥0 := fun z ↦ ‖shigaLimBeta k t z‖₊ ^ (2 * p)
  have hg_cont : Continuous g :=
    (continuous_nnNorm.comp (continuous_shigaLimBeta_eval k t)).pow (2 * p)
  set C : ℝ := rademacherBdgConst p * ((t : ℝ) + 1) ^ p
  have hle : ∫⁻ z, (g z : ℝ≥0∞) ∂(P : Measure ShigaPathSpace) ≤ ENNReal.ofReal C := by
    change ∫⁻ z, (g z : ℝ≥0∞) ∂(P.toFiniteMeasure : Measure ShigaPathSpace) ≤ _
    refine lintegral_le_of_tendsto_finiteMeasure htend_fin hg_cont (.of_forall fun j ↦ ?_)
    have hmeas_g : Measurable (fun z : ShigaPathSpace ↦ (g z : ℝ≥0∞)) :=
      hg_cont.measurable.coe_nnreal_ennreal
    change ∫⁻ z, (g z : ℝ≥0∞) ∂(shigaCoinMeasure.map (shigaCanonMap γ u₀ b h M_h
      hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))) ≤ _
    rw [lintegral_map hmeas_g
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))]
    have hpt : (fun ω ↦ (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd (φ_sub j) ω) : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal ((shigaWalkBeta b M_h (φ_sub j) k t ω) ^ (2 * p)) := by
      ext ω
      dsimp only [g]
      rw [shigaLimBeta_canonMap]
      change ((‖_‖₊ ^ (2 * p) : ℝ≥0) : ℝ≥0∞) = ((Real.toNNReal (_ ^ (2 * p)) : ℝ≥0) : ℝ≥0∞)
      congr 1; ext
      simp only [NNReal.coe_pow, coe_nnNorm, norm_eq_abs, pow_mul, sq_abs,
        Real.coe_toNNReal _ (pow_nonneg (sq_nonneg _) _)]
    rw [hpt]
    have hint : Integrable (fun ω ↦ (shigaWalkBeta b M_h (φ_sub j) k t ω) ^ (2 * p))
        shigaCoinMeasure := by
      have hmeas := (measurable_shigaWalkBeta b M_h (φ_sub j) k t).pow_const (2 * p)
      refine shiga_integrable_of_bdd_meas hmeas
        (C := ((√(shigaStepSize b M_h (φ_sub j)) *
          ((⌊(shigaStepsPerUnit b M_h (φ_sub j) : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1)) ^ (2 * p)))
        fun ω ↦ ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_shigaWalkBeta_le b M_h (φ_sub j) k t ω) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun ω ↦ by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (shigaWalkBeta_moment_bound b M_h (φ_sub j) k t hp)
  have h2p_ne0 : ((2 * p : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * p ≠ 0)
  have h2p_netop : ((2 * p : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * p)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2p_ne0 h2p_netop
    (continuous_shigaLimBeta_eval k t).aestronglyMeasurable]
  have hpow : ∀ z : ShigaPathSpace,
      ‖shigaLimBeta k t z‖ₑ ^ (((2 * p : ℕ) : ℝ≥0∞).toReal) = (g z : ℝ≥0∞) := fun z ↦ by
    rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, eNorm_eq_nnNorm]
    rfl
  simp_rw [hpow]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne

/-- Even-order `L^{2p}(P)` membership of `shigaLimW k t` under any weak limit `P`. -/
lemma memLp_shigaLimW_even
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    (k : ℕ) (t : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    MemLp (shigaLimW k t) ((2 * p : ℕ) : ℝ≥0∞) (P : Measure ShigaPathSpace) := by
  let μs : ℕ → ProbabilityMeasure ShigaPathSpace := fun j ↦
    ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j), inferInstance⟩
  have htend_fin : Tendsto (fun j ↦ (μs j).toFiniteMeasure) atTop (𝓝 P.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hweak
  let g : ShigaPathSpace → ℝ≥0 := fun z ↦ ‖shigaLimW k t z‖₊ ^ (2 * p)
  have hg_cont : Continuous g :=
    (continuous_nnNorm.comp (continuous_shigaLimW_eval k t)).pow (2 * p)
  set C : ℝ := rademacherBdgConst p * ((t : ℝ) + 1) ^ p
  have hle : ∫⁻ z, (g z : ℝ≥0∞) ∂(P : Measure ShigaPathSpace) ≤ ENNReal.ofReal C := by
    change ∫⁻ z, (g z : ℝ≥0∞) ∂(P.toFiniteMeasure : Measure ShigaPathSpace) ≤ _
    refine lintegral_le_of_tendsto_finiteMeasure htend_fin hg_cont (.of_forall fun j ↦ ?_)
    have hmeas_g : Measurable (fun z : ShigaPathSpace ↦ (g z : ℝ≥0∞)) :=
      hg_cont.measurable.coe_nnreal_ennreal
    change ∫⁻ z, (g z : ℝ≥0∞) ∂(shigaCoinMeasure.map (shigaCanonMap γ u₀ b h M_h
      hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))) ≤ _
    rw [lintegral_map hmeas_g
      (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))]
    have hpt : (fun ω ↦ (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd (φ_sub j) ω) : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal ((shigaWalkW b M_h (φ_sub j) k t ω) ^ (2 * p)) := by
      ext ω
      dsimp only [g]
      rw [shigaLimW_canonMap]
      change ((‖_‖₊ ^ (2 * p) : ℝ≥0) : ℝ≥0∞) = ((Real.toNNReal (_ ^ (2 * p)) : ℝ≥0) : ℝ≥0∞)
      congr 1; ext
      simp only [NNReal.coe_pow, coe_nnNorm, norm_eq_abs, pow_mul, sq_abs,
        Real.coe_toNNReal _ (pow_nonneg (sq_nonneg _) _)]
    rw [hpt]
    have hint : Integrable (fun ω ↦ (shigaWalkW b M_h (φ_sub j) k t ω) ^ (2 * p))
        shigaCoinMeasure := by
      have hmeas := (measurable_shigaWalkW b M_h (φ_sub j) k t).pow_const (2 * p)
      refine shiga_integrable_of_bdd_meas hmeas
        (C := ((√(shigaStepSize b M_h (φ_sub j)) *
          ((⌊(shigaStepsPerUnit b M_h (φ_sub j) : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1)) ^ (2 * p)))
        fun ω ↦ ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_shigaWalkW_le b M_h (φ_sub j) k t ω) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun ω ↦ by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (shigaWalkW_moment_bound b M_h (φ_sub j) k t hp)
  have h2p_ne0 : ((2 * p : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * p ≠ 0)
  have h2p_netop : ((2 * p : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * p)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2p_ne0 h2p_netop
    (continuous_shigaLimW_eval k t).aestronglyMeasurable]
  have hpow : ∀ z : ShigaPathSpace,
      ‖shigaLimW k t z‖ₑ ^ (((2 * p : ℕ) : ℝ≥0∞).toReal) = (g z : ℝ≥0∞) := fun z ↦ by
    rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, eNorm_eq_nnNorm]
    rfl
  simp_rw [hpow]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne

/-- Elementary Cauchy–Schwarz inequality on `Set.Ioc s t` with respect to `nnvolume`. -/
lemma sq_setIntegral_Ioc_nnvolume_le {f : ℝ≥0 → ℝ} (hf : Continuous f) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (∫ r in Set.Ioc s t, f r ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ r in Set.Ioc s t, (f r) ^ 2 ∂nnvolume := by
  have hf_int : IntegrableOn f (Set.Ioc s t) nnvolume :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hf2_int : IntegrableOn (fun r ↦ (f r) ^ 2) (Set.Ioc s t) nnvolume :=
    ((hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
  set I : ℝ := ∫ r in Set.Ioc s t, f r ∂nnvolume
  set A : ℝ := ∫ r in Set.Ioc s t, (f r) ^ 2 ∂nnvolume
  set L : ℝ := ((t - s : ℝ≥0) : ℝ)
  have hL_eq : nnvolume.real (Set.Ioc s t) = L := by
    rw [Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal]
  have hL_le : L ≤ (t : ℝ) := NNReal.coe_le_coe.2 tsub_le_self
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le (NNReal.coe_nonneg (t - s)) with hL0 | hLpos
  · have hts : t = s := by
      have hsub : t - s = 0 := by exact_mod_cast hL0.symm
      exact le_antisymm (tsub_eq_zero_iff_le.1 hsub) hst
    subst hts
    simp [I, A]
  · set c : ℝ := I / L
    have hnn : 0 ≤ ∫ r in Set.Ioc s t, (f r - c) ^ 2 ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have hexp : ∫ r in Set.Ioc s t, (f r - c) ^ 2 ∂nnvolume = A - 2 * c * I + c ^ 2 * L := by
      have hpt : (fun r ↦ (f r - c) ^ 2) = fun r ↦ ((f r) ^ 2 - (2 * c) * f r) + c ^ 2 := by
        ext r; ring
      have h2cf : IntegrableOn (fun r ↦ (2 * c) * f r) (Set.Ioc s t) nnvolume :=
        hf_int.const_mul (2 * c)
      have hsub : IntegrableOn (fun r ↦ (f r) ^ 2 - (2 * c) * f r) (Set.Ioc s t) nnvolume :=
        hf2_int.sub h2cf
      rw [hpt, integral_add hsub (integrableOn_const (hs := hmeas_lt)),
        integral_sub hf2_int h2cf, integral_const_mul, setIntegral_const,
        smul_eq_mul, hL_eq]
      ring
    rw [hexp] at hnn
    have hI2 : I ^ 2 ≤ L * A := by
      have hcalc : A - 2 * c * I + c ^ 2 * L = A - I ^ 2 / L := by
        dsimp only [c]; field_simp [hLpos.ne']; ring
      rw [hcalc] at hnn
      have hdiv : I ^ 2 / L ≤ A := by linarith
      nlinarith [(div_le_iff₀ hLpos).1 hdiv]
    exact hI2.trans (mul_le_mul_of_nonneg_right hL_le hA0)

/-- Unified boundedness and `L²` moment bound for pre-limit time integrals of any continuous
functional factoring through `shigaCanU`. -/
lemma shigaCan_setIntegral_bdd_and_sq_bound
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n T : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (htT : (t : ℝ) ≤ (T : ℝ))
    {H : ℝ≥0 → ShigaCoin → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hH_dep : ∀ r : ℝ≥0, (r : ℝ) ≤ (T : ℝ) → ∀ ω₁ ω₂ : ShigaCoin,
      (∀ x, shigaCanU γ u₀ b h M_h n r ω₁ x = shigaCanU γ u₀ b h M_h n r ω₂ x) →
        H r ω₁ = H r ω₂)
    (hH_cont : ∀ ω : ShigaCoin, Continuous (fun r : ℝ≥0 ↦ H r ω))
    (hH_L2 : ∀ r : ℝ≥0, (r : ℝ) ≤ (T : ℝ) →
      ∫ ω, (H r ω) ^ 2 ∂shigaCoinMeasure ≤ C) :
    (∃ B : ℝ, ∀ ω : ShigaCoin, |∫ r in Set.Ioc s t, H r ω ∂nnvolume| ≤ B) ∧
      ∫ ω, (∫ r in Set.Ioc s t, H r ω ∂nnvolume) ^ 2 ∂shigaCoinMeasure ≤
        (t : ℝ) ^ 2 * C := by
  set rr : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  choose ωv hωv using shigaCoinPrefix_surjective (n + 1) rr
  let F : (Fin rr → Bool) → ℝ≥0 → ℝ := fun v r ↦ H r (ωv v)
  have hHF : ∀ r : ℝ≥0, (r : ℝ) ≤ (T : ℝ) → ∀ ω : ShigaCoin,
      H r ω = F (shigaCoinPrefix (n + 1) rr ω) r := fun r hr ω ↦
    hH_dep r hr ω (ωv (shigaCoinPrefix (n + 1) rr ω)) fun x ↦ by
      rw [hΨ r hr ω x, hΨ r hr (ωv (shigaCoinPrefix (n + 1) rr ω)) x, hωv]
  have hF_cont : ∀ v, Continuous (F v) := fun v ↦ hH_cont (ωv v)
  have hint_eq : ∀ ω : ShigaCoin,
      ∫ r in Set.Ioc s t, H r ω ∂nnvolume =
        ∫ r in Set.Ioc s t, F (shigaCoinPrefix (n + 1) rr ω) r ∂nnvolume := fun ω ↦
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      hHF r ((NNReal.coe_le_coe.2 hr.2).trans htT) ω
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_abs_le_comp_shigaCoinPrefix (n + 1) rr
      (fun v ↦ ∫ r in Set.Ioc s t, F v r ∂nnvolume)
    exact ⟨B, fun ω ↦ by rw [hint_eq ω]; exact hB ω⟩
  · have hcs : ∀ ω : ShigaCoin,
        (∫ r in Set.Ioc s t, H r ω ∂nnvolume) ^ 2 ≤
          (t : ℝ) * ∫ r in Set.Ioc s t, (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2 ∂nnvolume := by
      intro ω
      rw [hint_eq ω]
      exact sq_setIntegral_Ioc_nnvolume_le (hF_cont _) hst
    have hL_int : Integrable (fun ω ↦ (∫ r in Set.Ioc s t, H r ω ∂nnvolume) ^ 2)
        shigaCoinMeasure := by
      have heq : (fun ω ↦ (∫ r in Set.Ioc s t, H r ω ∂nnvolume) ^ 2) =
          fun ω ↦ (∫ r in Set.Ioc s t, F (shigaCoinPrefix (n + 1) rr ω) r ∂nnvolume) ^ 2 :=
        funext fun ω ↦ by rw [hint_eq ω]
      rw [heq]
      exact integrable_comp_shigaCoinPrefix (n + 1) rr
        (fun v ↦ (∫ r in Set.Ioc s t, F v r ∂nnvolume) ^ 2)
    have hR_int : Integrable (fun ω ↦
        (t : ℝ) * ∫ r in Set.Ioc s t, (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2 ∂nnvolume)
        shigaCoinMeasure :=
      (integrable_comp_shigaCoinPrefix (n + 1) rr
        (fun v ↦ ∫ r in Set.Ioc s t, (F v r) ^ 2 ∂nnvolume)).const_mul (t : ℝ)
    have hswap := integral_shigaCoin_integral_swap_gen (nnvolume.restrict (Set.Ioc s t))
      (n + 1) rr (fun v r ↦ (F v r) ^ 2) fun v ↦
        (((continuous_pow 2).comp (hF_cont v)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hinner_int : IntegrableOn
        (fun r : ℝ≥0 ↦ ∫ ω, (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2 ∂shigaCoinMeasure)
        (Set.Ioc s t) nnvolume := by
      have hrew : (fun r : ℝ≥0 ↦
          ∫ ω, (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2 ∂shigaCoinMeasure) =
          fun r ↦ ∑ v : Fin rr → Bool,
            (shigaCoinMeasure (shigaCoinPrefix (n + 1) rr ⁻¹' {v})).toReal * (F v r) ^ 2 :=
        funext fun r ↦ integral_comp_shigaCoinPrefix (n + 1) rr (fun v ↦ (F v r) ^ 2)
      rw [hrew]
      exact (continuous_finsetSum Finset.univ fun v _ ↦
        continuous_const.mul ((hF_cont v).pow 2)).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    calc ∫ ω, (∫ r in Set.Ioc s t, H r ω ∂nnvolume) ^ 2 ∂shigaCoinMeasure
        ≤ ∫ ω, (t : ℝ) *
            ∫ r in Set.Ioc s t, (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2 ∂nnvolume
            ∂shigaCoinMeasure := integral_mono hL_int hR_int hcs
      _ = (t : ℝ) * ∫ r in Set.Ioc s t,
            (∫ ω, (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2 ∂shigaCoinMeasure) ∂nnvolume := by
          rw [integral_const_mul, hswap]
      _ ≤ (t : ℝ) * ∫ _r in Set.Ioc s t, C ∂nnvolume := by
          refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg t)
          refine setIntegral_mono_on hinner_int (integrableOn_const (hs := hmeas_lt))
            measurableSet_Ioc fun r hr ↦ ?_
          have hrT : (r : ℝ) ≤ (T : ℝ) := (NNReal.coe_le_coe.2 hr.2).trans htT
          have heq : (fun ω ↦ (F (shigaCoinPrefix (n + 1) rr ω) r) ^ 2) =
              fun ω ↦ (H r ω) ^ 2 := funext fun ω ↦ by rw [hHF r hrT ω]
          rw [heq]
          exact hH_L2 r hrT
      _ ≤ (t : ℝ) ^ 2 * C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc,
            ENNReal.coe_toReal]
          have hsub : ((t - s : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast tsub_le_self
          have h1 : ((t - s : ℝ≥0) : ℝ) * C ≤ (t : ℝ) * C :=
            mul_le_mul_of_nonneg_right hsub hC0
          nlinarith [NNReal.coe_nonneg t]

end WeakTransferAndMoments

/-! ### Section 2: Limit Martingale Property -/

section LimitMartingale

/-- **Limit martingale property**: under any weak limit `P` with full-measure `shigaGlobalGood u₀`
and `L^{26}` box moment bounds, `shigaLimMart u₀ φ` is a `shigaFiltration`-martingale. -/
theorem condExp_shigaLimMart
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
        (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) (φ_sub j), inferInstance⟩)
      atTop (𝓝 P))
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (P : Measure ShigaPathSpace)[shigaLimMart u₀ φ t | shigaFiltration s] =ᵐ[
      (P : Measure ShigaPathSpace)] shigaLimMart u₀ φ s := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  have htT : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := le_shigaSliceT_add_one t
  have hsT : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hst).trans htT
  have hMt_int : Integrable (shigaLimMart u₀ φ t) (P : Measure ShigaPathSpace) :=
    (memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp)) hsupp t
      (p := 1) (by norm_num)).integrable le_rfl
  have hMs_int : Integrable (shigaLimMart u₀ φ s) (P : Measure ShigaPathSpace) :=
    (memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp)) hsupp s
      (p := 1) (by norm_num)).integrable le_rfl
  have hY_ae : shigaBoxMart T R u₀ φ s =ᵐ[(P : Measure ShigaPathSpace)]
      shigaLimMart u₀ φ s := by
    filter_upwards [hgood] with z hz
    exact shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR hsT hz
  have hX_ae : shigaBoxMart T R u₀ φ t =ᵐ[(P : Measure ShigaPathSpace)]
      shigaLimMart u₀ φ t := by
    filter_upwards [hgood] with z hz
    exact shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR htT hz
  have hY_int : Integrable (shigaBoxMart T R u₀ φ s) (P : Measure ShigaPathSpace) :=
    hMs_int.congr hY_ae.symm
  have hY_sm : StronglyMeasurable[shigaFiltration s] (shigaBoxMart T R u₀ φ s) :=
    stronglyMeasurable_shigaBoxMart hu₀_cont hu₀_tem hφ hsupp hsT
  obtain ⟨C_M, hCM0, hCM⟩ := shigaCanMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp (T + 1) (p := 1) le_rfl
  refine (shiga_condExp_eq_of_forall_cylinder hMt_int hY_int hY_sm fun m cs G ↦ ?_).trans hY_ae
  let proj : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
  let g : ShigaPathSpace → ℝ := fun z ↦
    G (proj z) * (shigaBoxMart T R u₀ φ t z - shigaBoxMart T R u₀ φ s z)
  have hg_cont : Continuous g :=
    (G.continuous.comp hproj_cont).mul
      ((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp t).sub
        (continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp s))
  have hg_canon : ∀ n ω,
      g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
        G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          (shigaCanMart γ u₀ b h M_h n φ t ω - shigaCanMart γ u₀ b h M_h n φ s ω) := fun n ω ↦ by
    dsimp only [g]
    rw [shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR htT n ω,
      shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR hsT n ω]
  have hlim_zero : Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop (𝓝 0) := by
    have hfull := tendsto_integral_mul_shigaCanMart_sub hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ hsupp hst
      (F := fun n ω ↦ G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)))
      (CF := ‖G‖)
      (fun n ↦ factorsThroughSet_cylinder_canonMap hu₀_cont hu₀_nn b hh_meas hh_bdd n cs G)
      (fun n ω ↦ by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
    have hcomp := hfull.comp hφ_mono.tendsto_atTop
    simpa only [Function.comp_def, ← hg_canon] using hcomp
  have hlim_P : Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, g z ∂(P : Measure ShigaPathSpace))) := by
    refine (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hg_cont (C := 4 * ‖G‖ ^ 2 * C_M) (by positivity) (fun j ↦ ?_) (fun j ↦ ?_)).2
    · obtain ⟨_, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ t
      obtain ⟨_, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ s
      refine shiga_integrable_sq_of_bdd
        (hg_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
        (C := ‖G‖ * (Bt + Bs)) fun ω ↦ ?_
      rw [hg_canon, abs_mul]
      refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
        ((abs_sub _ _).trans (add_le_add (hBt ω) (hBs ω))) (abs_nonneg _) (norm_nonneg _)
    · obtain ⟨hmCt, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ t
      obtain ⟨hmCs, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ s
      have hsq_t := shiga_integrable_sq_of_bdd hmCt hBt
      have hsq_s := shiga_integrable_sq_of_bdd hmCs hBs
      have hg_sq : Integrable (fun ω ↦ (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd (φ_sub j) ω)) ^ 2) shigaCoinMeasure := by
        refine shiga_integrable_sq_of_bdd
          (hg_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
          (C := ‖G‖ * (Bt + Bs)) fun ω ↦ ?_
        rw [hg_canon, abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
          ((abs_sub _ _).trans (add_le_add (hBt ω) (hBs ω))) (abs_nonneg _) (norm_nonneg _)
      calc ∫ ω, (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
              hh_meas hh_bdd (φ_sub j) ω)) ^ 2 ∂shigaCoinMeasure
          ≤ ∫ ω, ((2 * ‖G‖ ^ 2) * (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω) ^ 2 +
              (2 * ‖G‖ ^ 2) * (shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω) ^ 2)
              ∂shigaCoinMeasure := by
            refine integral_mono hg_sq ((hsq_t.const_mul _).add (hsq_s.const_mul _)) fun ω ↦ ?_
            rw [hg_canon, mul_pow]
            have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd (φ_sub j) ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
              have h1 := G.norm_coe_le_norm (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd (φ_sub j) ω))
              rw [Real.norm_eq_abs] at h1
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hsub2 : (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω -
                shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω) ^ 2 ≤
                2 * (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω) ^ 2 +
                2 * (shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω) ^ 2 := by
              nlinarith [sq_nonneg (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω +
                shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω)]
            nlinarith [sq_nonneg (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω -
              shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω)]
        _ = (2 * ‖G‖ ^ 2) * ∫ ω, (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω) ^ 2
              ∂shigaCoinMeasure +
            (2 * ‖G‖ ^ 2) * ∫ ω, (shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω) ^ 2
              ∂shigaCoinMeasure := by
            rw [integral_add (hsq_t.const_mul _) (hsq_s.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (2 * ‖G‖ ^ 2) * C_M + (2 * ‖G‖ ^ 2) * C_M :=
            add_le_add
              (mul_le_mul_of_nonneg_left (by simpa using hCM (φ_sub j) t htT) (by positivity))
              (mul_le_mul_of_nonneg_left (by simpa using hCM (φ_sub j) s hsT) (by positivity))
        _ = 4 * ‖G‖ ^ 2 * C_M := by ring
  have hzero : ∫ z, g z ∂(P : Measure ShigaPathSpace) = 0 := tendsto_nhds_unique hlim_P hlim_zero
  have hint_t : Integrable (fun z ↦ G (proj z) * shigaLimMart u₀ φ t z)
      (P : Measure ShigaPathSpace) :=
    hMt_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hint_s : Integrable (fun z ↦ G (proj z) * shigaBoxMart T R u₀ φ s z)
      (P : Measure ShigaPathSpace) :=
    hY_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hgae : g =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ G (proj z) * shigaLimMart u₀ φ t z - G (proj z) * shigaBoxMart T R u₀ φ s z := by
    filter_upwards [hX_ae] with z hz
    dsimp only [g]; rw [hz]; ring
  rw [integral_congr_ae hgae, integral_sub hint_t hint_s] at hzero
  linarith

end LimitMartingale

/-! ### Section 3: Limit Cross-Variations with `shigaLimBeta` and `shigaLimW` -/

section LimitCrossVariation

/-- **Limit cross-variation against `shigaLimBeta k`**:
`shigaLimMart u₀ φ t * shigaLimBeta k t - ∫_{Ioc 0 t} shigaLimPhi1 ... k` is a
`shigaFiltration`-martingale under `P`. -/
theorem condExp_shigaLimMart_mul_beta
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
        (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) (φ_sub j), inferInstance⟩)
      atTop (𝓝 P))
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    (P : Measure ShigaPathSpace)[fun z ↦
        shigaLimMart u₀ φ t z * shigaLimBeta k t z -
          ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume |
        shigaFiltration s] =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ shigaLimMart u₀ φ s z * shigaLimBeta k s z -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume := by
  have hγ0 : 0 < γ := by linarith
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  have htT : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := le_shigaSliceT_add_one t
  have hsT : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hst).trans htT
  have hMt_l2 := memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp))
    hsupp t (p := 2) (by norm_num)
  have hMs_l2 := memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp))
    hsupp s (p := 2) (by norm_num)
  have hβt_l2 : MemLp (shigaLimBeta k t) 2 (P : Measure ShigaPathSpace) := by
    simpa using memLp_shigaLimBeta_even hu₀_cont hu₀_nn b hh_meas hh_bdd hweak k t (p := 1) le_rfl
  have hβs_l2 : MemLp (shigaLimBeta k s) 2 (P : Measure ShigaPathSpace) := by
    simpa using memLp_shigaLimBeta_even hu₀_cont hu₀_nn b hh_meas hh_bdd hweak k s (p := 1) le_rfl
  have h2γ_le : ENNReal.ofReal (2 * γ) * 2 ≤ (26 : ℝ≥0∞) := calc
    ENNReal.ofReal (2 * γ) * 2 ≤ ENNReal.ofReal 2 * 2 := by gcongr; linarith
    _ ≤ (26 : ℝ≥0∞) := by norm_num
  have hXt_int : Integrable (fun z ↦
      shigaLimMart u₀ φ t z * shigaLimBeta k t z -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume)
      (P : Measure ShigaPathSpace) :=
    (hMt_l2.integrable_mul hβt_l2).sub
      ((memLp_setIntegral_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hgood hbox_mom
        hφ.continuous hsupp k t (p := 2) h2γ_le).integrable one_le_two)
  have hXs_int : Integrable (fun z ↦
      shigaLimMart u₀ φ s z * shigaLimBeta k s z -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume)
      (P : Measure ShigaPathSpace) :=
    (hMs_l2.integrable_mul hβs_l2).sub
      ((memLp_setIntegral_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hgood hbox_mom
        hφ.continuous hsupp k s (p := 2) h2γ_le).integrable one_le_two)
  let Y_box : ShigaPathSpace → ℝ := fun z ↦
    shigaBoxMart T R u₀ φ s z * shigaLimBeta k s z -
      ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaBoxModeB γ T R u₀ b φ k r z ∂nnvolume
  have hY_ae : Y_box =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ shigaLimMart u₀ φ s z * shigaLimBeta k s z -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume := by
    filter_upwards [hgood] with z hz
    dsimp only [Y_box]
    rw [shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR hsT hz]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp hφR
      ((NNReal.coe_le_coe.2 hr.2).trans hsT) k hz
  have hY_int : Integrable Y_box (P : Measure ShigaPathSpace) := hXs_int.congr hY_ae.symm
  have hY_sm : StronglyMeasurable[shigaFiltration s] Y_box :=
    ((stronglyMeasurable_shigaBoxMart hu₀_cont hu₀_tem hφ hsupp hsT).mul
      (measurable_shigaPastEval_filtration (ShigaPastCoord.beta k s le_rfl)
        ).stronglyMeasurable).sub
      (stronglyMeasurable_setIntegral_Ioc_of_continuous_time
        (fun z ↦ continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R hγ0
          (integrable_basis_mul_test b hφ.continuous hsupp k) z)
        (fun r hr ↦ stronglyMeasurable_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b hφ.continuous
          hsupp k ((NNReal.coe_le_coe.2 hr).trans hsT)))
  obtain ⟨C_M4, hCM40, hCM4⟩ := shigaCanMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp (T + 1) (p := 2) (by omega)
  obtain ⟨C_B, hCB0, hCB⟩ := shigaCanModeB_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ.continuous hsupp (T + 1)
  refine (shiga_condExp_eq_of_forall_cylinder hXt_int hY_int hY_sm fun m cs G ↦ ?_).trans hY_ae
  let proj : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
  let g : ShigaPathSpace → ℝ := fun z ↦
    G (proj z) *
      (shigaBoxMart T R u₀ φ t z * shigaLimBeta k t z -
        shigaBoxMart T R u₀ φ s z * shigaLimBeta k s z -
        ∫ r in Set.Ioc s t, shigaBoxModeB γ T R u₀ b φ k r z ∂nnvolume)
  have hg_cont : Continuous g :=
    (G.continuous.comp hproj_cont).mul
      ((((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp t).mul
          (continuous_shigaLimBeta_eval k t)).sub
        ((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp s).mul
          (continuous_shigaLimBeta_eval k s))).sub
        (continuous_setIntegral_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R hφ.continuous hsupp
          k s t))
  have hg_canon : ∀ n ω,
      g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
        G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkBeta b M_h n k t ω -
           shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkBeta b M_h n k s ω -
           ∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) := fun n ω ↦ by
    dsimp only [g]
    rw [shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR htT n ω,
      shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR hsT n ω,
      shigaLimBeta_canonMap, shigaLimBeta_canonMap]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact shigaBoxModeB_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω
  have hlim_zero : Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop (𝓝 0) := by
    have hfull := tendsto_integral_mul_shigaCanMart_mul_walkBeta_sub hγ₁ hγ₂ hu₀_cont hu₀_nn
      hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp hst k
      (F := fun n ω ↦ G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)))
      (CF := ‖G‖)
      (fun n ↦ factorsThroughSet_cylinder_canonMap hu₀_cont hu₀_nn b hh_meas hh_bdd n cs G)
      (fun n ω ↦ by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
    simpa only [Function.comp_def, ← hg_canon] using hfull.comp hφ_mono.tendsto_atTop
  set C_β4 : ℝ := rademacherBdgConst 2 * ((t : ℝ) + 1) ^ 2
  have hCβ4_nn : 0 ≤ C_β4 := by
    have h0 := shigaWalkBeta_moment_bound b M_h 0 k t (p := 2) (by omega)
    have hnn : 0 ≤ ∫ ω, (shigaWalkBeta b M_h 0 k t ω) ^ (2 * 2) ∂shigaCoinMeasure :=
      integral_nonneg fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact hnn.trans h0
  set C_tot : ℝ := 3 * ‖G‖ ^ 2 * ((C_M4 + C_β4) + (t : ℝ) ^ 2 * (1 + C_B))
  have hmodeB_L2 : ∀ (n : ℕ) (r : ℝ≥0), (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) →
      ∫ ω, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂shigaCoinMeasure ≤ 1 + C_B := by
    intro n r hr
    set rr : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
    obtain ⟨Ψ, hΨ⟩ :=
      shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1)
    have hint2 : Integrable (fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2)
        shigaCoinMeasure := by
      have heq : (fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2) = fun ω ↦
          (∫ x : ℝ, (Ψ (shigaCoinPrefix (n + 1) rr ω) r x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 2 := by
        ext ω; rw [shigaCanModeB_def]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ r hr ω x])
      rw [heq]
      exact integrable_comp_shigaCoinPrefix (n + 1) rr
        (fun v ↦ (∫ x : ℝ, (Ψ v r x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 2)
    have hint4 : Integrable (fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 4)
        shigaCoinMeasure := by
      have heq : (fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 4) = fun ω ↦
          (∫ x : ℝ, (Ψ (shigaCoinPrefix (n + 1) rr ω) r x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 4 := by
        ext ω; rw [shigaCanModeB_def]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ r hr ω x])
      rw [heq]
      exact integrable_comp_shigaCoinPrefix (n + 1) rr
        (fun v ↦ (∫ x : ℝ, (Ψ v r x) ^ γ * (b k : ℝ → ℝ) x * φ x) ^ 4)
    calc ∫ ω, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂shigaCoinMeasure
        ≤ ∫ ω, (1 + (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 4) ∂shigaCoinMeasure :=
          integral_mono hint2 ((integrable_const _).add hint4) fun ω ↦ by
            nlinarith [sq_nonneg ((shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 - 1)]
      _ = 1 + ∫ ω, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 4 ∂shigaCoinMeasure := by
          rw [integral_add (integrable_const _) hint4, integral_const]
          simp [Measure.real]
      _ ≤ 1 + C_B := add_le_add le_rfl (hCB n k r hr)
  have hmodeB_int : ∀ n : ℕ,
      (∃ B : ℝ, ∀ ω, |∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume| ≤ B) ∧
      ∫ ω, (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2
        ∂shigaCoinMeasure ≤ (t : ℝ) ^ 2 * (1 + C_B) := fun n ↦
    shigaCan_setIntegral_bdd_and_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1) hst htT
      (by positivity)
      (fun r _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeB_def, shigaCanModeB_def]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hU x]))
      (fun ω ↦ continuous_shigaCanModeB hγ0 hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
        hφ.continuous hsupp n k ω)
      (hmodeB_L2 n)
  have hlim_P : Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, g z ∂(P : Measure ShigaPathSpace))) := by
    refine (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hg_cont (C := C_tot) (by positivity) (fun j ↦ ?_) (fun j ↦ ?_)).2
    · obtain ⟨_, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ t
      obtain ⟨_, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ s
      obtain ⟨Bi, hBi⟩ := (hmodeB_int (φ_sub j)).1
      set Wbt : ℝ := √(shigaStepSize b M_h (φ_sub j)) *
        ((⌊(shigaStepsPerUnit b M_h (φ_sub j) : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1)
      set Wbs : ℝ := √(shigaStepSize b M_h (φ_sub j)) *
        ((⌊(shigaStepsPerUnit b M_h (φ_sub j) : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1)
      refine shiga_integrable_sq_of_bdd
        (hg_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
        (C := ‖G‖ * (Bt * Wbt + Bs * Wbs + Bi)) fun ω ↦ ?_
      rw [hg_canon, abs_mul]
      refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
        (abs_nonneg _) (norm_nonneg _)
      have h1 : |shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω *
          shigaWalkBeta b M_h (φ_sub j) k t ω| ≤ Bt * Wbt := by
        rw [abs_mul]
        exact mul_le_mul (hBt ω) (abs_shigaWalkBeta_le b M_h (φ_sub j) k t ω)
          (abs_nonneg _) ((abs_nonneg _).trans (hBt ω))
      have h2 : |shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω *
          shigaWalkBeta b M_h (φ_sub j) k s ω| ≤ Bs * Wbs := by
        rw [abs_mul]
        exact mul_le_mul (hBs ω) (abs_shigaWalkBeta_le b M_h (φ_sub j) k s ω)
          (abs_nonneg _) ((abs_nonneg _).trans (hBs ω))
      have h3 := abs_sub (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω *
        shigaWalkBeta b M_h (φ_sub j) k t ω -
        shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω *
        shigaWalkBeta b M_h (φ_sub j) k s ω)
        (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h (φ_sub j) φ k r ω ∂nnvolume)
      have h4 := abs_sub (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω *
        shigaWalkBeta b M_h (φ_sub j) k t ω)
        (shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω *
        shigaWalkBeta b M_h (φ_sub j) k s ω)
      linarith [hBi ω]
    · set n : ℕ := φ_sub j
      obtain ⟨hmCt, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n φ t
      obtain ⟨hmCs, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n φ s
      obtain ⟨Bi, hBi⟩ := (hmodeB_int n).1
      set Wbt : ℝ := √(shigaStepSize b M_h n) *
        ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1)
      set Wbs : ℝ := √(shigaStepSize b M_h n) *
        ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1)
      have hMt4 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (hmCt.pow_const 4) (C := Bt ^ 4) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBt ω) 4
      have hMs4 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (hmCs.pow_const 4) (C := Bs ^ 4) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs ω) 4
      have hβt4 : Integrable (fun ω ↦ (shigaWalkBeta b M_h n k t ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas ((measurable_shigaWalkBeta b M_h n k t).pow_const 4)
          (C := Wbt ^ 4) fun ω ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_shigaWalkBeta_le b M_h n k t ω) 4
      have hβs4 : Integrable (fun ω ↦ (shigaWalkBeta b M_h n k s ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas ((measurable_shigaWalkBeta b M_h n k s).pow_const 4)
          (C := Wbs ^ 4) fun ω ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_shigaWalkBeta_le b M_h n k s ω) 4
      have hI_meas : Measurable (fun ω ↦
          ∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) := by
        have hrew : (fun ω ↦
            ∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) =
            (fun z ↦ ∫ r in Set.Ioc s t, shigaBoxModeB γ T R u₀ b φ k r z ∂nnvolume) ∘
              shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
          ext ω; dsimp only [Function.comp_def]
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          exact (shigaBoxModeB_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
            hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω).symm
        rw [hrew]
        exact (continuous_setIntegral_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R
          hφ.continuous hsupp k s t).measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
      have hI2 : Integrable (fun ω ↦
          (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2)
          shigaCoinMeasure := shiga_integrable_sq_of_bdd hI_meas hBi
      have hg2 : Integrable (fun ω ↦ (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd n ω)) ^ 2) shigaCoinMeasure := by
        refine shiga_integrable_sq_of_bdd
          (hg_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
          (C := ‖G‖ * (Bt * Wbt + Bs * Wbs + Bi)) fun ω ↦ ?_
        rw [hg_canon, abs_mul]
        refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
          (abs_nonneg _) (norm_nonneg _)
        have h1 : |shigaCanMart γ u₀ b h M_h n φ t ω *
            shigaWalkBeta b M_h n k t ω| ≤ Bt * Wbt := by
          rw [abs_mul]
          exact mul_le_mul (hBt ω) (abs_shigaWalkBeta_le b M_h n k t ω)
            (abs_nonneg _) ((abs_nonneg _).trans (hBt ω))
        have h2 : |shigaCanMart γ u₀ b h M_h n φ s ω *
            shigaWalkBeta b M_h n k s ω| ≤ Bs * Wbs := by
          rw [abs_mul]
          exact mul_le_mul (hBs ω) (abs_shigaWalkBeta_le b M_h n k s ω)
            (abs_nonneg _) ((abs_nonneg _).trans (hBs ω))
        have h3 := abs_sub (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkBeta b M_h n k t ω -
          shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkBeta b M_h n k s ω)
          (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume)
        have h4 := abs_sub (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkBeta b M_h n k t ω)
          (shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkBeta b M_h n k s ω)
        linarith [hBi ω]
      have hdom_int : Integrable (fun ω ↦ (3 * ‖G‖ ^ 2) *
          ((1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
              (shigaWalkBeta b M_h n k t ω) ^ 4) +
           (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
              (shigaWalkBeta b M_h n k s ω) ^ 4) +
           (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2))
          shigaCoinMeasure :=
        ((((hMt4.add hβt4).const_mul _).add ((hMs4.add hβs4).const_mul _)).add hI2).const_mul _
      have hβs_bd : ∫ ω, (shigaWalkBeta b M_h n k s ω) ^ 4 ∂shigaCoinMeasure ≤ C_β4 := by
        have h1 := shigaWalkBeta_moment_bound b M_h n k s (p := 2) (by omega)
        have hle_st : ((s : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [NNReal.coe_le_coe.2 hst]) 2
        have hr0 : 0 ≤ rademacherBdgConst 2 := by
          have h0 := shigaWalkBeta_moment_bound b M_h 0 k 0 (p := 2) (by omega)
          have hnn : 0 ≤ ∫ ω, (shigaWalkBeta b M_h 0 k 0 ω) ^ 4 ∂shigaCoinMeasure :=
            integral_nonneg fun ω ↦ by positivity
          simpa using hnn.trans h0
        exact h1.trans (mul_le_mul_of_nonneg_left hle_st hr0)
      have hβt_bd : ∫ ω, (shigaWalkBeta b M_h n k t ω) ^ 4 ∂shigaCoinMeasure ≤ C_β4 := by
        simpa [C_β4] using shigaWalkBeta_moment_bound b M_h n k t (p := 2) (by omega)
      calc ∫ ω, (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) ^ 2
              ∂shigaCoinMeasure
          ≤ ∫ ω, (3 * ‖G‖ ^ 2) *
              ((1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                  (shigaWalkBeta b M_h n k t ω) ^ 4) +
               (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
                  (shigaWalkBeta b M_h n k s ω) ^ 4) +
               (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2)
              ∂shigaCoinMeasure := by
            refine integral_mono hg2 hdom_int fun ω ↦ ?_
            rw [hg_canon, mul_pow]
            have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd n ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
              have h1 := G.norm_coe_le_norm (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd n ω))
              rw [Real.norm_eq_abs] at h1
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            set a1 : ℝ := shigaCanMart γ u₀ b h M_h n φ t ω
            set b1 : ℝ := shigaWalkBeta b M_h n k t ω
            set a2 : ℝ := shigaCanMart γ u₀ b h M_h n φ s ω
            set b2 : ℝ := shigaWalkBeta b M_h n k s ω
            set c3 : ℝ := ∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume
            have h3sq : (a1 * b1 - a2 * b2 - c3) ^ 2 ≤
                3 * ((a1 * b1) ^ 2 + (a2 * b2) ^ 2 + c3 ^ 2) := by
              nlinarith [sq_nonneg (a1 * b1 + a2 * b2), sq_nonneg (a1 * b1 + c3),
                sq_nonneg (a2 * b2 - c3)]
            have hab1 : (a1 * b1) ^ 2 ≤ (1 / 2 : ℝ) * (a1 ^ 4 + b1 ^ 4) := by
              nlinarith [sq_nonneg (a1 ^ 2 - b1 ^ 2)]
            have hab2 : (a2 * b2) ^ 2 ≤ (1 / 2 : ℝ) * (a2 ^ 4 + b2 ^ 4) := by
              nlinarith [sq_nonneg (a2 ^ 2 - b2 ^ 2)]
            have hinner : (a1 * b1 - a2 * b2 - c3) ^ 2 ≤
                3 * ((1 / 2 : ℝ) * (a1 ^ 4 + b1 ^ 4) + (1 / 2 : ℝ) * (a2 ^ 4 + b2 ^ 4) +
                  c3 ^ 2) := by linarith
            calc (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω))) ^ 2 *
                    (a1 * b1 - a2 * b2 - c3) ^ 2
                ≤ ‖G‖ ^ 2 * (a1 * b1 - a2 * b2 - c3) ^ 2 :=
                  mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)
              _ ≤ ‖G‖ ^ 2 * (3 * ((1 / 2 : ℝ) * (a1 ^ 4 + b1 ^ 4) +
                    (1 / 2 : ℝ) * (a2 ^ 4 + b2 ^ 4) + c3 ^ 2)) :=
                  mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
              _ = _ := by ring
        _ = (3 * ‖G‖ ^ 2) *
              ((1 / 2 : ℝ) * (∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 ∂shigaCoinMeasure +
                  ∫ ω, (shigaWalkBeta b M_h n k t ω) ^ 4 ∂shigaCoinMeasure) +
               (1 / 2 : ℝ) * (∫ ω, (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 ∂shigaCoinMeasure +
                  ∫ ω, (shigaWalkBeta b M_h n k s ω) ^ 4 ∂shigaCoinMeasure) +
               ∫ ω, (∫ r in Set.Ioc s t, shigaCanModeB γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2
                  ∂shigaCoinMeasure) := by
            have h12 : Integrable (fun ω ↦ (1 / 2 : ℝ) *
                ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                  (shigaWalkBeta b M_h n k t ω) ^ 4)) shigaCoinMeasure :=
              (hMt4.add hβt4).const_mul _
            have h34 : Integrable (fun ω ↦ (1 / 2 : ℝ) *
                ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
                  (shigaWalkBeta b M_h n k s ω) ^ 4)) shigaCoinMeasure :=
              (hMs4.add hβs4).const_mul _
            have h1234 : Integrable (fun ω ↦
                (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                  (shigaWalkBeta b M_h n k t ω) ^ 4) +
                (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
                  (shigaWalkBeta b M_h n k s ω) ^ 4)) shigaCoinMeasure :=
              h12.add h34
            rw [integral_const_mul, integral_add h1234 hI2, integral_add h12 h34,
              integral_const_mul, integral_const_mul,
              integral_add hMt4 hβt4, integral_add hMs4 hβs4]
        _ ≤ C_tot := by
            dsimp only [C_tot]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmt_bd : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 ∂shigaCoinMeasure ≤
                C_M4 := by simpa using hCM4 n t htT
            have hms_bd : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 ∂shigaCoinMeasure ≤
                C_M4 := by simpa using hCM4 n s hsT
            linarith [(hmodeB_int n).2]
  have hzero : ∫ z, g z ∂(P : Measure ShigaPathSpace) = 0 := tendsto_nhds_unique hlim_P hlim_zero
  have hint_X : Integrable (fun z ↦ G (proj z) *
      (shigaLimMart u₀ φ t z * shigaLimBeta k t z -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume))
      (P : Measure ShigaPathSpace) :=
    hXt_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hint_Y : Integrable (fun z ↦ G (proj z) * Y_box z) (P : Measure ShigaPathSpace) :=
    hY_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hgae : g =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ G (proj z) * (shigaLimMart u₀ φ t z * shigaLimBeta k t z -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume) -
        G (proj z) * Y_box z := by
    filter_upwards [hgood] with z hz
    dsimp only [g, Y_box]
    rw [shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR htT hz]
    have hsplit : ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi1 γ u₀ b φ r z k ∂nnvolume =
        (∫ r in Set.Ioc (0 : ℝ≥0) s, shigaBoxModeB γ T R u₀ b φ k r z ∂nnvolume) +
        (∫ r in Set.Ioc s t, shigaBoxModeB γ T R u₀ b φ k r z ∂nnvolume) := by
      have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
        (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
      have hcont_k := continuous_shigaLimPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
        b hφ.continuous hsupp k hz
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hcont_k.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self)
        ((hcont_k.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self)]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        exact (shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp hφR
          ((NNReal.coe_le_coe.2 hr.2).trans hsT) k hz).symm
      · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        exact (shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp hφR
          ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz).symm
    rw [hsplit]
    ring
  rw [integral_congr_ae hgae, integral_sub hint_X hint_Y] at hzero
  linarith

/-- **Limit cross-variation against `shigaLimW k`**:
`shigaLimMart u₀ φ t * shigaLimW k t - ∫_{Ioc 0 t} shigaLimPhi2 ... k` is a
`shigaFiltration`-martingale under `P`. -/
theorem condExp_shigaLimMart_mul_w
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
        (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) (φ_sub j), inferInstance⟩)
      atTop (𝓝 P))
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (k : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    (P : Measure ShigaPathSpace)[fun z ↦
        shigaLimMart u₀ φ t z * shigaLimW k t z -
          ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂nnvolume |
        shigaFiltration s] =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ shigaLimMart u₀ φ s z * shigaLimW k s z -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaLimPhi2 u₀ h φ r z k ∂nnvolume := by
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  have htT : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := le_shigaSliceT_add_one t
  have hsT : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hst).trans htT
  have hMt_l2 := memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp))
    hsupp t (p := 2) (by norm_num)
  have hMs_l2 := memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp))
    hsupp s (p := 2) (by norm_num)
  have hwt_l2 : MemLp (shigaLimW k t) 2 (P : Measure ShigaPathSpace) := by
    simpa using memLp_shigaLimW_even hu₀_cont hu₀_nn b hh_meas hh_bdd hweak k t (p := 1) le_rfl
  have hws_l2 : MemLp (shigaLimW k s) 2 (P : Measure ShigaPathSpace) := by
    simpa using memLp_shigaLimW_even hu₀_cont hu₀_nn b hh_meas hh_bdd hweak k s (p := 1) le_rfl
  have hXt_int : Integrable (fun z ↦
      shigaLimMart u₀ φ t z * shigaLimW k t z -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂nnvolume)
      (P : Measure ShigaPathSpace) :=
    (hMt_l2.integrable_mul hwt_l2).sub
      ((memLp_setIntegral_shigaLimPhi2 hu₀_cont hu₀_nn hu₀_tem hh_meas hh_summ hh_sum
        hgood hbox_mom hφ.continuous hsupp k t (p := 2) (by norm_num)).integrable one_le_two)
  have hXs_int : Integrable (fun z ↦
      shigaLimMart u₀ φ s z * shigaLimW k s z -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaLimPhi2 u₀ h φ r z k ∂nnvolume)
      (P : Measure ShigaPathSpace) :=
    (hMs_l2.integrable_mul hws_l2).sub
      ((memLp_setIntegral_shigaLimPhi2 hu₀_cont hu₀_nn hu₀_tem hh_meas hh_summ hh_sum
        hgood hbox_mom hφ.continuous hsupp k s (p := 2) (by norm_num)).integrable one_le_two)
  let Y_box : ShigaPathSpace → ℝ := fun z ↦
    shigaBoxMart T R u₀ φ s z * shigaLimW k s z -
      ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaBoxModeH T R u₀ h φ k r z ∂nnvolume
  have hY_ae : Y_box =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ shigaLimMart u₀ φ s z * shigaLimW k s z -
        ∫ r in Set.Ioc (0 : ℝ≥0) s, shigaLimPhi2 u₀ h φ r z k ∂nnvolume := by
    filter_upwards [hgood] with z hz
    dsimp only [Y_box]
    rw [shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR hsT hz]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous hsupp hφR
      ((NNReal.coe_le_coe.2 hr.2).trans hsT) k hz
  have hY_int : Integrable Y_box (P : Measure ShigaPathSpace) := hXs_int.congr hY_ae.symm
  have hY_sm : StronglyMeasurable[shigaFiltration s] Y_box :=
    ((stronglyMeasurable_shigaBoxMart hu₀_cont hu₀_tem hφ hsupp hsT).mul
      (measurable_shigaPastEval_filtration (ShigaPastCoord.w k s le_rfl)
        ).stronglyMeasurable).sub
      (stronglyMeasurable_setIntegral_Ioc_of_continuous_time
        (fun z ↦ continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R zero_lt_one
          (integrable_env_mul_test hh_meas hh_bdd hφ.continuous hsupp k) z)
        (fun r hr ↦ stronglyMeasurable_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd
          hφ.continuous hsupp k ((NNReal.coe_le_coe.2 hr).trans hsT)))
  obtain ⟨C_M4, hCM40, hCM4⟩ := shigaCanMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp (T + 1) (p := 2) (by omega)
  obtain ⟨C_H, hCH0, hCH⟩ := shigaCanModeH_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ.continuous hsupp (T + 1)
  refine (shiga_condExp_eq_of_forall_cylinder hXt_int hY_int hY_sm fun m cs G ↦ ?_).trans hY_ae
  let proj : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
  let g : ShigaPathSpace → ℝ := fun z ↦
    G (proj z) *
      (shigaBoxMart T R u₀ φ t z * shigaLimW k t z -
        shigaBoxMart T R u₀ φ s z * shigaLimW k s z -
        ∫ r in Set.Ioc s t, shigaBoxModeH T R u₀ h φ k r z ∂nnvolume)
  have hg_cont : Continuous g :=
    (G.continuous.comp hproj_cont).mul
      ((((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp t).mul
          (continuous_shigaLimW_eval k t)).sub
        ((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp s).mul
          (continuous_shigaLimW_eval k s))).sub
        (continuous_setIntegral_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
          hφ.continuous hsupp k s t))
  have hg_canon : ∀ n ω,
      g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
        G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkW b M_h n k t ω -
           shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkW b M_h n k s ω -
           ∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) := fun n ω ↦ by
    dsimp only [g]
    rw [shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR htT n ω,
      shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR hsT n ω,
      shigaLimW_canonMap, shigaLimW_canonMap]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact shigaBoxModeH_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
      hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω
  have hlim_zero : Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop (𝓝 0) := by
    have hfull := tendsto_integral_mul_shigaCanMart_mul_walkW_sub hγ₁ hγ₂ hu₀_cont hu₀_nn
      hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp hst k
      (F := fun n ω ↦ G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)))
      (CF := ‖G‖)
      (fun n ↦ factorsThroughSet_cylinder_canonMap hu₀_cont hu₀_nn b hh_meas hh_bdd n cs G)
      (fun n ω ↦ by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
    simpa only [Function.comp_def, ← hg_canon] using hfull.comp hφ_mono.tendsto_atTop
  set C_w4 : ℝ := rademacherBdgConst 2 * ((t : ℝ) + 1) ^ 2
  have hCw4_nn : 0 ≤ C_w4 := by
    have h0 := shigaWalkW_moment_bound b M_h 0 k t (p := 2) (by omega)
    have hnn : 0 ≤ ∫ ω, (shigaWalkW b M_h 0 k t ω) ^ (2 * 2) ∂shigaCoinMeasure :=
      integral_nonneg fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact hnn.trans h0
  set C_tot : ℝ := 3 * ‖G‖ ^ 2 * ((C_M4 + C_w4) + (t : ℝ) ^ 2 * (1 + C_H))
  have hmodeH_L2 : ∀ (n : ℕ) (r : ℝ≥0), (r : ℝ) ≤ ((T + 1 : ℕ) : ℝ) →
      ∫ ω, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂shigaCoinMeasure ≤ 1 + C_H := by
    intro n r hr
    set rr : ℕ := ((T + 1) * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
    obtain ⟨Ψ, hΨ⟩ :=
      shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1)
    have hint2 : Integrable (fun ω ↦ (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2)
        shigaCoinMeasure := by
      have heq : (fun ω ↦ (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2) = fun ω ↦
          (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) rr ω) r x * h k x * φ x) ^ 2 := by
        ext ω; rw [shigaCanModeH_def]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ r hr ω x])
      rw [heq]
      exact integrable_comp_shigaCoinPrefix (n + 1) rr
        (fun v ↦ (∫ x : ℝ, Ψ v r x * h k x * φ x) ^ 2)
    have hint4 : Integrable (fun ω ↦ (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 4)
        shigaCoinMeasure := by
      have heq : (fun ω ↦ (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 4) = fun ω ↦
          (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) rr ω) r x * h k x * φ x) ^ 4 := by
        ext ω; rw [shigaCanModeH_def]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hΨ r hr ω x])
      rw [heq]
      exact integrable_comp_shigaCoinPrefix (n + 1) rr
        (fun v ↦ (∫ x : ℝ, Ψ v r x * h k x * φ x) ^ 4)
    calc ∫ ω, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂shigaCoinMeasure
        ≤ ∫ ω, (1 + (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 4) ∂shigaCoinMeasure :=
          integral_mono hint2 ((integrable_const _).add hint4) fun ω ↦ by
            nlinarith [sq_nonneg ((shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 - 1)]
      _ = 1 + ∫ ω, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 4 ∂shigaCoinMeasure := by
          rw [integral_add (integrable_const _) hint4, integral_const]
          simp [Measure.real]
      _ ≤ 1 + C_H := add_le_add le_rfl (hCH n k r hr)
  have hmodeH_int : ∀ n : ℕ,
      (∃ B : ℝ, ∀ ω, |∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume| ≤ B) ∧
      ∫ ω, (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2
        ∂shigaCoinMeasure ≤ (t : ℝ) ^ 2 * (1 + C_H) := fun n ↦
    shigaCan_setIntegral_bdd_and_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1) hst htT
      (by positivity)
      (fun r _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeH_def, shigaCanModeH_def]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hU x]))
      (fun ω ↦ continuous_shigaCanModeH hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
        hφ.continuous hsupp n k ω)
      (hmodeH_L2 n)
  have hlim_P : Tendsto (fun j ↦ ∫ ω, g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, g z ∂(P : Measure ShigaPathSpace))) := by
    refine (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hg_cont (C := C_tot) (by positivity) (fun j ↦ ?_) (fun j ↦ ?_)).2
    · obtain ⟨_, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ t
      obtain ⟨_, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ s
      obtain ⟨Bi, hBi⟩ := (hmodeH_int (φ_sub j)).1
      set Wbt : ℝ := √(shigaStepSize b M_h (φ_sub j)) *
        ((⌊(shigaStepsPerUnit b M_h (φ_sub j) : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1)
      set Wbs : ℝ := √(shigaStepSize b M_h (φ_sub j)) *
        ((⌊(shigaStepsPerUnit b M_h (φ_sub j) : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1)
      refine shiga_integrable_sq_of_bdd
        (hg_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
        (C := ‖G‖ * (Bt * Wbt + Bs * Wbs + Bi)) fun ω ↦ ?_
      rw [hg_canon, abs_mul]
      refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
        (abs_nonneg _) (norm_nonneg _)
      have h1 : |shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω *
          shigaWalkW b M_h (φ_sub j) k t ω| ≤ Bt * Wbt := by
        rw [abs_mul]
        exact mul_le_mul (hBt ω) (abs_shigaWalkW_le b M_h (φ_sub j) k t ω)
          (abs_nonneg _) ((abs_nonneg _).trans (hBt ω))
      have h2 : |shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω *
          shigaWalkW b M_h (φ_sub j) k s ω| ≤ Bs * Wbs := by
        rw [abs_mul]
        exact mul_le_mul (hBs ω) (abs_shigaWalkW_le b M_h (φ_sub j) k s ω)
          (abs_nonneg _) ((abs_nonneg _).trans (hBs ω))
      have h3 := abs_sub (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω *
        shigaWalkW b M_h (φ_sub j) k t ω -
        shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω *
        shigaWalkW b M_h (φ_sub j) k s ω)
        (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h (φ_sub j) φ k r ω ∂nnvolume)
      have h4 := abs_sub (shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω *
        shigaWalkW b M_h (φ_sub j) k t ω)
        (shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω *
        shigaWalkW b M_h (φ_sub j) k s ω)
      linarith [hBi ω]
    · set n : ℕ := φ_sub j
      obtain ⟨hmCt, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n φ t
      obtain ⟨hmCs, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n φ s
      obtain ⟨Bi, hBi⟩ := (hmodeH_int n).1
      set Wbt : ℝ := √(shigaStepSize b M_h n) *
        ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1)
      set Wbs : ℝ := √(shigaStepSize b M_h n) *
        ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1)
      have hMt4 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (hmCt.pow_const 4) (C := Bt ^ 4) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBt ω) 4
      have hMs4 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (hmCs.pow_const 4) (C := Bs ^ 4) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs ω) 4
      have hwt4 : Integrable (fun ω ↦ (shigaWalkW b M_h n k t ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas ((measurable_shigaWalkW b M_h n k t).pow_const 4)
          (C := Wbt ^ 4) fun ω ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_shigaWalkW_le b M_h n k t ω) 4
      have hws4 : Integrable (fun ω ↦ (shigaWalkW b M_h n k s ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas ((measurable_shigaWalkW b M_h n k s).pow_const 4)
          (C := Wbs ^ 4) fun ω ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_shigaWalkW_le b M_h n k s ω) 4
      have hI_meas : Measurable (fun ω ↦
          ∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) := by
        have hrew : (fun ω ↦
            ∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) =
            (fun z ↦ ∫ r in Set.Ioc s t, shigaBoxModeH T R u₀ h φ k r z ∂nnvolume) ∘
              shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
          ext ω; dsimp only [Function.comp_def]
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          exact (shigaBoxModeH_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
            hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω).symm
        rw [hrew]
        exact (continuous_setIntegral_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
          hφ.continuous hsupp k s t).measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
      have hI2 : Integrable (fun ω ↦
          (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2)
          shigaCoinMeasure := shiga_integrable_sq_of_bdd hI_meas hBi
      have hg2 : Integrable (fun ω ↦ (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd n ω)) ^ 2) shigaCoinMeasure := by
        refine shiga_integrable_sq_of_bdd
          (hg_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
          (C := ‖G‖ * (Bt * Wbt + Bs * Wbs + Bi)) fun ω ↦ ?_
        rw [hg_canon, abs_mul]
        refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
          (abs_nonneg _) (norm_nonneg _)
        have h1 : |shigaCanMart γ u₀ b h M_h n φ t ω *
            shigaWalkW b M_h n k t ω| ≤ Bt * Wbt := by
          rw [abs_mul]
          exact mul_le_mul (hBt ω) (abs_shigaWalkW_le b M_h n k t ω)
            (abs_nonneg _) ((abs_nonneg _).trans (hBt ω))
        have h2 : |shigaCanMart γ u₀ b h M_h n φ s ω *
            shigaWalkW b M_h n k s ω| ≤ Bs * Wbs := by
          rw [abs_mul]
          exact mul_le_mul (hBs ω) (abs_shigaWalkW_le b M_h n k s ω)
            (abs_nonneg _) ((abs_nonneg _).trans (hBs ω))
        have h3 := abs_sub (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkW b M_h n k t ω -
          shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkW b M_h n k s ω)
          (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume)
        have h4 := abs_sub (shigaCanMart γ u₀ b h M_h n φ t ω * shigaWalkW b M_h n k t ω)
          (shigaCanMart γ u₀ b h M_h n φ s ω * shigaWalkW b M_h n k s ω)
        linarith [hBi ω]
      have hdom_int : Integrable (fun ω ↦ (3 * ‖G‖ ^ 2) *
          ((1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
              (shigaWalkW b M_h n k t ω) ^ 4) +
           (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
              (shigaWalkW b M_h n k s ω) ^ 4) +
           (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2))
          shigaCoinMeasure :=
        ((((hMt4.add hwt4).const_mul _).add ((hMs4.add hws4).const_mul _)).add hI2).const_mul _
      have hws_bd : ∫ ω, (shigaWalkW b M_h n k s ω) ^ 4 ∂shigaCoinMeasure ≤ C_w4 := by
        have h1 := shigaWalkW_moment_bound b M_h n k s (p := 2) (by omega)
        have hle_st : ((s : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [NNReal.coe_le_coe.2 hst]) 2
        have hr0 : 0 ≤ rademacherBdgConst 2 := by
          have h0 := shigaWalkW_moment_bound b M_h 0 k 0 (p := 2) (by omega)
          have hnn : 0 ≤ ∫ ω, (shigaWalkW b M_h 0 k 0 ω) ^ 4 ∂shigaCoinMeasure :=
            integral_nonneg fun ω ↦ by positivity
          simpa using hnn.trans h0
        exact h1.trans (mul_le_mul_of_nonneg_left hle_st hr0)
      have hwt_bd : ∫ ω, (shigaWalkW b M_h n k t ω) ^ 4 ∂shigaCoinMeasure ≤ C_w4 := by
        simpa [C_w4] using shigaWalkW_moment_bound b M_h n k t (p := 2) (by omega)
      calc ∫ ω, (g (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) ^ 2
              ∂shigaCoinMeasure
          ≤ ∫ ω, (3 * ‖G‖ ^ 2) *
              ((1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                  (shigaWalkW b M_h n k t ω) ^ 4) +
               (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
                  (shigaWalkW b M_h n k s ω) ^ 4) +
               (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2)
              ∂shigaCoinMeasure := by
            refine integral_mono hg2 hdom_int fun ω ↦ ?_
            rw [hg_canon, mul_pow]
            have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd n ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
              have h1 := G.norm_coe_le_norm (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd n ω))
              rw [Real.norm_eq_abs] at h1
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            set a1 : ℝ := shigaCanMart γ u₀ b h M_h n φ t ω
            set b1 : ℝ := shigaWalkW b M_h n k t ω
            set a2 : ℝ := shigaCanMart γ u₀ b h M_h n φ s ω
            set b2 : ℝ := shigaWalkW b M_h n k s ω
            set c3 : ℝ := ∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume
            have h3sq : (a1 * b1 - a2 * b2 - c3) ^ 2 ≤
                3 * ((a1 * b1) ^ 2 + (a2 * b2) ^ 2 + c3 ^ 2) := by
              nlinarith [sq_nonneg (a1 * b1 + a2 * b2), sq_nonneg (a1 * b1 + c3),
                sq_nonneg (a2 * b2 - c3)]
            have hab1 : (a1 * b1) ^ 2 ≤ (1 / 2 : ℝ) * (a1 ^ 4 + b1 ^ 4) := by
              nlinarith [sq_nonneg (a1 ^ 2 - b1 ^ 2)]
            have hab2 : (a2 * b2) ^ 2 ≤ (1 / 2 : ℝ) * (a2 ^ 4 + b2 ^ 4) := by
              nlinarith [sq_nonneg (a2 ^ 2 - b2 ^ 2)]
            have hinner : (a1 * b1 - a2 * b2 - c3) ^ 2 ≤
                3 * ((1 / 2 : ℝ) * (a1 ^ 4 + b1 ^ 4) + (1 / 2 : ℝ) * (a2 ^ 4 + b2 ^ 4) +
                  c3 ^ 2) := by linarith
            calc (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω))) ^ 2 *
                    (a1 * b1 - a2 * b2 - c3) ^ 2
                ≤ ‖G‖ ^ 2 * (a1 * b1 - a2 * b2 - c3) ^ 2 :=
                  mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)
              _ ≤ ‖G‖ ^ 2 * (3 * ((1 / 2 : ℝ) * (a1 ^ 4 + b1 ^ 4) +
                    (1 / 2 : ℝ) * (a2 ^ 4 + b2 ^ 4) + c3 ^ 2)) :=
                  mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
              _ = _ := by ring
        _ = (3 * ‖G‖ ^ 2) *
              ((1 / 2 : ℝ) * (∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 ∂shigaCoinMeasure +
                  ∫ ω, (shigaWalkW b M_h n k t ω) ^ 4 ∂shigaCoinMeasure) +
               (1 / 2 : ℝ) * (∫ ω, (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 ∂shigaCoinMeasure +
                  ∫ ω, (shigaWalkW b M_h n k s ω) ^ 4 ∂shigaCoinMeasure) +
               ∫ ω, (∫ r in Set.Ioc s t, shigaCanModeH γ u₀ b h M_h n φ k r ω ∂nnvolume) ^ 2
                  ∂shigaCoinMeasure) := by
            have h12 : Integrable (fun ω ↦ (1 / 2 : ℝ) *
                ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                  (shigaWalkW b M_h n k t ω) ^ 4)) shigaCoinMeasure :=
              (hMt4.add hwt4).const_mul _
            have h34 : Integrable (fun ω ↦ (1 / 2 : ℝ) *
                ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
                  (shigaWalkW b M_h n k s ω) ^ 4)) shigaCoinMeasure :=
              (hMs4.add hws4).const_mul _
            have h1234 : Integrable (fun ω ↦
                (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                  (shigaWalkW b M_h n k t ω) ^ 4) +
                (1 / 2 : ℝ) * ((shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 +
                  (shigaWalkW b M_h n k s ω) ^ 4)) shigaCoinMeasure :=
              h12.add h34
            rw [integral_const_mul, integral_add h1234 hI2, integral_add h12 h34,
              integral_const_mul, integral_const_mul,
              integral_add hMt4 hwt4, integral_add hMs4 hws4]
        _ ≤ C_tot := by
            dsimp only [C_tot]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmt_bd : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 ∂shigaCoinMeasure ≤
                C_M4 := by simpa using hCM4 n t htT
            have hms_bd : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 ∂shigaCoinMeasure ≤
                C_M4 := by simpa using hCM4 n s hsT
            linarith [(hmodeH_int n).2]
  have hzero : ∫ z, g z ∂(P : Measure ShigaPathSpace) = 0 := tendsto_nhds_unique hlim_P hlim_zero
  have hint_X : Integrable (fun z ↦ G (proj z) *
      (shigaLimMart u₀ φ t z * shigaLimW k t z -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂nnvolume))
      (P : Measure ShigaPathSpace) :=
    hXt_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hint_Y : Integrable (fun z ↦ G (proj z) * Y_box z) (P : Measure ShigaPathSpace) :=
    hY_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hgae : g =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ G (proj z) * (shigaLimMart u₀ φ t z * shigaLimW k t z -
        ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂nnvolume) -
        G (proj z) * Y_box z := by
    filter_upwards [hgood] with z hz
    dsimp only [g, Y_box]
    rw [shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR htT hz]
    have hsplit : ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimPhi2 u₀ h φ r z k ∂nnvolume =
        (∫ r in Set.Ioc (0 : ℝ≥0) s, shigaBoxModeH T R u₀ h φ k r z ∂nnvolume) +
        (∫ r in Set.Ioc s t, shigaBoxModeH T R u₀ h φ k r z ∂nnvolume) := by
      have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
        (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
      have hcont_k := continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem
        hh_meas hh_bdd hφ.continuous hsupp k hz
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hcont_k.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self)
        ((hcont_k.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self)]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        exact (shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous
          hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans hsT) k hz).symm
      · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        exact (shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous
          hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz).symm
    rw [hsplit]
    ring
  rw [integral_congr_ae hgae, integral_sub hint_X hint_Y] at hzero
  linarith

end LimitCrossVariation

end ProbabilityTheory.Shiga
