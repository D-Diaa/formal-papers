module

public import PaperLib.Analysis.FunctionSpace.NetSpace.Interpolation

import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quasi-Banach Reiteration and Power-Weighted Hardy Inequalities on `(0, ∞)`

This module establishes the continuous power-weighted Hardy inequalities on `((0, ∞), dt / t)`
for $L^q$-quasi-norms ($0 < q \le \infty$) and the Peetre–Holmstedt reiteration embedding
$$((N_0, N_1)_{\theta_0, q_0}, (N_0, N_1)_{\theta_1, q_1})_{\theta, q}
  \hookrightarrow (N_0, N_1)_{\eta, q}$$
for extended quasi-norms $N_0, N_1 \colon E \to [0, \infty]$ across all exponents
$0 < \theta_0 < \theta_1 < 1$, $0 < \theta < 1$ ($\eta = (1 - \theta)\theta_0 + \theta\theta_1$),
and $0 < q_0, q_1, q \le \infty$.

## Main definitions

- `PaperLib.MeasureTheory.netReiterateConst`

## Main results

- `PaperLib.MeasureTheory.setLIntegral_Ioc_rpow_multHaar`,
  `PaperLib.MeasureTheory.setLIntegral_Ici_rpow_neg_multHaar`: explicit power-law integrals on
  `(0, γ]` and `[γ, ∞)` against `TauCeti.multHaar` (`dt / t`).
- `PaperLib.MeasureTheory.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_rpow_le`,
  `PaperLib.MeasureTheory.eLpNorm_rpow_mul_setLIntegral_Ici_rpow_le`: $L^q(dt / t)$ Hardy
  inequalities for $\sigma$-power integrals ($0 < q \le \infty$, $2\sigma \le q$).
- `PaperLib.MeasureTheory.eRealInterpNorm_reiterate_le`: quasi-Banach reiteration embedding for
  `PaperLib.MeasureTheory.eRealInterpNorm`.

## References

- T. Holmstedt, *Interpolation of quasi-normed spaces*, Math. Scand. 26 (1970), 177–199,
  DOI: `10.7146/math.scand.a-10976`.
- J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, Berlin, 1976.
- C. Bennett and R. Sharpley, *Interpolation of Operators*, Elsevier, 1988,
  DOI: `10.1016/s0079-8169(08)x6053-2`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

public section

/-! ### 1. Power-Law Integrals and `L^q(dt / t)` Hardy Inequalities -/

section HardyInequalities

private theorem rpow_add_le_const (a b : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (a + b) ^ r ≤ ENNReal.ofReal ((2 : ℝ) ^ max (r - 1) 0) * (a ^ r + b ^ r) := by
  rcases le_total r 1 with hr1 | hr1
  · have hmax : max (r - 1) 0 = 0 := max_eq_right (sub_nonpos.2 hr1)
    rw [hmax, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.rpow_add_le_add_rpow a b hr.le hr1
  · have hmax : max (r - 1) 0 = r - 1 := max_eq_left (sub_nonneg.2 hr1)
    have h2 : ENNReal.ofReal ((2 : ℝ) ^ (r - 1)) = (2 : ℝ≥0∞) ^ (r - 1) := by
      rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two]
      norm_num
    rw [hmax, h2]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow a b hr1

private theorem eLpNorm_ennreal_const_mul' {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (q : ℝ≥0∞) :
    eLpNorm (fun t ↦ c * f t) q μ = c * eLpNorm f q μ := by
  have hmul : AEStronglyMeasurable (fun t ↦ c * f t) μ :=
    (hf.aemeasurable.const_mul c).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero hmul, eLpNorm_exponent_zero hf, mul_zero]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hmul, eLpNorm_exponent_top hf, eLpNormEssSup, eLpNormEssSup]
    simp only [eNorm_eq_self]
    exact ENNReal.essSup_const_mul
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmul,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf]
    simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [lintegral_const_mul'' _ (hf.aemeasurable.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

private theorem eLpNorm_rpow_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : AEStronglyMeasurable F μ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {σ : ℝ} (hσ : 0 < σ) :
    eLpNorm F q μ =
      (eLpNorm (fun t ↦ F t ^ σ) (ENNReal.ofReal (q.toReal / σ)) μ) ^ (1 / σ) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hr_pos : 0 < q.toReal / σ := div_pos hq_pos hσ
  have hr0 : ENNReal.ofReal (q.toReal / σ) ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
  have hr_top : ENNReal.ofReal (q.toReal / σ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hr_eq : (ENNReal.ofReal (q.toReal / σ)).toReal = q.toReal / σ :=
    ENNReal.toReal_ofReal hr_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
      (hF.aemeasurable.pow_const σ).aestronglyMeasurable, hr_eq]
  simp only [eNorm_eq_self, ← ENNReal.rpow_mul]
  congr 2
  · rw [mul_div_cancel₀ _ hσ.ne']
  · field_simp [hq_pos.ne', hσ.ne']

private theorem measurable_setLIntegral_Ioc (f : ℝ → ℝ≥0∞) (μ : Measure ℝ) :
    Measurable fun γ : ℝ ↦ ∫⁻ s in Ioc (0 : ℝ) γ, f s ∂μ :=
  Monotone.measurable fun _ _ h ↦ lintegral_mono_set (Ioc_subset_Ioc_right h)

private theorem measurable_setLIntegral_Ici (f : ℝ → ℝ≥0∞) (μ : Measure ℝ) :
    Measurable fun γ : ℝ ↦ ∫⁻ s in Ici γ, f s ∂μ :=
  Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ici_subset_Ici.2 h)

private theorem lintegral_multHaar_eq_Ioc_add_Ioi {G : ℝ → ℝ≥0∞} (γ : ℝ) :
    ∫⁻ s, G s ∂TauCeti.multHaar =
      ∫⁻ s in Ioc (0 : ℝ) γ, G s ∂TauCeti.multHaar +
        ∫⁻ s in Ioi γ, G s ∂TauCeti.multHaar := by
  rw [← lintegral_add_compl G measurableSet_Ioc]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioc.compl, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with s hs
  by_cases hsγ : s ≤ γ
  · have hnot1 : s ∉ (Ioc (0 : ℝ) γ)ᶜ := notMem_compl_iff.2 ⟨hs, hsγ⟩
    have hnot2 : s ∉ Ioi γ := hsγ.not_gt
    simp [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
  · have hmem1 : s ∈ (Ioc (0 : ℝ) γ)ᶜ := fun h ↦ hsγ h.2
    have hmem2 : s ∈ Ioi γ := lt_of_not_ge hsγ
    simp [indicator_of_mem hmem1, indicator_of_mem hmem2]

private theorem setLIntegral_Ioc_one_rpow_multHaar {β : ℝ} (hβ : 0 < β) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ β) ∂TauCeti.multHaar = ENNReal.ofReal β⁻¹ := by
  have hm : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ β) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ioc, ← TauCeti.map_volume_exp,
    lintegral_map (hm.indicator measurableSet_Ioc) Real.measurable_exp,
    ← TauCeti.lintegral_Iic_ofReal_exp_mul hβ, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ≤ 0 <;> simp [hu, Real.exp_pos u, ← Real.exp_mul, mul_comm]

/-- Explicit power-law integral `∫_{(0, γ]} s ^ β dt / t = β⁻¹ γ ^ β` for `β > 0, γ > 0`. -/
theorem setLIntegral_Ioc_rpow_multHaar {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ s in Ioc (0 : ℝ) γ, ENNReal.ofReal (s ^ β) ∂TauCeti.multHaar =
      ENNReal.ofReal (β⁻¹ * γ ^ β) := by
  have hm : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ β) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ioc, ← TauCeti.map_multHaar_mul_left hγ,
    lintegral_map (hm.indicator measurableSet_Ioc) (measurable_const_mul γ)]
  have hcongr :
      (fun u : ℝ ↦ (Ioc (0 : ℝ) γ).indicator (fun s ↦ ENNReal.ofReal (s ^ β)) (γ * u))
        =ᵐ[TauCeti.multHaar]
      fun u : ℝ ↦ ENNReal.ofReal (γ ^ β) *
        (Ioc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (s ^ β)) u := by
    filter_upwards [TauCeti.ae_pos_multHaar] with u hu
    by_cases hu1 : u ≤ 1
    · have hmem1 : γ * u ∈ Ioc (0 : ℝ) γ := ⟨mul_pos hγ hu, mul_le_of_le_one_right hγ.le hu1⟩
      have hmem2 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
      simp only [indicator_of_mem hmem1, indicator_of_mem hmem2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le β), ← Real.mul_rpow hγ.le hu.le]
    · have hnot1 : γ * u ∉ Ioc (0 : ℝ) γ :=
        fun h ↦ hu1 ((mul_le_mul_iff_right₀ hγ).1 (h.2.trans_eq (mul_one γ).symm))
      have hnot2 : u ∉ Ioc (0 : ℝ) 1 := fun h ↦ hu1 h.2
      simp [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (hm.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, setLIntegral_Ioc_one_rpow_multHaar hβ,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le β), mul_comm (γ ^ β)]

/-- Explicit power-law integral `∫_{[γ, ∞)} s ^ (-β) dt / t = β⁻¹ γ ^ (-β)` for `β > 0, γ > 0`. -/
theorem setLIntegral_Ici_rpow_neg_multHaar {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ s in Ici γ, ENNReal.ofReal (s ^ (-β)) ∂TauCeti.multHaar =
      ENNReal.ofReal (β⁻¹ * γ ^ (-β)) := by
  have hm : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (-β)) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ici, ← TauCeti.map_multHaar_inv,
    lintegral_map (hm.indicator measurableSet_Ici) measurable_inv]
  have hcongr :
      (fun u : ℝ ↦ (Ici γ).indicator (fun s ↦ ENNReal.ofReal (s ^ (-β))) u⁻¹)
        =ᵐ[TauCeti.multHaar]
      (Ioc (0 : ℝ) γ⁻¹).indicator (fun u ↦ ENNReal.ofReal (u ^ β)) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with u hu
    by_cases huγ : u ≤ γ⁻¹
    · have hmem1 : u⁻¹ ∈ Ici γ := (le_inv_comm₀ hγ hu).2 huγ
      have hmem2 : u ∈ Ioc (0 : ℝ) γ⁻¹ := ⟨hu, huγ⟩
      simp only [indicator_of_mem hmem1, indicator_of_mem hmem2, Real.inv_rpow hu.le,
        ← Real.rpow_neg hu.le, neg_neg]
    · have hnot1 : u⁻¹ ∉ Ici γ := fun h ↦ huγ ((le_inv_comm₀ hγ hu).1 h)
      have hnot2 : u ∉ Ioc (0 : ℝ) γ⁻¹ := fun h ↦ huγ h.2
      simp [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
  rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioc,
    setLIntegral_Ioc_rpow_multHaar hβ (inv_pos.2 hγ), Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le]

/-- First continuous Hardy inequality on `((0, ∞), dt / t)` for `σ`-power integrals
(`α > 0`, `σ > 0`, `2 σ ≤ q ≤ ∞`). -/
theorem eLpNorm_rpow_neg_mul_setLIntegral_Ioc_rpow_le {q : ℝ≥0∞} (hq : q ≠ 0)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσq : ENNReal.ofReal (2 * σ) ≤ q)
    {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F TauCeti.multHaar) :
    eLpNorm (fun γ : ℝ ↦ ENNReal.ofReal (γ ^ (-α)) *
        (∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)) q TauCeti.multHaar ≤
      ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) *
        eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α)) * F s) q TauCeti.multHaar := by
  have hmeas_G : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α)) * F s) TauCeti.multHaar :=
    (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α))).aemeasurable.mul hF
  have hmeas_L : AEStronglyMeasurable (fun γ : ℝ ↦ ENNReal.ofReal (γ ^ (-α)) *
      (∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_setLIntegral_Ioc (fun s ↦ F s ^ σ) TauCeti.multHaar).pow_const
        _)).aestronglyMeasurable
  rcases eq_or_ne q ∞ with rfl | hq_top
  · set M := eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α)) * F s) ∞ TauCeti.multHaar
    have hae : ∀ᵐ s ∂TauCeti.multHaar, ENNReal.ofReal (s ^ (-α)) * F s ≤ M := by
      dsimp only [M]
      rw [eLpNorm_exponent_top hmeas_G.aestronglyMeasurable, eLpNormEssSup]
      simpa only [eNorm_eq_self] using ae_le_essSup
    rw [eLpNorm_exponent_top hmeas_L, eLpNormEssSup]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
    have hint_le : ∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar ≤
        M ^ σ * ENNReal.ofReal ((α * σ)⁻¹ * γ ^ (α * σ)) := by
      rw [← setLIntegral_Ioc_rpow_multHaar (mul_pos hα hσ) hγ,
        ← lintegral_const_mul'' _ (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) ?_
      filter_upwards [TauCeti.ae_pos_multHaar, hae] with s hs hsM _
      have hFs : F s ≤ M * ENNReal.ofReal (s ^ α) := by
        have hmul := mul_le_mul_right hsM (ENNReal.ofReal (s ^ α))
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_comm] at hmul
      calc F s ^ σ
          ≤ (M * ENNReal.ofReal (s ^ α)) ^ σ := ENNReal.rpow_le_rpow hFs hσ.le
        _ = M ^ σ * ENNReal.ofReal (s ^ (α * σ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le]
    have hrpow := ENNReal.rpow_le_rpow hint_le (one_div_pos.2 hσ).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hσ.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (mul_pos (inv_pos.2 (mul_pos hα hσ))
        (Real.rpow_pos_of_pos hγ _)),
      Real.mul_rpow (inv_nonneg.2 (mul_pos hα hσ).le) (Real.rpow_nonneg hγ.le _),
      ← Real.rpow_mul hγ.le, mul_assoc α σ (1 / σ), mul_one_div_cancel hσ.ne', mul_one,
      Real.inv_rpow (mul_pos hα hσ).le, ← Real.rpow_neg (mul_pos hα hσ).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hα hσ).le _)] at hrpow
    calc ENNReal.ofReal (γ ^ (-α)) *
          (∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)
        ≤ ENNReal.ofReal (γ ^ (-α)) *
            (M * (ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) * ENNReal.ofReal (γ ^ α))) :=
          mul_le_mul_of_nonneg_left hrpow zero_le
      _ = ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) * M *
            (ENNReal.ofReal (γ ^ (-α)) * ENNReal.ofReal (γ ^ α)) := by ring
      _ = ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) * M := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _), ← Real.rpow_add hγ,
            neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  · have h2σ_le : 2 * σ ≤ q.toReal := by
      have h := ENNReal.toReal_mono hq_top hσq
      rwa [ENNReal.toReal_ofReal (mul_pos two_pos hσ).le] at h
    have hr_ge : 1 ≤ ENNReal.ofReal (q.toReal / σ) :=
      ENNReal.one_le_ofReal.2 ((le_div_iff₀ hσ).2 (by linarith))
    rw [eLpNorm_rpow_eq hmeas_L hq hq_top hσ,
      eLpNorm_rpow_eq hmeas_G.aestronglyMeasurable hq hq_top hσ]
    have hL_congr : (fun γ : ℝ ↦ (ENNReal.ofReal (γ ^ (-α)) *
        (∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)) ^ σ) =ᵐ[TauCeti.multHaar]
        fun γ : ℝ ↦ ENNReal.ofReal (γ ^ (-(α * σ))) *
          ∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar := by
      filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
      rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hγ _), ← Real.rpow_mul hγ.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hσ.ne', ENNReal.rpow_one, neg_mul]
    have hR_congr : (fun s : ℝ ↦ (ENNReal.ofReal (s ^ (-α)) * F s) ^ σ) =ᵐ[TauCeti.multHaar]
        fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(α * σ))) * F s ^ σ := by
      filter_upwards [TauCeti.ae_pos_multHaar] with s hs
      rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le, neg_mul]
    rw [eLpNorm_congr_ae hL_congr, eLpNorm_congr_ae hR_congr]
    have hhardy := TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le hr_ge (mul_pos hα hσ)
      (hF.pow_const σ)
    have hrpow := ENNReal.rpow_le_rpow hhardy (one_div_pos.2 hσ).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (mul_pos hα hσ)),
      Real.inv_rpow (mul_pos hα hσ).le, ← Real.rpow_neg (mul_pos hα hσ).le] at hrpow
    exact hrpow

/-- Second continuous Hardy inequality on `((0, ∞), dt / t)` for `σ`-power integrals
(`α > 0`, `σ > 0`, `2 σ ≤ q ≤ ∞`). -/
theorem eLpNorm_rpow_mul_setLIntegral_Ici_rpow_le {q : ℝ≥0∞} (hq : q ≠ 0)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσq : ENNReal.ofReal (2 * σ) ≤ q)
    {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F TauCeti.multHaar) :
    eLpNorm (fun γ : ℝ ↦ ENNReal.ofReal (γ ^ α) *
        (∫⁻ s in Ici γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)) q TauCeti.multHaar ≤
      ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) *
        eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (s ^ α) * F s) q TauCeti.multHaar := by
  have hmeas_G : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ α) * F s) TauCeti.multHaar :=
    (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ α)).aemeasurable.mul hF
  have hmeas_L : AEStronglyMeasurable (fun γ : ℝ ↦ ENNReal.ofReal (γ ^ α) *
      (∫⁻ s in Ici γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_setLIntegral_Ici (fun s ↦ F s ^ σ) TauCeti.multHaar).pow_const
        _)).aestronglyMeasurable
  rcases eq_or_ne q ∞ with rfl | hq_top
  · set M := eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (s ^ α) * F s) ∞ TauCeti.multHaar
    have hae : ∀ᵐ s ∂TauCeti.multHaar, ENNReal.ofReal (s ^ α) * F s ≤ M := by
      dsimp only [M]
      rw [eLpNorm_exponent_top hmeas_G.aestronglyMeasurable, eLpNormEssSup]
      simpa only [eNorm_eq_self] using ae_le_essSup
    rw [eLpNorm_exponent_top hmeas_L, eLpNormEssSup]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
    have hint_le : ∫⁻ s in Ici γ, F s ^ σ ∂TauCeti.multHaar ≤
        M ^ σ * ENNReal.ofReal ((α * σ)⁻¹ * γ ^ (-(α * σ))) := by
      rw [← setLIntegral_Ici_rpow_neg_multHaar (mul_pos hα hσ) hγ,
        ← lintegral_const_mul'' _ (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) ?_
      filter_upwards [TauCeti.ae_pos_multHaar, hae] with s hs hsM _
      have hFs : F s ≤ M * ENNReal.ofReal (s ^ (-α)) := by
        have hmul := mul_le_mul_right hsM (ENNReal.ofReal (s ^ (-α)))
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_comm] at hmul
      calc F s ^ σ
          ≤ (M * ENNReal.ofReal (s ^ (-α))) ^ σ := ENNReal.rpow_le_rpow hFs hσ.le
        _ = M ^ σ * ENNReal.ofReal (s ^ (-(α * σ))) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le,
              neg_mul]
    have hrpow := ENNReal.rpow_le_rpow hint_le (one_div_pos.2 hσ).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hσ.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (mul_pos (inv_pos.2 (mul_pos hα hσ))
        (Real.rpow_pos_of_pos hγ _)),
      Real.mul_rpow (inv_nonneg.2 (mul_pos hα hσ).le) (Real.rpow_nonneg hγ.le _),
      ← Real.rpow_mul hγ.le, neg_mul, mul_assoc α σ (1 / σ), mul_one_div_cancel hσ.ne', mul_one,
      Real.inv_rpow (mul_pos hα hσ).le, ← Real.rpow_neg (mul_pos hα hσ).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hα hσ).le _)] at hrpow
    calc ENNReal.ofReal (γ ^ α) *
          (∫⁻ s in Ici γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)
        ≤ ENNReal.ofReal (γ ^ α) *
            (M * (ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) * ENNReal.ofReal (γ ^ (-α)))) :=
          mul_le_mul_of_nonneg_left hrpow zero_le
      _ = ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) * M *
            (ENNReal.ofReal (γ ^ α) * ENNReal.ofReal (γ ^ (-α))) := by ring
      _ = ENNReal.ofReal ((α * σ) ^ (-(1 / σ))) * M := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _), ← Real.rpow_add hγ,
            add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  · have h2σ_le : 2 * σ ≤ q.toReal := by
      have h := ENNReal.toReal_mono hq_top hσq
      rwa [ENNReal.toReal_ofReal (mul_pos two_pos hσ).le] at h
    have hr_ge : 1 ≤ ENNReal.ofReal (q.toReal / σ) :=
      ENNReal.one_le_ofReal.2 ((le_div_iff₀ hσ).2 (by linarith))
    rw [eLpNorm_rpow_eq hmeas_L hq hq_top hσ,
      eLpNorm_rpow_eq hmeas_G.aestronglyMeasurable hq hq_top hσ]
    have hL_congr : (fun γ : ℝ ↦ (ENNReal.ofReal (γ ^ α) *
        (∫⁻ s in Ici γ, F s ^ σ ∂TauCeti.multHaar) ^ (1 / σ)) ^ σ) =ᵐ[TauCeti.multHaar]
        fun γ : ℝ ↦ ENNReal.ofReal (γ ^ (α * σ)) *
          ∫⁻ s in Ici γ, F s ^ σ ∂TauCeti.multHaar := by
      filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
      rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hγ _), ← Real.rpow_mul hγ.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hσ.ne', ENNReal.rpow_one]
    have hR_congr : (fun s : ℝ ↦ (ENNReal.ofReal (s ^ α) * F s) ^ σ) =ᵐ[TauCeti.multHaar]
        fun s : ℝ ↦ ENNReal.ofReal (s ^ (α * σ)) * F s ^ σ := by
      filter_upwards [TauCeti.ae_pos_multHaar] with s hs
      rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le]
    rw [eLpNorm_congr_ae hL_congr, eLpNorm_congr_ae hR_congr]
    have hhardy := TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_le hr_ge (mul_pos hα hσ)
      (hF.pow_const σ)
    have hrpow := ENNReal.rpow_le_rpow hhardy (one_div_pos.2 hσ).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (mul_pos hα hσ)),
      Real.inv_rpow (mul_pos hα hσ).le, ← Real.rpow_neg (mul_pos hα hσ).le] at hrpow
    exact hrpow

end HardyInequalities

/-! ### 2. Quasi-Banach Reiteration for Extended $K$-Functionals -/

section Reiteration

private theorem eRealInterpNorm_left_decomp_le {E : Type*} [AddCommGroup E]
    (N₀ N₁ : E → ℝ≥0∞) {κ : ℝ} (hκ : 1 ≤ κ)
    (hN₀_zero : N₀ 0 = 0) (hN₁_zero : N₁ 0 = 0) (hN₁_neg : ∀ x : E, N₁ (-x) = N₁ x)
    (hN₀_add : ∀ x y : E, N₀ (x + y) ≤ ENNReal.ofReal κ * (N₀ x + N₀ y))
    (hN₁_add : ∀ x y : E, N₁ (x + y) ≤ ENNReal.ofReal κ * (N₁ x + N₁ y))
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < 1) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) {x x₀ x₁ : E} (hsum : x₀ + x₁ = x)
    {A : ℝ≥0∞} (hA₀ : N₀ x₀ ≤ A) (hA₁ : ENNReal.ofReal γ * N₁ x₁ ≤ A) :
    eRealInterpNorm N₀ N₁ θ₀ (ENNReal.ofReal σ) x₀ ≤
      ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
        ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ) ^ (1 / σ)) *
        (∫⁻ s in Ioc (0 : ℝ) γ,
          (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^ (1 / σ) +
      ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
        ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ +
          (θ₀ * σ)⁻¹) ^ (1 / σ)) *
        (ENNReal.ofReal (γ ^ (-θ₀)) * A) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have h1θ₀ : 0 < 1 - θ₀ := sub_pos.2 hθ₀_lt
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
  have hσ_top : ENNReal.ofReal σ ≠ ∞ := ENNReal.ofReal_ne_top
  have hσ_eq : (ENNReal.ofReal σ).toReal = σ := ENNReal.toReal_ofReal hσ.le
  set F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x₀
  have hmeas_F : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x₀)
  rw [eRealInterpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσ_top
    hmeas_F.aestronglyMeasurable, hσ_eq]
  simp only [eNorm_eq_self]
  set I_lo := ∫⁻ s in Ioc (0 : ℝ) γ,
    (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar
  set C₁ : ℝ := (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_eq : ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0) * ENNReal.ofReal (κ ^ σ) =
      ENNReal.ofReal C₁ := (ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)).symm
  have h_ioc : ∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar ≤
      ENNReal.ofReal C₁ * I_lo +
        ENNReal.ofReal (C₁ * ((1 - θ₀) * σ)⁻¹) * (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ := by
    have hpt : ∀ s ∈ Ioc (0 : ℝ) γ, F s ^ σ ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ +
          ENNReal.ofReal C₁ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ *
            ENNReal.ofReal (s ^ ((1 - θ₀) * σ)) * ENNReal.ofReal (γ ^ (-(1 - θ₀) * σ)) := by
      rintro s ⟨hs0, _⟩
      have hx₀_eq : x + (-x₁) = x₀ := by rw [← hsum]; abel
      have hK_add : eKFunctional N₀ N₁ s x₀ ≤
          ENNReal.ofReal κ * (eKFunctional N₀ N₁ s x + eKFunctional N₀ N₁ s (-x₁)) := by
        rw [← hx₀_eq]
        exact eKFunctional_quasi_add_le hN₀_add hN₁_add s x (-x₁)
      have hK_neg : eKFunctional N₀ N₁ s (-x₁) ≤ ENNReal.ofReal (s * γ⁻¹) * A := by
        calc eKFunctional N₀ N₁ s (-x₁)
            ≤ N₀ 0 + ENNReal.ofReal s * N₁ (-x₁) := eKFunctional_le (zero_add (-x₁))
          _ = ENNReal.ofReal (s * γ⁻¹) * (ENNReal.ofReal γ * N₁ x₁) := by
              rw [hN₀_zero, zero_add, hN₁_neg, ← mul_assoc,
                ← ENNReal.ofReal_mul (mul_nonneg hs0.le (inv_nonneg.2 hγ.le)),
                inv_mul_cancel_right₀ hγ.ne' s]
          _ ≤ ENNReal.ofReal (s * γ⁻¹) * A := mul_le_mul_of_nonneg_left hA₁ zero_le
      have hFs_le : F s ≤ ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) +
          ENNReal.ofReal κ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) *
            ENNReal.ofReal (s ^ (1 - θ₀)) * ENNReal.ofReal (γ ^ (-(1 - θ₀))) := by
        have h1 : ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x₀ ≤
            ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) +
              ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) *
                (ENNReal.ofReal (s * γ⁻¹) * A)) := by
          calc ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x₀
              ≤ ENNReal.ofReal (s ^ (-θ₀)) *
                  (ENNReal.ofReal κ * (eKFunctional N₀ N₁ s x + eKFunctional N₀ N₁ s (-x₁))) :=
                mul_le_mul_of_nonneg_left hK_add zero_le
            _ = ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) +
                  ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s (-x₁)) := by
                ring
            _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) +
                  ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) *
                    (ENNReal.ofReal (s * γ⁻¹) * A)) := by
                gcongr
        refine h1.trans_eq ?_
        congr 1
        have hpow_eq : ENNReal.ofReal (s ^ (-θ₀)) * ENNReal.ofReal (s * γ⁻¹) =
            ENNReal.ofReal (γ ^ (-θ₀)) * ENNReal.ofReal (s ^ (1 - θ₀)) *
              ENNReal.ofReal (γ ^ (-(1 - θ₀))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hγ.le _)
              (Real.rpow_nonneg hs0.le _))]
          congr 1
          have hs1 : s ^ (-θ₀) * (s * γ⁻¹) = s ^ (1 - θ₀) * γ⁻¹ := by
            nth_rw 2 [← Real.rpow_one s]
            rw [← mul_assoc, ← Real.rpow_add hs0, add_comm (-θ₀) 1, ← sub_eq_add_neg]
          have hγ1 : γ ^ (-θ₀) * s ^ (1 - θ₀) * γ ^ (-(1 - θ₀)) = s ^ (1 - θ₀) * γ⁻¹ := by
            rw [mul_right_comm (γ ^ (-θ₀)), ← Real.rpow_add hγ,
              show -θ₀ + -(1 - θ₀) = (-1 : ℝ) by ring, Real.rpow_neg_one, mul_comm]
          exact hs1.trans hγ1.symm
        calc ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * (ENNReal.ofReal (s * γ⁻¹) * A))
            = ENNReal.ofReal κ * ((ENNReal.ofReal (s ^ (-θ₀)) * ENNReal.ofReal (s * γ⁻¹)) * A) := by
              ring
          _ = ENNReal.ofReal κ * ((ENNReal.ofReal (γ ^ (-θ₀)) * ENNReal.ofReal (s ^ (1 - θ₀)) *
                ENNReal.ofReal (γ ^ (-(1 - θ₀)))) * A) := by rw [hpow_eq]
          _ = ENNReal.ofReal κ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) *
                ENNReal.ofReal (s ^ (1 - θ₀)) * ENNReal.ofReal (γ ^ (-(1 - θ₀))) := by ring
      calc F s ^ σ
          ≤ (ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) +
              ENNReal.ofReal κ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) *
                ENNReal.ofReal (s ^ (1 - θ₀)) * ENNReal.ofReal (γ ^ (-(1 - θ₀)))) ^ σ :=
            ENNReal.rpow_le_rpow hFs_le hσ.le
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0) *
              ((ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x)) ^ σ +
                (ENNReal.ofReal κ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) *
                  ENNReal.ofReal (s ^ (1 - θ₀)) * ENNReal.ofReal (γ ^ (-(1 - θ₀)))) ^ σ) :=
            rpow_add_le_const _ _ hσ
        _ = ENNReal.ofReal C₁ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ +
              ENNReal.ofReal C₁ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ *
                ENNReal.ofReal (s ^ ((1 - θ₀) * σ)) * ENNReal.ofReal (γ ^ (-(1 - θ₀) * σ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal κ) _ hσ.le,
              ENNReal.ofReal_rpow_of_pos hκ_pos,
              ENNReal.ofReal_rpow_of_pos (x := s ^ (-θ₀)) (Real.rpow_pos_of_pos hs0 _),
              ← Real.rpow_mul hs0.le,
              ENNReal.ofReal_rpow_of_pos (x := s ^ (1 - θ₀)) (Real.rpow_pos_of_pos hs0 _),
              ← Real.rpow_mul hs0.le,
              ENNReal.ofReal_rpow_of_pos (x := γ ^ (-(1 - θ₀))) (Real.rpow_pos_of_pos hγ _),
              ← Real.rpow_mul hγ.le, ← hC₁_eq]
            ring
    have hmono : ∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar ≤
        ∫⁻ s in Ioc (0 : ℝ) γ,
          (ENNReal.ofReal C₁ * (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ +
            ENNReal.ofReal C₁ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ *
              ENNReal.ofReal (γ ^ (-(1 - θ₀) * σ)) * ENNReal.ofReal (s ^ ((1 - θ₀) * σ)))
          ∂TauCeti.multHaar := by
      refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun s hs ↦ ?_)
      exact (hpt s hs).trans_eq (by ring)
    refine hmono.trans ?_
    rw [lintegral_add_left' (by fun_prop), lintegral_const_mul'' _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop),
      setLIntegral_Ioc_rpow_multHaar (mul_pos h1θ₀ hσ) hγ]
    dsimp only [I_lo]
    refine add_le_add le_rfl (le_of_eq ?_)
    have hγ_cancel : ENNReal.ofReal (γ ^ (-(1 - θ₀) * σ)) *
        ENNReal.ofReal (((1 - θ₀) * σ)⁻¹ * γ ^ ((1 - θ₀) * σ)) =
        ENNReal.ofReal ((1 - θ₀) * σ)⁻¹ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _)]
      congr 1
      rw [mul_left_comm, ← Real.rpow_add hγ, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [mul_assoc (ENNReal.ofReal C₁ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ), hγ_cancel,
      ENNReal.ofReal_mul hC₁_pos.le]
    ring
  have h_ioi : ∫⁻ s in Ioi γ, F s ^ σ ∂TauCeti.multHaar ≤
      ENNReal.ofReal (θ₀ * σ)⁻¹ * (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ := by
    have hmono : ∫⁻ s in Ioi γ, F s ^ σ ∂TauCeti.multHaar ≤
        ∫⁻ s in Ici γ, A ^ σ * ENNReal.ofReal (s ^ (-θ₀ * σ)) ∂TauCeti.multHaar := by
      refine (lintegral_mono_set Ioi_subset_Ici_self).trans
        (setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun s (hs : γ ≤ s) ↦ ?_))
      have hs0 : 0 < s := hγ.trans_le hs
      have hFs_le : F s ≤ A * ENNReal.ofReal (s ^ (-θ₀)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((eKFunctional_fst_le hN₁_zero s x₀).trans hA₀) zero_le
      calc F s ^ σ
          ≤ (A * ENNReal.ofReal (s ^ (-θ₀))) ^ σ := ENNReal.rpow_le_rpow hFs_le hσ.le
        _ = A ^ σ * ENNReal.ofReal (s ^ (-θ₀ * σ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_mul hs0.le]
    refine hmono.trans ?_
    rw [lintegral_const_mul _ (by fun_prop), neg_mul,
      setLIntegral_Ici_rpow_neg_multHaar (mul_pos hθ₀_pos hσ) hγ]
    refine le_of_eq ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos hθ₀_pos hσ).le),
      ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hγ _), ← Real.rpow_mul hγ.le, neg_mul]
    ring
  have htot : ∫⁻ s, F s ^ σ ∂TauCeti.multHaar ≤
      ENNReal.ofReal C₁ * I_lo +
        ENNReal.ofReal (C₁ * ((1 - θ₀) * σ)⁻¹ + (θ₀ * σ)⁻¹) *
          (ENNReal.ofReal (γ ^ (-θ₀)) * A) ^ σ := by
    rw [lintegral_multHaar_eq_Ioc_add_Ioi γ]
    refine (add_le_add h_ioc h_ioi).trans_eq ?_
    rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hrpow := ENNReal.rpow_le_rpow htot (one_div_pos.2 hσ).le
  refine hrpow.trans ((rpow_add_le_const _ _ (one_div_pos.2 hσ)).trans_eq ?_)
  dsimp only [I_lo]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hσ.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hC₁_pos,
    ENNReal.ofReal_rpow_of_pos (by positivity : 0 < C₁ * ((1 - θ₀) * σ)⁻¹ + (θ₀ * σ)⁻¹),
    mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]

private theorem eRealInterpNorm_right_decomp_le {E : Type*} [AddCommGroup E]
    (N₀ N₁ : E → ℝ≥0∞) {κ : ℝ} (hκ : 1 ≤ κ)
    (hN₀_zero : N₀ 0 = 0) (hN₁_zero : N₁ 0 = 0) (hN₀_neg : ∀ x : E, N₀ (-x) = N₀ x)
    (hN₀_add : ∀ x y : E, N₀ (x + y) ≤ ENNReal.ofReal κ * (N₀ x + N₀ y))
    (hN₁_add : ∀ x y : E, N₁ (x + y) ≤ ENNReal.ofReal κ * (N₁ x + N₁ y))
    {θ₁ : ℝ} (hθ₁_pos : 0 < θ₁) (hθ₁_lt : θ₁ < 1) {σ : ℝ} (hσ : 0 < σ)
    {γ : ℝ} (hγ : 0 < γ) {x x₀ x₁ : E} (hsum : x₀ + x₁ = x)
    {A : ℝ≥0∞} (hA₀ : N₀ x₀ ≤ A) (hA₁ : ENNReal.ofReal γ * N₁ x₁ ≤ A) :
    eRealInterpNorm N₀ N₁ θ₁ (ENNReal.ofReal σ) x₁ ≤
      ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
        ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ) ^ (1 / σ)) *
        (∫⁻ s in Ici γ,
          (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^ (1 / σ) +
      ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
        (((1 - θ₁) * σ)⁻¹ +
          (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
        (ENNReal.ofReal (γ ^ (-θ₁)) * A) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.2 hθ₁_lt
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
  have hσ_top : ENNReal.ofReal σ ≠ ∞ := ENNReal.ofReal_ne_top
  have hσ_eq : (ENNReal.ofReal σ).toReal = σ := ENNReal.toReal_ofReal hσ.le
  set F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x₁
  have hmeas_F : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x₁)
  rw [eRealInterpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσ_top
    hmeas_F.aestronglyMeasurable, hσ_eq]
  simp only [eNorm_eq_self]
  set I_hi := ∫⁻ s in Ici γ,
    (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar
  set C₁ : ℝ := (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_eq : ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0) * ENNReal.ofReal (κ ^ σ) =
      ENNReal.ofReal C₁ := (ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)).symm
  have h_ioc : ∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar ≤
      ENNReal.ofReal ((1 - θ₁) * σ)⁻¹ * (ENNReal.ofReal (γ ^ (-θ₁)) * A) ^ σ := by
    have hmono : ∫⁻ s in Ioc (0 : ℝ) γ, F s ^ σ ∂TauCeti.multHaar ≤
        ∫⁻ s in Ioc (0 : ℝ) γ, (ENNReal.ofReal (γ ^ (-θ₁)) * A) ^ σ *
          ENNReal.ofReal (γ ^ (-(1 - θ₁) * σ)) * ENNReal.ofReal (s ^ ((1 - θ₁) * σ))
          ∂TauCeti.multHaar := by
      refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun s hs ↦ ?_)
      have hs0 : 0 < s := hs.1
      have hFs_le : F s ≤ ENNReal.ofReal (γ ^ (-θ₁)) * A *
          ENNReal.ofReal (s ^ (1 - θ₁)) * ENNReal.ofReal (γ ^ (-(1 - θ₁))) := by
        have h1 : ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x₁ ≤
            ENNReal.ofReal (s ^ (-θ₁)) * (ENNReal.ofReal (s * γ⁻¹) * A) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc eKFunctional N₀ N₁ s x₁
              ≤ ENNReal.ofReal s * N₁ x₁ := eKFunctional_snd_le hN₀_zero s x₁
            _ = ENNReal.ofReal (s * γ⁻¹) * (ENNReal.ofReal γ * N₁ x₁) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hs0.le (inv_nonneg.2 hγ.le)),
                  inv_mul_cancel_right₀ hγ.ne' s]
            _ ≤ ENNReal.ofReal (s * γ⁻¹) * A := mul_le_mul_of_nonneg_left hA₁ zero_le
        refine h1.trans_eq ?_
        have hpow_eq : ENNReal.ofReal (s ^ (-θ₁)) * ENNReal.ofReal (s * γ⁻¹) =
            ENNReal.ofReal (γ ^ (-θ₁)) * ENNReal.ofReal (s ^ (1 - θ₁)) *
              ENNReal.ofReal (γ ^ (-(1 - θ₁))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hγ.le _)
              (Real.rpow_nonneg hs0.le _))]
          congr 1
          have hs1 : s ^ (-θ₁) * (s * γ⁻¹) = s ^ (1 - θ₁) * γ⁻¹ := by
            nth_rw 2 [← Real.rpow_one s]
            rw [← mul_assoc, ← Real.rpow_add hs0, add_comm (-θ₁) 1, ← sub_eq_add_neg]
          have hγ1 : γ ^ (-θ₁) * s ^ (1 - θ₁) * γ ^ (-(1 - θ₁)) = s ^ (1 - θ₁) * γ⁻¹ := by
            rw [mul_right_comm (γ ^ (-θ₁)), ← Real.rpow_add hγ,
              show -θ₁ + -(1 - θ₁) = (-1 : ℝ) by ring, Real.rpow_neg_one, mul_comm]
          exact hs1.trans hγ1.symm
        calc ENNReal.ofReal (s ^ (-θ₁)) * (ENNReal.ofReal (s * γ⁻¹) * A)
            = (ENNReal.ofReal (s ^ (-θ₁)) * ENNReal.ofReal (s * γ⁻¹)) * A := by ring
          _ = (ENNReal.ofReal (γ ^ (-θ₁)) * ENNReal.ofReal (s ^ (1 - θ₁)) *
                ENNReal.ofReal (γ ^ (-(1 - θ₁)))) * A := by rw [hpow_eq]
          _ = ENNReal.ofReal (γ ^ (-θ₁)) * A *
                ENNReal.ofReal (s ^ (1 - θ₁)) * ENNReal.ofReal (γ ^ (-(1 - θ₁))) := by ring
      calc F s ^ σ
          ≤ (ENNReal.ofReal (γ ^ (-θ₁)) * A *
              ENNReal.ofReal (s ^ (1 - θ₁)) * ENNReal.ofReal (γ ^ (-(1 - θ₁)))) ^ σ :=
            ENNReal.rpow_le_rpow hFs_le hσ.le
        _ = (ENNReal.ofReal (γ ^ (-θ₁)) * A) ^ σ * ENNReal.ofReal (γ ^ (-(1 - θ₁) * σ)) *
              ENNReal.ofReal (s ^ ((1 - θ₁) * σ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_mul hs0.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hγ _), ← Real.rpow_mul hγ.le]
            ring
    refine hmono.trans ?_
    rw [lintegral_const_mul _ (by fun_prop), setLIntegral_Ioc_rpow_multHaar (mul_pos h1θ₁ hσ) hγ,
      mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _)]
    have hγ_cancel : γ ^ (-(1 - θ₁) * σ) * (((1 - θ₁) * σ)⁻¹ * γ ^ ((1 - θ₁) * σ)) =
        ((1 - θ₁) * σ)⁻¹ := by
      rw [mul_left_comm, ← Real.rpow_add hγ, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hγ_cancel, mul_comm]
  have h_ioi : ∫⁻ s in Ioi γ, F s ^ σ ∂TauCeti.multHaar ≤
      ENNReal.ofReal C₁ * I_hi +
        ENNReal.ofReal (C₁ * (θ₁ * σ)⁻¹) * (ENNReal.ofReal (γ ^ (-θ₁)) * A) ^ σ := by
    have hpt : ∀ s ∈ Ici γ, F s ^ σ ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ +
          ENNReal.ofReal C₁ * A ^ σ * ENNReal.ofReal (s ^ (-θ₁ * σ)) := by
      intro s (hs : γ ≤ s)
      have hs0 : 0 < s := hγ.trans_le hs
      have hx₁_eq : x + (-x₀) = x₁ := by rw [← hsum]; abel
      have hK_add : eKFunctional N₀ N₁ s x₁ ≤
          ENNReal.ofReal κ * (eKFunctional N₀ N₁ s x + eKFunctional N₀ N₁ s (-x₀)) := by
        rw [← hx₁_eq]
        exact eKFunctional_quasi_add_le hN₀_add hN₁_add s x (-x₀)
      have hK_neg : eKFunctional N₀ N₁ s (-x₀) ≤ A :=
        (eKFunctional_fst_le hN₁_zero s (-x₀)).trans (by rw [hN₀_neg]; exact hA₀)
      have hFs_le : F s ≤ ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) +
          ENNReal.ofReal κ * A * ENNReal.ofReal (s ^ (-θ₁)) := by
        calc ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x₁
            ≤ ENNReal.ofReal (s ^ (-θ₁)) *
                (ENNReal.ofReal κ * (eKFunctional N₀ N₁ s x + eKFunctional N₀ N₁ s (-x₀))) :=
              mul_le_mul_of_nonneg_left hK_add zero_le
          _ ≤ ENNReal.ofReal (s ^ (-θ₁)) * (ENNReal.ofReal κ * (eKFunctional N₀ N₁ s x + A)) := by
              gcongr
          _ = ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) +
                ENNReal.ofReal κ * A * ENNReal.ofReal (s ^ (-θ₁)) := by ring
      calc F s ^ σ
          ≤ (ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) +
              ENNReal.ofReal κ * A * ENNReal.ofReal (s ^ (-θ₁))) ^ σ :=
            ENNReal.rpow_le_rpow hFs_le hσ.le
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0) *
              ((ENNReal.ofReal κ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x)) ^ σ +
                (ENNReal.ofReal κ * A * ENNReal.ofReal (s ^ (-θ₁))) ^ σ) :=
            rpow_add_le_const _ _ hσ
        _ = ENNReal.ofReal C₁ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ +
              ENNReal.ofReal C₁ * A ^ σ * ENNReal.ofReal (s ^ (-θ₁ * σ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.mul_rpow_of_nonneg _ _ hσ.le, ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
              ENNReal.ofReal_rpow_of_pos hκ_pos,
              ENNReal.ofReal_rpow_of_pos (x := s ^ (-θ₁)) (Real.rpow_pos_of_pos hs0 _),
              ← Real.rpow_mul hs0.le,
              mul_add, ← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0)),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0)),
              ← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ max (σ - 1) 0)), hC₁_eq]
    have hmono : ∫⁻ s in Ioi γ, F s ^ σ ∂TauCeti.multHaar ≤
        ∫⁻ s in Ici γ,
          (ENNReal.ofReal C₁ * (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ +
            ENNReal.ofReal C₁ * A ^ σ * ENNReal.ofReal (s ^ (-θ₁ * σ))) ∂TauCeti.multHaar :=
      (lintegral_mono_set Ioi_subset_Ici_self).trans
        (setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt))
    refine hmono.trans ?_
    rw [lintegral_add_left' (by fun_prop), lintegral_const_mul'' _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop), neg_mul,
      setLIntegral_Ici_rpow_neg_multHaar (mul_pos hθ₁_pos hσ) hγ]
    refine add_le_add_right (le_of_eq ?_) _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hσ.le,
      ENNReal.ofReal_rpow_of_pos (x := γ ^ (-θ₁)) (Real.rpow_pos_of_pos hγ _),
      ← Real.rpow_mul hγ.le, hC₁_eq]
    ring_nf
  have htot : ∫⁻ s, F s ^ σ ∂TauCeti.multHaar ≤
      ENNReal.ofReal C₁ * I_hi +
        ENNReal.ofReal (((1 - θ₁) * σ)⁻¹ + C₁ * (θ₁ * σ)⁻¹) *
          (ENNReal.ofReal (γ ^ (-θ₁)) * A) ^ σ := by
    rw [lintegral_multHaar_eq_Ioc_add_Ioi γ]
    refine (add_le_add h_ioc h_ioi).trans_eq ?_
    rw [← add_assoc, add_comm (ENNReal.ofReal ((1 - θ₁) * σ)⁻¹ * _), add_assoc, ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hrpow := ENNReal.rpow_le_rpow htot (one_div_pos.2 hσ).le
  refine hrpow.trans ((rpow_add_le_const _ _ (one_div_pos.2 hσ)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hσ).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hσ.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hC₁_pos,
    ENNReal.ofReal_rpow_of_pos (by positivity : 0 < ((1 - θ₁) * σ)⁻¹ + C₁ * (θ₁ * σ)⁻¹),
    mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]

private noncomputable def reitSigma (q₀ q₁ q : ℝ≥0∞) : ℝ :=
  min (min (if q₀ = ∞ then 1 else q₀.toReal) (if q₁ = ∞ then 1 else q₁.toReal))
    (if q = ∞ then 1 else q.toReal) / 2

private theorem reitSigma_pos {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (hq : q ≠ 0) :
    0 < reitSigma q₀ q₁ q := by
  have hm₀ : 0 < if q₀ = ∞ then (1 : ℝ) else q₀.toReal := by
    split_ifs with h
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hq₀ h
  have hm₁ : 0 < if q₁ = ∞ then (1 : ℝ) else q₁.toReal := by
    split_ifs with h
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hq₁ h
  have hmq : 0 < if q = ∞ then (1 : ℝ) else q.toReal := by
    split_ifs with h
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hq h
  exact half_pos (lt_min (lt_min hm₀ hm₁) hmq)

private theorem ofReal_reitSigma_le_fst {q₀ q₁ q : ℝ≥0∞} :
    ENNReal.ofReal (reitSigma q₀ q₁ q) ≤ q₀ := by
  by_cases hq₀ : q₀ = ∞
  · simp [hq₀]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hq₀)
    have h1 : reitSigma q₀ q₁ q ≤ if q₀ = ∞ then 1 else q₀.toReal :=
      (half_le_self_iff.2 (le_min (le_min (by split_ifs; positivity)
        (by split_ifs <;> positivity)) (by split_ifs <;> positivity))).trans
        ((min_le_left _ _).trans (min_le_left _ _))
    simpa [hq₀] using h1

private theorem ofReal_reitSigma_le_snd {q₀ q₁ q : ℝ≥0∞} :
    ENNReal.ofReal (reitSigma q₀ q₁ q) ≤ q₁ := by
  by_cases hq₁ : q₁ = ∞
  · simp [hq₁]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hq₁)
    have h1 : reitSigma q₀ q₁ q ≤ if q₁ = ∞ then 1 else q₁.toReal :=
      (half_le_self_iff.2 (le_min (le_min (by split_ifs <;> positivity)
        (by split_ifs; positivity)) (by split_ifs <;> positivity))).trans
        ((min_le_left _ _).trans (min_le_right _ _))
    simpa [hq₁] using h1

private theorem ofReal_two_mul_reitSigma_le {q₀ q₁ q : ℝ≥0∞} :
    ENNReal.ofReal (2 * reitSigma q₀ q₁ q) ≤ q := by
  by_cases hq : q = ∞
  · simp [hq]
  · refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hq)
    have h1 : 2 * reitSigma q₀ q₁ q =
        min (min (if q₀ = ∞ then 1 else q₀.toReal) (if q₁ = ∞ then 1 else q₁.toReal))
          (if q = ∞ then 1 else q.toReal) := by
      dsimp only [reitSigma]
      ring
    rw [h1]
    simp [hq]

/-- Constant in the quasi-Banach reiteration embedding `eRealInterpNorm_reiterate_le`. -/
@[expose] noncomputable def netReiterateConst (κ θ₀ θ₁ θ : ℝ) (q₀ q₁ q : ℝ≥0∞) : ℝ :=
  let σ := min (min (if q₀ = ∞ then 1 else q₀.toReal) (if q₁ = ∞ then 1 else q₁.toReal))
    (if q = ∞ then 1 else q.toReal) / 2
  let lam := θ₁ - θ₀
  let C_end := max (((1 - θ₀) * σ) ^ (1 / σ * (1 - σ / q₀.toReal)))
    (((1 - θ₁) * σ) ^ (1 / σ * (1 - σ / q₁.toReal)))
  let A_main := (2 : ℝ) ^ max (1 / σ - 1) 0 * ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ) ^ (1 / σ)
  let A_mid := (2 : ℝ) ^ max (1 / σ - 1) 0 *
    (((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ + (θ₀ * σ)⁻¹) ^ (1 / σ) +
      (((1 - θ₁) * σ)⁻¹ + (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ))
  let C_hardy0 := (lam * θ * σ) ^ (-(1 / σ))
  let C_hardy1 := (lam * (1 - θ) * σ) ^ (-(1 / σ))
  let Q := netQuasiConst q
  C_end * lam ^ q.toReal⁻¹ *
    (Q * (A_main * C_hardy0) + Q ^ 2 * (2 * A_mid + A_main * C_hardy1))

theorem netReiterateConst_pos {κ : ℝ} (hκ : 1 ≤ κ) {θ₀ θ₁ θ : ℝ}
    (hθ₀ : 0 < θ₀) (hθlt : θ₀ < θ₁) (hθ₁ : θ₁ < 1) (hθ : θ ∈ Ioo 0 1)
    {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (hq : q ≠ 0) :
    0 < netReiterateConst κ θ₀ θ₁ θ q₀ q₁ q := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hσ : 0 < reitSigma q₀ q₁ q := reitSigma_pos hq₀ hq₁ hq
  have hlam : 0 < θ₁ - θ₀ := sub_pos.2 hθlt
  have h1θ₀ : 0 < 1 - θ₀ := sub_pos.2 (hθlt.trans hθ₁)
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.2 hθ₁
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθlt
  have hθ_pos : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hQ : 0 < netQuasiConst q := zero_lt_one.trans_le (one_le_netQuasiConst hq)
  set σ_r : ℝ := reitSigma q₀ q₁ q
  have hσ_r : 0 < σ_r := reitSigma_pos hq₀ hq₁ hq
  change 0 < max (((1 - θ₀) * σ_r) ^ (1 / σ_r * (1 - σ_r / q₀.toReal)))
    (((1 - θ₁) * σ_r) ^ (1 / σ_r * (1 - σ_r / q₁.toReal))) * (θ₁ - θ₀) ^ q.toReal⁻¹ *
    (netQuasiConst q * ((2 : ℝ) ^ max (1 / σ_r - 1) 0 * ((2 : ℝ) ^ max (σ_r - 1) 0 * κ ^ σ_r) ^
      (1 / σ_r) * ((θ₁ - θ₀) * θ * σ_r) ^ (-(1 / σ_r))) + netQuasiConst q ^ 2 *
      (2 * ((2 : ℝ) ^ max (1 / σ_r - 1) 0 *
        (((2 : ℝ) ^ max (σ_r - 1) 0 * κ ^ σ_r * ((1 - θ₀) * σ_r)⁻¹ + (θ₀ * σ_r)⁻¹) ^ (1 / σ_r) +
          (((1 - θ₁) * σ_r)⁻¹ + (2 : ℝ) ^ max (σ_r - 1) 0 * κ ^ σ_r * (θ₁ * σ_r)⁻¹) ^ (1 / σ_r))) +
        (2 : ℝ) ^ max (1 / σ_r - 1) 0 * ((2 : ℝ) ^ max (σ_r - 1) 0 * κ ^ σ_r) ^ (1 / σ_r) *
          ((θ₁ - θ₀) * (1 - θ) * σ_r) ^ (-(1 / σ_r))))
  refine mul_pos (mul_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (by positivity) _))
    (add_pos_of_pos_of_nonneg (mul_pos (by positivity) (mul_pos (mul_pos
      (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (by positivity) _)))
      (mul_nonneg (sq_nonneg _) (add_nonneg
        (mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (add_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg
              (add_nonneg (inv_nonneg.2 (mul_nonneg h1θ₁.le hσ_r.le)) (by positivity)) _))))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hκ_pos.le _)) _))
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg hlam.le h1θ.le) hσ_r.le) _)))))

private theorem measurable_setLIntegral_Ioc_multHaar {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun γ : ℝ ↦ ∫⁻ s in Ioc 0 γ, g s ∂TauCeti.multHaar := by
  have heq : (fun γ : ℝ ↦ ∫⁻ s in Ioc 0 γ, g s ∂TauCeti.multHaar) =
      fun γ : ℝ ↦ ∫⁻ s : ℝ, (if 0 < s ∧ s ≤ γ then g s else 0) ∂TauCeti.multHaar := by
    ext γ
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : 0 < s ∧ s ≤ γ <;> simp [hs]
  rw [heq]
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  exact (Measurable.ite hs (hg.comp measurable_snd) measurable_const).lintegral_prod_right

private theorem measurable_setLIntegral_Ici_multHaar {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun γ : ℝ ↦ ∫⁻ s in Ici γ, g s ∂TauCeti.multHaar := by
  have heq : (fun γ : ℝ ↦ ∫⁻ s in Ici γ, g s ∂TauCeti.multHaar) =
      fun γ : ℝ ↦ ∫⁻ s : ℝ, (if γ ≤ s then g s else 0) ∂TauCeti.multHaar := by
    ext γ
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : γ ≤ s <;> simp [hs]
  rw [heq]
  exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (hg.comp measurable_snd) measurable_const).lintegral_prod_right

/-- **Quasi-Banach reiteration embedding** (`Bergh–Löfström 1976, Theorem 3.5.3`):
for any extended quasi-norms `N₀, N₁ : E → [0, ∞]` on an additive commutative group `E` with
`N_i(0) = 0`, `N_i(-x) = N_i(x)`, and `N_i(x + y) ≤ κ (N_i(x) + N_i(y))` (`1 ≤ κ`),
and any `0 < θ₀ < θ₁ < 1`, `θ ∈ (0, 1)`, `0 < q₀, q₁, q ≤ ∞`,
`‖x‖_{((N₀, N₁)_{θ₀, q₀}, (N₀, N₁)_{θ₁, q₁})_{θ, q}} ≤ C ‖x‖_{(N₀, N₁)_{(1 - θ)θ₀ + θ θ₁, q}}`. -/
theorem eRealInterpNorm_reiterate_le {E : Type*} [AddCommGroup E]
    (N₀ N₁ : E → ℝ≥0∞) {κ : ℝ} (hκ : 1 ≤ κ)
    (hN₀_zero : N₀ 0 = 0) (hN₁_zero : N₁ 0 = 0)
    (hN₀_neg : ∀ x : E, N₀ (-x) = N₀ x) (hN₁_neg : ∀ x : E, N₁ (-x) = N₁ x)
    (hN₀_add : ∀ x y : E, N₀ (x + y) ≤ ENNReal.ofReal κ * (N₀ x + N₀ y))
    (hN₁_add : ∀ x y : E, N₁ (x + y) ≤ ENNReal.ofReal κ * (N₁ x + N₁ y))
    {θ₀ θ₁ θ : ℝ} (hθ₀ : 0 < θ₀) (hθlt : θ₀ < θ₁) (hθ₁ : θ₁ < 1) (hθ : θ ∈ Ioo 0 1)
    {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0) (hq : q ≠ 0) (x : E) :
    eRealInterpNorm (eRealInterpNorm N₀ N₁ θ₀ q₀) (eRealInterpNorm N₀ N₁ θ₁ q₁) θ q x ≤
      ENNReal.ofReal (netReiterateConst κ θ₀ θ₁ θ q₀ q₁ q) *
        eRealInterpNorm N₀ N₁ ((1 - θ) * θ₀ + θ * θ₁) q x := by
  have : 0 < κ := zero_lt_one.trans_le hκ
  set σ : ℝ := reitSigma q₀ q₁ q
  have hσ : 0 < σ := reitSigma_pos hq₀ hq₁ hq
  have hσq₀ : ENNReal.ofReal σ ≤ q₀ := ofReal_reitSigma_le_fst
  have hσq₁ : ENNReal.ofReal σ ≤ q₁ := ofReal_reitSigma_le_snd
  have h2σq : ENNReal.ofReal (2 * σ) ≤ q := ofReal_two_mul_reitSigma_le
  have hθ₀_mem : θ₀ ∈ Ioo 0 1 := ⟨hθ₀, hθlt.trans hθ₁⟩
  have hθ₁_mem : θ₁ ∈ Ioo 0 1 := ⟨hθ₀.trans hθlt, hθ₁⟩
  set M₀ := eRealInterpNorm N₀ N₁ θ₀ (ENNReal.ofReal σ)
  set M₁ := eRealInterpNorm N₀ N₁ θ₁ (ENNReal.ofReal σ)
  set C₀ : ℝ := ((1 - θ₀) * σ) ^ (1 / σ * (1 - σ / q₀.toReal))
  set C₁ : ℝ := ((1 - θ₁) * σ) ^ (1 / σ * (1 - σ / q₁.toReal))
  set C_end : ℝ := max C₀ C₁
  have hC_end_pos : 0 < C_end :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos (mul_pos (sub_pos.2 hθ₀_mem.2) hσ) _)
  have hM_mono : eRealInterpNorm (eRealInterpNorm N₀ N₁ θ₀ q₀)
      (eRealInterpNorm N₀ N₁ θ₁ q₁) θ q x ≤
      ENNReal.ofReal C_end * eRealInterpNorm M₀ M₁ θ q x := by
    have hK_le : ∀ t > 0, eKFunctional (eRealInterpNorm N₀ N₁ θ₀ q₀)
        (eRealInterpNorm N₀ N₁ θ₁ q₁) t x ≤ ENNReal.ofReal C_end * eKFunctional M₀ M₁ t x := by
      intro t _
      have hc_ne0 : ENNReal.ofReal C_end ≠ 0 := (ENNReal.ofReal_pos.2 hC_end_pos).ne'
      rw [eKFunctional_def M₀ M₁, ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
      refine le_iInf fun x₀ ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
      refine le_iInf fun x₁ ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hsum ↦ ?_
      refine (eKFunctional_le hsum).trans ?_
      have hb₀ :=
        (eRealInterpNorm_le_const_mul_eRealInterpNorm_of_le N₀ N₁ hθ₀_mem hσ hσq₀ x₀).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left C₀ C₁)) zero_le)
      have hb₁ :=
        (eRealInterpNorm_le_const_mul_eRealInterpNorm_of_le N₀ N₁ hθ₁_mem hσ hσq₁ x₁).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right C₀ C₁)) zero_le)
      calc eRealInterpNorm N₀ N₁ θ₀ q₀ x₀ + ENNReal.ofReal t * eRealInterpNorm N₀ N₁ θ₁ q₁ x₁
          ≤ ENNReal.ofReal C_end * M₀ x₀ + ENNReal.ofReal t * (ENNReal.ofReal C_end * M₁ x₁) :=
            add_le_add hb₀ (mul_le_mul_of_nonneg_left hb₁ zero_le)
        _ = ENNReal.ofReal C_end * (M₀ x₀ + ENNReal.ofReal t * M₁ x₁) := by ring
    have hmeas_L : AEStronglyMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) *
        eKFunctional (eRealInterpNorm N₀ N₁ θ₀ q₀) (eRealInterpNorm N₀ N₁ θ₁ q₁) t x)
        TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_eKFunctional _ _ _)).aestronglyMeasurable
    have hmeas_R : AEStronglyMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * eKFunctional M₀ M₁ t x) TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_eKFunctional _ _ _)).aestronglyMeasurable
    rw [eRealInterpNorm_def, eRealInterpNorm_def,
      ← eLpNorm_ennreal_const_mul' (ENNReal.ofReal C_end) hmeas_R q]
    refine eLpNorm_mono_eNorm_ae hmeas_L ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    simp only [eNorm_eq_self]
    rw [mul_left_comm (ENNReal.ofReal C_end)]
    exact mul_le_mul_of_nonneg_left (hK_le t ht) zero_le
  set lam : ℝ := θ₁ - θ₀
  have hlam : 0 < lam := sub_pos.2 hθlt
  set A_main : ℝ := (2 : ℝ) ^ max (1 / σ - 1) 0 * ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ) ^ (1 / σ)
  set A_mid : ℝ := (2 : ℝ) ^ max (1 / σ - 1) 0 *
    (((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ + (θ₀ * σ)⁻¹) ^ (1 / σ) +
      (((1 - θ₁) * σ)⁻¹ + (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ))
  have h1θ₀ : 0 < 1 - θ₀ := sub_pos.2 (hθlt.trans hθ₁)
  have : 0 < 1 - θ₁ := sub_pos.2 hθ₁
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθlt
  have hA_main_pos : 0 < A_main := by positivity
  have hA_mid_pos : 0 < A_mid := by positivity
  set G_lo : ℝ → ℝ≥0∞ := fun γ ↦
    (∫⁻ s in Ioc (0 : ℝ) γ,
      (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^ (1 / σ)
  set G_mid : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (γ ^ (-θ₀)) * eKFunctional N₀ N₁ γ x
  set G_hi : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal (γ ^ lam) *
    (∫⁻ s in Ici γ,
      (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^ (1 / σ)
  have hK_pt : ∀ γ : ℝ, 0 < γ → eKFunctional M₀ M₁ (γ ^ lam) x ≤
      ENNReal.ofReal A_main * G_lo γ +
        ENNReal.ofReal (2 * A_mid) * G_mid γ +
        ENNReal.ofReal A_main * G_hi γ := by
    intro γ hγ
    by_cases hK_top : eKFunctional N₀ N₁ γ x = ∞
    · have hmid_ne0 : ENNReal.ofReal (2 * A_mid) * ENNReal.ofReal (γ ^ (-θ₀)) ≠ 0 := by positivity
      have hterm : ENNReal.ofReal (2 * A_mid) * G_mid γ = ∞ := by
        dsimp only [G_mid]
        rw [hK_top, ← mul_assoc, ENNReal.mul_top hmid_ne0]
      rw [hterm]; simp
    · have hK_lt : eKFunctional N₀ N₁ γ x < ∞ := lt_top_iff_ne_top.2 hK_top
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hpos_scale : 0 < 1 + A_mid * γ ^ (-θ₀) := by positivity
      set δ : ℝ≥0 := ⟨(ε : ℝ) / (1 + A_mid * γ ^ (-θ₀)),
        div_nonneg ε.2 hpos_scale.le⟩
      have hδ_pos : 0 < δ := div_pos hε hpos_scale
      have h2K_lt : eKFunctional N₀ N₁ γ x < 2 * eKFunctional N₀ N₁ γ x + δ := by
        have hle2 : eKFunctional N₀ N₁ γ x ≤ 2 * eKFunctional N₀ N₁ γ x := by
          nth_rw 1 [← one_mul (eKFunctional N₀ N₁ γ x)]
          exact mul_le_mul_of_nonneg_right one_le_two zero_le
        have h2K_ne : 2 * eKFunctional N₀ N₁ γ x ≠ ∞ :=
          (ENNReal.mul_lt_top (by simp) hK_lt).ne
        exact hle2.trans_lt (ENNReal.lt_add_right h2K_ne (ENNReal.coe_pos.2 hδ_pos).ne')
      obtain ⟨x₀, x₁, hsum, hlt⟩ := eKFunctional_lt_iff.1 h2K_lt
      set A := 2 * eKFunctional N₀ N₁ γ x + δ
      have hA₀ : N₀ x₀ ≤ A := (le_add_right le_rfl).trans hlt.le
      have hA₁ : ENNReal.ofReal γ * N₁ x₁ ≤ A := (le_add_left le_rfl).trans hlt.le
      have hM₀_le := eRealInterpNorm_left_decomp_le N₀ N₁ hκ hN₀_zero hN₁_zero hN₁_neg
        hN₀_add hN₁_add hθ₀ hθ₀_mem.2 hσ hγ hsum hA₀ hA₁
      have hM₁_le := eRealInterpNorm_right_decomp_le N₀ N₁ hκ hN₀_zero hN₁_zero hN₀_neg
        hN₀_add hN₁_add hθ₁_mem.1 hθ₁ hσ hγ hsum hA₀ hA₁
      have hpow_γ : ENNReal.ofReal (γ ^ lam) * ENNReal.ofReal (γ ^ (-θ₁)) =
          ENNReal.ofReal (γ ^ (-θ₀)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _), ← Real.rpow_add hγ]
        congr 1
        dsimp only [lam]
        ring_nf
      have hε_bound : ENNReal.ofReal A_mid * (ENNReal.ofReal (γ ^ (-θ₀)) * δ) ≤ ε := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hA_mid_pos.le, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (mul_nonneg hA_mid_pos.le (Real.rpow_nonneg hγ.le _))]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
        change A_mid * γ ^ (-θ₀) * ((ε : ℝ) / (1 + A_mid * γ ^ (-θ₀))) ≤ ε
        have hle1 : A_mid * γ ^ (-θ₀) ≤ 1 + A_mid * γ ^ (-θ₀) := le_add_of_nonneg_left zero_le_one
        calc A_mid * γ ^ (-θ₀) * ((ε : ℝ) / (1 + A_mid * γ ^ (-θ₀)))
            ≤ (1 + A_mid * γ ^ (-θ₀)) * ((ε : ℝ) / (1 + A_mid * γ ^ (-θ₀))) :=
              mul_le_mul_of_nonneg_right hle1 (div_nonneg ε.2 hpos_scale.le)
          _ = ε := mul_div_cancel₀ _ hpos_scale.ne'
      refine (eKFunctional_le hsum).trans ?_
      calc M₀ x₀ + ENNReal.ofReal (γ ^ lam) * M₁ x₁
          ≤ (ENNReal.ofReal A_main * G_lo γ +
              ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ +
                  (θ₀ * σ)⁻¹) ^ (1 / σ)) *
                (ENNReal.ofReal (γ ^ (-θ₀)) * A)) +
            ENNReal.ofReal (γ ^ lam) *
              (ENNReal.ofReal A_main *
                (∫⁻ s in Ici γ,
                  (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^
                  (1 / σ) +
              ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                (((1 - θ₁) * σ)⁻¹ +
                  (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
                (ENNReal.ofReal (γ ^ (-θ₁)) * A)) :=
            add_le_add hM₀_le (mul_le_mul_of_nonneg_left hM₁_le zero_le)
        _ = ENNReal.ofReal A_main * G_lo γ +
              ENNReal.ofReal A_mid * (ENNReal.ofReal (γ ^ (-θ₀)) * A) +
              ENNReal.ofReal A_main * G_hi γ := by
            have h1 : ENNReal.ofReal (γ ^ lam) *
                (ENNReal.ofReal A_main *
                  (∫⁻ s in Ici γ,
                    (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ
                    ∂TauCeti.multHaar) ^ (1 / σ)) =
                ENNReal.ofReal A_main * G_hi γ := by
              dsimp only [G_hi]
              ring
            have h2 : ENNReal.ofReal (γ ^ lam) *
                (ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                  (((1 - θ₁) * σ)⁻¹ +
                    (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
                  (ENNReal.ofReal (γ ^ (-θ₁)) * A)) =
                ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                  (((1 - θ₁) * σ)⁻¹ +
                    (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
                  (ENNReal.ofReal (γ ^ (-θ₀)) * A) := by
              rw [mul_left_comm (ENNReal.ofReal (γ ^ lam)),
                ← mul_assoc (ENNReal.ofReal (γ ^ lam)), hpow_γ]
            have h3 : ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ +
                  (θ₀ * σ)⁻¹) ^ (1 / σ)) *
                (ENNReal.ofReal (γ ^ (-θ₀)) * A) +
              ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                (((1 - θ₁) * σ)⁻¹ +
                  (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
                (ENNReal.ofReal (γ ^ (-θ₀)) * A) =
              ENNReal.ofReal A_mid * (ENNReal.ofReal (γ ^ (-θ₀)) * A) := by
              rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              dsimp only [A_mid]
              ring_nf
            rw [mul_add (ENNReal.ofReal (γ ^ lam)), h1, h2]
            calc (ENNReal.ofReal A_main * G_lo γ +
                  ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                    ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ +
                      (θ₀ * σ)⁻¹) ^ (1 / σ)) *
                    (ENNReal.ofReal (γ ^ (-θ₀)) * A)) +
                (ENNReal.ofReal A_main * G_hi γ +
                  ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                    (((1 - θ₁) * σ)⁻¹ +
                      (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
                    (ENNReal.ofReal (γ ^ (-θ₀)) * A))
                = ENNReal.ofReal A_main * G_lo γ +
                    (ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                      ((2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * ((1 - θ₀) * σ)⁻¹ +
                        (θ₀ * σ)⁻¹) ^ (1 / σ)) *
                      (ENNReal.ofReal (γ ^ (-θ₀)) * A) +
                    ENNReal.ofReal ((2 : ℝ) ^ max (1 / σ - 1) 0 *
                      (((1 - θ₁) * σ)⁻¹ +
                        (2 : ℝ) ^ max (σ - 1) 0 * κ ^ σ * (θ₁ * σ)⁻¹) ^ (1 / σ)) *
                      (ENNReal.ofReal (γ ^ (-θ₀)) * A)) +
                    ENNReal.ofReal A_main * G_hi γ := by ring
              _ = ENNReal.ofReal A_main * G_lo γ +
                    ENNReal.ofReal A_mid * (ENNReal.ofReal (γ ^ (-θ₀)) * A) +
                    ENNReal.ofReal A_main * G_hi γ := by rw [h3]
        _ = ENNReal.ofReal A_main * G_lo γ +
              ENNReal.ofReal (2 * A_mid) * G_mid γ +
              ENNReal.ofReal A_main * G_hi γ +
              ENNReal.ofReal A_mid * (ENNReal.ofReal (γ ^ (-θ₀)) * δ) := by
            dsimp only [A, G_mid]
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            ring
        _ ≤ ENNReal.ofReal A_main * G_lo γ +
              ENNReal.ofReal (2 * A_mid) * G_mid γ +
              ENNReal.ofReal A_main * G_hi γ + ε := add_le_add_right hε_bound _
  set η : ℝ := (1 - θ) * θ₀ + θ * θ₁
  set H₁ : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal A_main * (ENNReal.ofReal (γ ^ (-(lam * θ))) * G_lo γ)
  set H₂ : ℝ → ℝ≥0∞ := fun γ ↦
    ENNReal.ofReal (2 * A_mid) * (ENNReal.ofReal (γ ^ (-(lam * θ))) * G_mid γ)
  set H₃ : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal A_main * (ENNReal.ofReal (γ ^ (-(lam * θ))) * G_hi γ)
  have hmeas_Glo : Measurable G_lo :=
    (measurable_setLIntegral_Ioc_multHaar (by fun_prop)).pow_const _
  have hmeas_Gmid : Measurable G_mid :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (measurable_eKFunctional N₀ N₁ x)
  have hmeas_Ghi : Measurable G_hi :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_setLIntegral_Ici_multHaar (by fun_prop)).pow_const _)
  have hmeas_H₁ : AEStronglyMeasurable H₁ TauCeti.multHaar :=
    (measurable_const.mul ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      hmeas_Glo)).aestronglyMeasurable
  have hmeas_H₂ : AEStronglyMeasurable H₂ TauCeti.multHaar :=
    (measurable_const.mul ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      hmeas_Gmid)).aestronglyMeasurable
  have hmeas_H₃ : AEStronglyMeasurable H₃ TauCeti.multHaar :=
    (measurable_const.mul ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      hmeas_Ghi)).aestronglyMeasurable
  have h_comp_le : eRealInterpNorm M₀ M₁ θ q x ≤
      ENNReal.ofReal (lam ^ q.toReal⁻¹) * eLpNorm (H₁ + H₂ + H₃) q TauCeti.multHaar := by
    have hmeas_M : AEStronglyMeasurable
        (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-θ)) * eKFunctional M₀ M₁ u x) TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
        (measurable_eKFunctional M₀ M₁ x)).aestronglyMeasurable
    have hrpow := TauCeti.eLpNorm_rpow_multHaar hlam.ne' hq
      (f := fun u : ℝ ↦ ENNReal.ofReal (u ^ (-θ)) * eKFunctional M₀ M₁ u x) hmeas_M
    rw [abs_of_pos hlam] at hrpow
    have h_inv : eLpNorm (fun u : ℝ ↦ ENNReal.ofReal (u ^ (-θ)) * eKFunctional M₀ M₁ u x) q
        TauCeti.multHaar = ENNReal.ofReal (lam ^ q.toReal⁻¹) *
          eLpNorm (fun t : ℝ ↦ ENNReal.ofReal ((t ^ lam) ^ (-θ)) * eKFunctional M₀ M₁ (t ^ lam) x)
            q TauCeti.multHaar := by
      rw [hrpow, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
        ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hmeas_M_comp : AEStronglyMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal ((t ^ lam) ^ (-θ)) * eKFunctional M₀ M₁ (t ^ lam) x)
        TauCeti.multHaar :=
      (by fun_prop : Measurable fun t : ℝ ↦
        ENNReal.ofReal ((t ^ lam) ^ (-θ)) * eKFunctional M₀ M₁ (t ^ lam) x).aestronglyMeasurable
    rw [eRealInterpNorm_def, h_inv]
    refine mul_le_mul_of_nonneg_left (eLpNorm_mono_eNorm_ae hmeas_M_comp ?_) zero_le
    filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
    simp only [eNorm_eq_self, Pi.add_apply]
    have hpow_θ : ((γ ^ lam) ^ (-θ)) = γ ^ (-(lam * θ)) := by
      rw [← Real.rpow_mul hγ.le, mul_neg]
    rw [hpow_θ]
    calc ENNReal.ofReal (γ ^ (-(lam * θ))) * eKFunctional M₀ M₁ (γ ^ lam) x
        ≤ ENNReal.ofReal (γ ^ (-(lam * θ))) *
            (ENNReal.ofReal A_main * G_lo γ +
              ENNReal.ofReal (2 * A_mid) * G_mid γ +
              ENNReal.ofReal A_main * G_hi γ) :=
          mul_le_mul_of_nonneg_left (hK_pt γ hγ) zero_le
      _ = H₁ γ + H₂ γ + H₃ γ := by
          dsimp only [H₁, H₂, H₃]
          ring
  set Q := netQuasiConst q
  have hQ_pos : 0 < Q := zero_lt_one.trans_le (one_le_netQuasiConst hq)
  have h_split : eLpNorm (H₁ + H₂ + H₃) q TauCeti.multHaar ≤
      ENNReal.ofReal Q * eLpNorm H₁ q TauCeti.multHaar +
        ENNReal.ofReal (Q ^ 2) *
          (eLpNorm H₂ q TauCeti.multHaar + eLpNorm H₃ q TauCeti.multHaar) := by
    calc eLpNorm (H₁ + H₂ + H₃) q TauCeti.multHaar
        ≤ ENNReal.ofReal Q * (eLpNorm H₁ q TauCeti.multHaar +
            eLpNorm (H₂ + H₃) q TauCeti.multHaar) := by
          rw [add_assoc]
          exact eLpNorm_add_quasi_le hmeas_H₁ (hmeas_H₂.add hmeas_H₃) hq
      _ ≤ ENNReal.ofReal Q * (eLpNorm H₁ q TauCeti.multHaar +
            ENNReal.ofReal Q *
              (eLpNorm H₂ q TauCeti.multHaar + eLpNorm H₃ q TauCeti.multHaar)) := by
          gcongr
          exact eLpNorm_add_quasi_le hmeas_H₂ hmeas_H₃ hq
      _ = ENNReal.ofReal Q * eLpNorm H₁ q TauCeti.multHaar +
            ENNReal.ofReal (Q ^ 2) *
              (eLpNorm H₂ q TauCeti.multHaar + eLpNorm H₃ q TauCeti.multHaar) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hQ_pos.le, sq]
  have hH₁_le : eLpNorm H₁ q TauCeti.multHaar ≤
      ENNReal.ofReal (A_main * (lam * θ * σ) ^ (-(1 / σ))) *
        eRealInterpNorm N₀ N₁ η q x := by
    have hmeas_rhs1 : AEStronglyMeasurable (fun γ : ℝ ↦
        ENNReal.ofReal (γ ^ (-(lam * θ))) * (∫⁻ s in Ioc (0 : ℝ) γ,
          (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^
          (1 / σ)) TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable.mul
        ((measurable_setLIntegral_Ioc_multHaar (by fun_prop)).pow_const
          _).aemeasurable).aestronglyMeasurable
    have hH₁_eq : H₁ = fun γ : ℝ ↦ ENNReal.ofReal A_main *
        (ENNReal.ofReal (γ ^ (-(lam * θ))) * (∫⁻ s in Ioc (0 : ℝ) γ,
          (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^
          (1 / σ)) := rfl
    rw [hH₁_eq, eLpNorm_ennreal_const_mul' (ENNReal.ofReal A_main) hmeas_rhs1 q]
    have hhardy :=
      eLpNorm_rpow_neg_mul_setLIntegral_Ioc_rpow_le hq (mul_pos hlam hθ.1) hσ h2σq
        (F := fun s : ℝ ↦ ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x) (by fun_prop)
    have hR_congr : (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(lam * θ))) *
        (ENNReal.ofReal (s ^ (-θ₀)) * eKFunctional N₀ N₁ s x)) =ᵐ[TauCeti.multHaar]
        fun s : ℝ ↦ ENNReal.ofReal (s ^ (-η)) * eKFunctional N₀ N₁ s x := by
      filter_upwards [TauCeti.ae_pos_multHaar] with s hs
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
        show -(lam * θ) + -θ₀ = -η by dsimp only [η, lam]; ring]
    rw [eLpNorm_congr_ae hR_congr, ← eRealInterpNorm_def] at hhardy
    refine (mul_le_mul_of_nonneg_left hhardy zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA_main_pos.le]
  have hH₂_le : eLpNorm H₂ q TauCeti.multHaar ≤
      ENNReal.ofReal (2 * A_mid) * eRealInterpNorm N₀ N₁ η q x := by
    have hcongr : H₂ =ᵐ[TauCeti.multHaar] fun γ : ℝ ↦ ENNReal.ofReal (2 * A_mid) *
        (ENNReal.ofReal (γ ^ (-η)) * eKFunctional N₀ N₁ γ x) := by
      filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
      dsimp only [H₂, G_mid]
      rw [← mul_assoc (ENNReal.ofReal (γ ^ (-(lam * θ)))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _), ← Real.rpow_add hγ,
        show -(lam * θ) + -θ₀ = -η by dsimp only [η, lam]; ring]
    rw [eLpNorm_congr_ae hcongr, eLpNorm_ennreal_const_mul' (ENNReal.ofReal (2 * A_mid))
      ((by fun_prop : Measurable fun γ : ℝ ↦ ENNReal.ofReal (γ ^ (-η)) *
        eKFunctional N₀ N₁ γ x).aestronglyMeasurable) q, ← eRealInterpNorm_def]
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hH₃_le : eLpNorm H₃ q TauCeti.multHaar ≤
      ENNReal.ofReal (A_main * (lam * (1 - θ) * σ) ^ (-(1 / σ))) *
        eRealInterpNorm N₀ N₁ η q x := by
    have hcongr : H₃ =ᵐ[TauCeti.multHaar] fun γ : ℝ ↦ ENNReal.ofReal A_main *
        (ENNReal.ofReal (γ ^ (lam * (1 - θ))) * (∫⁻ s in Ici γ,
          (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^
          (1 / σ)) := by
      filter_upwards [TauCeti.ae_pos_multHaar] with γ hγ
      dsimp only [H₃, G_hi]
      rw [← mul_assoc (ENNReal.ofReal (γ ^ (-(lam * θ)))),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ.le _), ← Real.rpow_add hγ,
        show -(lam * θ) + lam = lam * (1 - θ) by ring]
    have hmeas_rhs3 : AEStronglyMeasurable (fun γ : ℝ ↦
        ENNReal.ofReal (γ ^ (lam * (1 - θ))) * (∫⁻ s in Ici γ,
          (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) ^ σ ∂TauCeti.multHaar) ^
          (1 / σ)) TauCeti.multHaar :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable.mul
        ((measurable_setLIntegral_Ici_multHaar (by fun_prop)).pow_const
          _).aemeasurable).aestronglyMeasurable
    rw [eLpNorm_congr_ae hcongr, eLpNorm_ennreal_const_mul' (ENNReal.ofReal A_main) hmeas_rhs3 q]
    have hhardy := eLpNorm_rpow_mul_setLIntegral_Ici_rpow_le hq (mul_pos hlam h1θ)
      hσ h2σq (F := fun s : ℝ ↦ ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x) (by fun_prop)
    have hR_congr : (fun s : ℝ ↦ ENNReal.ofReal (s ^ (lam * (1 - θ))) *
        (ENNReal.ofReal (s ^ (-θ₁)) * eKFunctional N₀ N₁ s x)) =ᵐ[TauCeti.multHaar]
        fun s : ℝ ↦ ENNReal.ofReal (s ^ (-η)) * eKFunctional N₀ N₁ s x := by
      filter_upwards [TauCeti.ae_pos_multHaar] with s hs
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
        show lam * (1 - θ) + -θ₁ = -η by dsimp only [η, lam]; ring]
    rw [eLpNorm_congr_ae hR_congr, ← eRealInterpNorm_def] at hhardy
    refine (mul_le_mul_of_nonneg_left hhardy zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA_main_pos.le]
  have hθ_pos : 0 < θ := hθ.1
  calc eRealInterpNorm (eRealInterpNorm N₀ N₁ θ₀ q₀) (eRealInterpNorm N₀ N₁ θ₁ q₁) θ q x
      ≤ ENNReal.ofReal C_end *
          (ENNReal.ofReal (lam ^ q.toReal⁻¹) * eLpNorm (H₁ + H₂ + H₃) q TauCeti.multHaar) :=
        hM_mono.trans (mul_le_mul_of_nonneg_left h_comp_le zero_le)
    _ ≤ ENNReal.ofReal C_end * (ENNReal.ofReal (lam ^ q.toReal⁻¹) *
          (ENNReal.ofReal Q * eLpNorm H₁ q TauCeti.multHaar +
            ENNReal.ofReal (Q ^ 2) *
              (eLpNorm H₂ q TauCeti.multHaar + eLpNorm H₃ q TauCeti.multHaar))) := by
        gcongr
    _ ≤ ENNReal.ofReal C_end * (ENNReal.ofReal (lam ^ q.toReal⁻¹) *
          (ENNReal.ofReal Q * (ENNReal.ofReal (A_main * (lam * θ * σ) ^ (-(1 / σ))) *
            eRealInterpNorm N₀ N₁ η q x) +
            ENNReal.ofReal (Q ^ 2) *
              (ENNReal.ofReal (2 * A_mid) * eRealInterpNorm N₀ N₁ η q x +
                ENNReal.ofReal (A_main * (lam * (1 - θ) * σ) ^ (-(1 / σ))) *
                  eRealInterpNorm N₀ N₁ η q x))) := by
        gcongr
    _ = ENNReal.ofReal (netReiterateConst κ θ₀ θ₁ θ q₀ q₁ q) *
          eRealInterpNorm N₀ N₁ η q x := by
        set C_h0 := (lam * θ * σ) ^ (-(1 / σ))
        set C_h1 := (lam * (1 - θ) * σ) ^ (-(1 / σ))
        have : 0 < C_h0 := Real.rpow_pos_of_pos (by positivity) _
        have : 0 < C_h1 := Real.rpow_pos_of_pos (by positivity) _
        have h1 : ENNReal.ofReal Q *
            (ENNReal.ofReal (A_main * C_h0) * eRealInterpNorm N₀ N₁ η q x) =
            ENNReal.ofReal (Q * (A_main * C_h0)) * eRealInterpNorm N₀ N₁ η q x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hQ_pos.le]
        have h2 : ENNReal.ofReal (Q ^ 2) *
            (ENNReal.ofReal (2 * A_mid) * eRealInterpNorm N₀ N₁ η q x +
              ENNReal.ofReal (A_main * C_h1) * eRealInterpNorm N₀ N₁ η q x) =
            ENNReal.ofReal (Q ^ 2 * (2 * A_mid + A_main * C_h1)) *
              eRealInterpNorm N₀ N₁ η q x := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (sq_nonneg Q)]
        rw [h1, h2, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← mul_assoc (ENNReal.ofReal (lam ^ q.toReal⁻¹)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
          ← mul_assoc (ENNReal.ofReal C_end),
          ← ENNReal.ofReal_mul hC_end_pos.le, ← mul_assoc C_end]
        congr 2

end Reiteration

end

end PaperLib.MeasureTheory
