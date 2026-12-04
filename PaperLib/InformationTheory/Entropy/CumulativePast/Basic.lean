module

public import PaperLib.Statistics.Survival.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Fractional Generalized Cumulative Past Entropy: Core Theory and Limits

Weighted fractional generalized cumulative past entropy (WFGCPE) on `ℝ`, its dual cumulative
residual entropy, normalized WFGCPE, dynamic past-lifetime WFGCPE, mean remaining past score,
basic invariance/nonnegativity properties, expectation representation and convexity of the mean
remaining past score, and fractional-order limits as `γ → 0⁺` and `γ → 1`.

## Main declarations

- `InformationTheory.supportInterval`: positive support interval
  `{x | 0 < x ∧ ENNReal.ofReal x < s}`.
- `InformationTheory.weightedFracCumPastEntropy`, `InformationTheory.cumPastEntropy`,
  `InformationTheory.weightedCumPastEntropy`, `InformationTheory.weightedFracCumResEntropy`,
  `InformationTheory.normWeightedFracCumPastEntropy`, `InformationTheory.meanRemainingPastScore`,
  `InformationTheory.dynamicWeightedFracCumPastEntropy`.
- `InformationTheory.weightedFracCumPastEntropy_nonneg`,
  `InformationTheory.weightedFracCumPastEntropy_dirac`,
  `InformationTheory.weightedFracCumPastEntropy_eq_of_measure_Ioi_eq_zero`,
  `InformationTheory.dynamicWeightedFracCumPastEntropy_eq_weightedFracCumPastEntropy_cond`,
  `InformationTheory.weightedFracCumPastEntropy_map_affine`.
- `InformationTheory.weightedFracCumPastEntropy_eq_integral_meanRemainingPastScore`,
  `InformationTheory.antitoneOn_meanRemainingPastScore`,
  `InformationTheory.convexOn_meanRemainingPastScore`.
- `InformationTheory.tendsto_weightedFracCumPastEntropy_nhdsGT_zero_of_finite`,
  `InformationTheory.setIntegral_mul_cdf_Ioo_eq_sub_integral`,
  `InformationTheory.tendsto_lintegral_weightedFracCumPastEntropy_nhdsGT_zero`,
  `InformationTheory.tendsto_weightedFracCumPastEntropy_one`,
  `InformationTheory.tendsto_normWeightedFracCumPastEntropy_nhdsGT_zero`,
  `InformationTheory.tendsto_normWeightedFracCumPastEntropy_one`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InformationTheory

/-! ### 1. Core Definitions and Basic Properties -/

section CoreDefs

/-- The positive support interval $(0, s) \subseteq \mathbb{R}$ parameterized by an extended
nonnegative horizon $s \in [0, \infty]$. -/
def supportInterval (s : ℝ≥0∞) : Set ℝ :=
  {x : ℝ | 0 < x ∧ ENNReal.ofReal x < s}

/-- Definitional unfolding of `InformationTheory.supportInterval`. -/
lemma supportInterval_def (s : ℝ≥0∞) :
    supportInterval s = {x : ℝ | 0 < x ∧ ENNReal.ofReal x < s} := rfl

/-- Membership characterization for `InformationTheory.supportInterval`. -/
lemma mem_supportInterval_iff (s : ℝ≥0∞) (x : ℝ) :
    x ∈ supportInterval s ↔ 0 < x ∧ ENNReal.ofReal x < s := Iff.rfl

/-- At infinite horizon `s = ⊤`, `supportInterval ⊤` is the open positive half-line `(0, ∞)`. -/
@[simp]
theorem supportInterval_top : supportInterval ⊤ = Set.Ioi (0 : ℝ) := by
  ext x
  simp [supportInterval_def, ENNReal.ofReal_lt_top]

/-- At zero horizon `s = 0`, `supportInterval 0` is empty. -/
@[simp]
theorem supportInterval_zero : supportInterval 0 = ∅ := by
  ext x
  simp [supportInterval_def]

/-- For `0 < b`, `supportInterval (ENNReal.ofReal b)` is the open interval `(0, b)`. -/
theorem supportInterval_ofReal_of_pos {b : ℝ} (hb : 0 < b) :
    supportInterval (ENNReal.ofReal b) = Set.Ioo (0 : ℝ) b := by
  ext x
  simp only [mem_supportInterval_iff, Set.mem_Ioo]
  exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, (ENNReal.ofReal_lt_ofReal_iff hb).mp hlt⟩,
    fun ⟨hx, hxb⟩ ↦ ⟨hx, (ENNReal.ofReal_lt_ofReal_iff hb).mpr hxb⟩⟩

/-- For `b ≤ 0`, `supportInterval (ENNReal.ofReal b)` is empty. -/
theorem supportInterval_ofReal_of_nonpos {b : ℝ} (hb : b ≤ 0) :
    supportInterval (ENNReal.ofReal b) = ∅ := by
  rw [ENNReal.ofReal_of_nonpos hb, supportInterval_zero]

/-- `supportInterval s` is Borel measurable for every `s : ℝ≥0∞`. -/
theorem measurableSet_supportInterval (s : ℝ≥0∞) : MeasurableSet (supportInterval s) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const)

/-- `supportInterval` is monotone in the horizon `s`. -/
theorem supportInterval_mono {s t : ℝ≥0∞} (hst : s ≤ t) :
    supportInterval s ⊆ supportInterval t :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans_le hst⟩

/-- Weighted fractional generalized cumulative past entropy (WFGCPE) of order `γ` with weight `ψ`
over the positive horizon `supportInterval s`:
$\mathcal{CE}_\psi^\gamma(\mu; s) = \Gamma(\gamma + 1)^{-1}
  \int_{(0, s)} \psi(x)\, F_\mu(x)\, (-\log F_\mu(x))^\gamma\,\mathrm{d}x$. -/
def weightedFracCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  (Real.Gamma (γ + 1))⁻¹ *
    ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ

/-- Definitional unfolding of `InformationTheory.weightedFracCumPastEntropy`. -/
lemma weightedFracCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    weightedFracCumPastEntropy μ ψ γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ := rfl

/-- Unweighted fractional generalized cumulative past entropy (`ψ ≡ 1`). -/
def cumPastEntropy (μ : Measure ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  weightedFracCumPastEntropy μ (fun _ ↦ 1) γ s

/-- Definitional unfolding of `InformationTheory.cumPastEntropy`. -/
lemma cumPastEntropy_def (μ : Measure ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    cumPastEntropy μ γ s = weightedFracCumPastEntropy μ (fun _ ↦ 1) γ s := rfl

/-- Weighted cumulative past entropy (order `γ = 1`). -/
def weightedCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (s : ℝ≥0∞) : ℝ :=
  weightedFracCumPastEntropy μ ψ 1 s

/-- Definitional unfolding of `InformationTheory.weightedCumPastEntropy`. -/
lemma weightedCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (s : ℝ≥0∞) :
    weightedCumPastEntropy μ ψ s = weightedFracCumPastEntropy μ ψ 1 s := rfl

/-- At `γ = 1`, `Γ(2)⁻¹ = 1`, so `weightedCumPastEntropy` simplifies to the unscaled integral. -/
theorem weightedCumPastEntropy_eq (μ : Measure ℝ) (ψ : ℝ → ℝ) (s : ℝ≥0∞) :
    weightedCumPastEntropy μ ψ s =
      ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) := by
  rw [weightedCumPastEntropy_def, weightedFracCumPastEntropy_def, one_add_one_eq_two,
    show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  congr 1
  ext x
  rw [Real.rpow_one]

/-- Dual weighted fractional generalized cumulative residual entropy (WFGCRE):
$\Gamma(\gamma + 1)^{-1} \int_{(0, s)} \psi(x)\, S_\mu(x)\, (-\log S_\mu(x))^\gamma\,
\mathrm{d}x$. -/
def weightedFracCumResEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  (Real.Gamma (γ + 1))⁻¹ *
    ∫ x in supportInterval s,
      ψ x * ProbabilityTheory.survivalFun μ x * (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ

/-- Definitional unfolding of `InformationTheory.weightedFracCumResEntropy`. -/
lemma weightedFracCumResEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    weightedFracCumResEntropy μ ψ γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s,
          ψ x * ProbabilityTheory.survivalFun μ x *
            (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ := rfl

/-- Normalized weighted fractional generalized cumulative past entropy:
$\mathcal{CE}_\psi^\gamma(\mu; s) / (\mathcal{CE}_\psi^1(\mu; s))^\gamma$. -/
def normWeightedFracCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  weightedFracCumPastEntropy μ ψ γ s / (weightedCumPastEntropy μ ψ s) ^ γ

/-- Definitional unfolding of `InformationTheory.normWeightedFracCumPastEntropy`. -/
lemma normWeightedFracCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    normWeightedFracCumPastEntropy μ ψ γ s =
      weightedFracCumPastEntropy μ ψ γ s / (weightedCumPastEntropy μ ψ s) ^ γ := rfl

/-- Mean remaining past-entropy score at threshold `u`:
$\Gamma(\gamma + 1)^{-1} \int_{(0, s) \cap (u, \infty)} \psi(x)\,(-\log F_\mu(x))^\gamma\,
\mathrm{d}x$. -/
def meanRemainingPastScore (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) (u : ℝ) : ℝ :=
  (Real.Gamma (γ + 1))⁻¹ *
    ∫ x in supportInterval s ∩ Set.Ioi u, ψ x * (-Real.log (cdf μ x)) ^ γ

/-- Definitional unfolding of `InformationTheory.meanRemainingPastScore`. -/
lemma meanRemainingPastScore_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) (u : ℝ) :
    meanRemainingPastScore μ ψ γ s u =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s ∩ Set.Ioi u, ψ x * (-Real.log (cdf μ x)) ^ γ := rfl

/-- Dynamic weighted fractional generalized cumulative past entropy up to inspection time `t`:
$\Gamma(\gamma + 1)^{-1} \int_{(0, t)} \psi(x)\,\frac{F_\mu(x)}{F_\mu(t)}\,
\left(-\log \frac{F_\mu(x)}{F_\mu(t)}\right)^\gamma\,\mathrm{d}x$. -/
def dynamicWeightedFracCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (γ + 1))⁻¹ *
    ∫ x in Set.Ioo (0 : ℝ) t,
      ψ x * (cdf μ x / cdf μ t) * (-Real.log (cdf μ x / cdf μ t)) ^ γ

/-- Definitional unfolding of `InformationTheory.dynamicWeightedFracCumPastEntropy`. -/
lemma dynamicWeightedFracCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (t : ℝ) :
    dynamicWeightedFracCumPastEntropy μ ψ γ t =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) t,
          ψ x * (cdf μ x / cdf μ t) * (-Real.log (cdf μ x / cdf μ t)) ^ γ := rfl

end CoreDefs

section BasicProperties

lemma neg_log_nonneg_of_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ -Real.log u :=
  neg_nonneg.mpr (Real.log_nonpos hu0 hu1)

lemma neg_log_cdf_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ -Real.log (cdf μ x) :=
  neg_log_nonneg_of_Icc (cdf_nonneg μ x) (cdf_le_one μ x)

lemma neg_log_survivalFun_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ -Real.log (ProbabilityTheory.survivalFun μ x) :=
  neg_log_nonneg_of_Icc (survivalFun_nonneg μ x) (survivalFun_le_one μ x)

/-- Nonnegativity of `weightedFracCumPastEntropy` for `-1 < γ` and `ψ ≥ 0` on
`supportInterval s`. -/
theorem weightedFracCumPastEntropy_nonneg {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : -1 < γ) (hψ : ∀ x ∈ supportInterval s, 0 ≤ ψ x) :
    0 ≤ weightedFracCumPastEntropy μ ψ γ s := by
  rw [weightedFracCumPastEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) ?_
  refine setIntegral_nonneg (measurableSet_supportInterval s) fun x hx ↦ ?_
  exact mul_nonneg (mul_nonneg (hψ x hx) (cdf_nonneg μ x))
    (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ)

/-- Nonnegativity of unweighted `cumPastEntropy` for `-1 < γ`. -/
theorem cumPastEntropy_nonneg (μ : Measure ℝ) {γ : ℝ} (hγ : -1 < γ) (s : ℝ≥0∞) :
    0 ≤ cumPastEntropy μ γ s :=
  weightedFracCumPastEntropy_nonneg hγ fun _ _ ↦ zero_le_one

/-- Nonnegativity of `weightedFracCumResEntropy` for `-1 < γ` and `ψ ≥ 0` on
`supportInterval s`. -/
theorem weightedFracCumResEntropy_nonneg {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : -1 < γ) (hψ : ∀ x ∈ supportInterval s, 0 ≤ ψ x) :
    0 ≤ weightedFracCumResEntropy μ ψ γ s := by
  rw [weightedFracCumResEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) ?_
  refine setIntegral_nonneg (measurableSet_supportInterval s) fun x hx ↦ ?_
  exact mul_nonneg (mul_nonneg (hψ x hx) (survivalFun_nonneg μ x))
    (Real.rpow_nonneg (neg_log_survivalFun_nonneg μ x) γ)

/-- For any `γ > 0`, `weightedFracCumPastEntropy` vanishes on every Dirac point mass
`Measure.dirac c`. -/
@[simp]
theorem weightedFracCumPastEntropy_dirac (c : ℝ) (ψ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (s : ℝ≥0∞) :
    weightedFracCumPastEntropy (Measure.dirac c) ψ γ s = 0 := by
  rw [weightedFracCumPastEntropy_def]
  have hzero : ∀ x : ℝ,
      ψ x * cdf (Measure.dirac c) x * (-Real.log (cdf (Measure.dirac c) x)) ^ γ = 0 := by
    intro x
    have hcdf : cdf (Measure.dirac c) x = if c ≤ x then 1 else 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      split_ifs with h <;> simp [h]
    rw [hcdf]
    split_ifs <;> simp [Real.zero_rpow hγ.ne']
  simp_rw [hzero, integral_zero, mul_zero]

/-- Truncation invariance: if `μ (Set.Ioi b) = 0`, `ENNReal.ofReal b ≤ s`, and `γ ≠ 0`, then
`weightedFracCumPastEntropy μ ψ γ s` equals its truncation to `ENNReal.ofReal b`. -/
theorem weightedFracCumPastEntropy_eq_of_measure_Ioi_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {b : ℝ} (hb : μ (Set.Ioi b) = 0) (ψ : ℝ → ℝ) {γ : ℝ}
    (hγ : γ ≠ 0) {s : ℝ≥0∞} (hbs : ENNReal.ofReal b ≤ s) :
    weightedFracCumPastEntropy μ ψ γ s =
      weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b) := by
  rw [weightedFracCumPastEntropy_def, weightedFracCumPastEntropy_def]
  congr 1
  set f : ℝ → ℝ := fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ
  have hsub : supportInterval (ENNReal.ofReal b) ⊆ supportInterval s := supportInterval_mono hbs
  have hvanish : ∀ x, b < x → f x = 0 := by
    intro x hbx
    have hμx : μ (Set.Ioi x) = 0 := measure_mono_null (Set.Ioi_subset_Ioi hbx.le) hb
    have hcdf1 : cdf μ x = 1 := by
      have hreal : 1 - cdf μ x = μ.real (Set.Ioi x) :=
        (Measure.measureReal_Ioi_eq_one_sub_cdf μ x).symm
      rw [measureReal_def, hμx, ENNReal.toReal_zero] at hreal
      linarith
    simp [f, hcdf1, Real.zero_rpow hγ]
  have hae : (supportInterval s).indicator f =ᵐ[volume]
      (supportInterval (ENNReal.ofReal b)).indicator f := by
    filter_upwards [(Set.countable_singleton b).ae_notMem volume] with x hxb
    by_cases hmem : x ∈ supportInterval (ENNReal.ofReal b)
    · rw [Set.indicator_of_mem (hsub hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hmems : x ∈ supportInterval s
      · rw [Set.indicator_of_mem hmems]
        have hle : b ≤ x := by
          by_contra! hlt
          have hbpos : 0 < b := hmems.1.trans hlt
          exact hmem ⟨hmems.1, (ENNReal.ofReal_lt_ofReal_iff hbpos).mpr hlt⟩
        exact hvanish x (lt_of_le_of_ne hle (Ne.symm hxb))
      · rw [Set.indicator_of_notMem hmems]
  rw [← integral_indicator (measurableSet_supportInterval s),
    ← integral_indicator (measurableSet_supportInterval (ENNReal.ofReal b)),
    integral_congr_ae hae]

/-- Infinite-horizon truncation invariance: if `μ (Set.Ioi b) = 0`, `ENNReal.ofReal b ≤ s`, and
`γ ≠ 0`, then `weightedFracCumPastEntropy μ ψ γ s = weightedFracCumPastEntropy μ ψ γ ⊤`. -/
theorem weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {b : ℝ} (hb : μ (Set.Ioi b) = 0) (ψ : ℝ → ℝ) {γ : ℝ}
    (hγ : γ ≠ 0) {s : ℝ≥0∞} (hbs : ENNReal.ofReal b ≤ s) :
    weightedFracCumPastEntropy μ ψ γ s = weightedFracCumPastEntropy μ ψ γ ⊤ :=
  (weightedFracCumPastEntropy_eq_of_measure_Ioi_eq_zero hb ψ hγ hbs).trans
    (weightedFracCumPastEntropy_eq_of_measure_Ioi_eq_zero hb ψ hγ le_top).symm

/-- Conditional-law representation of `dynamicWeightedFracCumPastEntropy`: for `0 < t` and
`0 < cdf μ t`, `dynamicWeightedFracCumPastEntropy μ ψ γ t` equals the WFGCPE of the conditioned
past-lifetime law `cond μ (Set.Iic t)` on `(0, t)`. -/
theorem dynamicWeightedFracCumPastEntropy_eq_weightedFracCumPastEntropy_cond {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ψ : ℝ → ℝ) (γ : ℝ) {t : ℝ} (ht : 0 < t)
    (hcdf : 0 < cdf μ t) :
    dynamicWeightedFracCumPastEntropy μ ψ γ t =
      weightedFracCumPastEntropy (cond μ (Set.Iic t)) ψ γ (ENNReal.ofReal t) := by
  have hμt : μ (Set.Iic t) ≠ 0 := by
    intro h0
    have hr : cdf μ t = 0 := by simp [cdf_eq_real, Measure.real, h0]
    exact hcdf.ne' hr
  let _ : IsProbabilityMeasure (cond μ (Set.Iic t)) := cond_isProbabilityMeasure hμt
  rw [dynamicWeightedFracCumPastEntropy_def, weightedFracCumPastEntropy_def,
    supportInterval_ofReal_of_pos ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hcond : cdf (cond μ (Set.Iic t)) x = cdf μ x / cdf μ t := by
    rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, measureReal_def,
      cond_apply' measurableSet_Iic, Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hx.2.le),
      ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]
  rw [hcond]

/-- Infinite-horizon conditional-law identity for `dynamicWeightedFracCumPastEntropy` when
`γ ≠ 0`. -/
theorem dynamicWeightedFracCumPastEntropy_eq_weightedFracCumPastEntropy_cond_top {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ψ : ℝ → ℝ) {γ : ℝ} (hγ : γ ≠ 0) {t : ℝ} (ht : 0 < t)
    (hcdf : 0 < cdf μ t) :
    dynamicWeightedFracCumPastEntropy μ ψ γ t =
      weightedFracCumPastEntropy (cond μ (Set.Iic t)) ψ γ ⊤ := by
  have hμt : μ (Set.Iic t) ≠ 0 := by
    intro h0
    have hr : cdf μ t = 0 := by simp [cdf_eq_real, Measure.real, h0]
    exact hcdf.ne' hr
  let _ : IsProbabilityMeasure (cond μ (Set.Iic t)) := cond_isProbabilityMeasure hμt
  have hIoi : cond μ (Set.Iic t) (Set.Ioi t) = 0 := by
    have hemp : Set.Iic t ∩ Set.Ioi t = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      not_lt_of_ge hx.1 hx.2
    rw [cond_apply measurableSet_Iic, hemp, measure_empty, mul_zero]
  rw [dynamicWeightedFracCumPastEntropy_eq_weightedFracCumPastEntropy_cond ψ γ ht hcdf]
  exact weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero hIoi ψ hγ le_rfl

private lemma cdf_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (b y : ℝ) : cdf (μ.map fun x ↦ a * x + b) y = cdf μ ((y - b) / a) := by
  have hm : Measurable (fun x : ℝ ↦ a * x + b) := (measurable_const_mul a).add_const b
  let _ : IsProbabilityMeasure (μ.map fun x ↦ a * x + b) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [Measure.cdf_map μ _ hm.aemeasurable, cdf_eq_real]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact ⟨fun h ↦ (le_div_iff₀ ha).mpr (by linarith), fun h ↦ by
    have := (le_div_iff₀ ha).mp h; linarith⟩

/-- Affine scaling identity for `weightedFracCumPastEntropy` under `x ↦ a * x + b` (`0 < a`,
`0 ≤ b`) for a probability measure on `[0, ∞)` at infinite horizon `s = ⊤`. -/
theorem weightedFracCumPastEntropy_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (ψ : ℝ → ℝ) (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    weightedFracCumPastEntropy (μ.map fun x ↦ a * x + b) ψ γ ⊤ =
      a * weightedFracCumPastEntropy μ (fun x ↦ ψ (a * x + b)) γ ⊤ := by
  rw [weightedFracCumPastEntropy_def, weightedFracCumPastEntropy_def, supportInterval_top,
    mul_left_comm]
  congr 1
  set g : ℝ → ℝ := fun x ↦ cdf μ x * (-Real.log (cdf μ x)) ^ γ
  have hind : (Set.Ioi (0 : ℝ)).indicator
      (fun y ↦ ψ y * cdf (μ.map fun x ↦ a * x + b) y *
        (-Real.log (cdf (μ.map fun x ↦ a * x + b) y)) ^ γ) =ᵐ[volume]
      fun y ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ ψ (a * x + b) * g x) ((y - b) / a) := by
    filter_upwards [(Set.countable_singleton b).ae_notMem volume] with y hyb
    simp only [Set.indicator_apply, cdf_map_affine ha b y]
    rcases lt_or_gt_of_ne hyb with hy_lt | hy_gt
    · have hy_div : (y - b) / a < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy_lt) ha
      have hcdf0 : cdf μ ((y - b) / a) = 0 :=
        Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 hy_div
      have hnmem : (y - b) / a ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hy_div.le
      simp [hnmem, hcdf0]
    · have hy0 : 0 < y := hb.trans_lt hy_gt
      have hy_div : 0 < (y - b) / a := div_pos (sub_pos.mpr hy_gt) ha
      simp [hy0, hy_div, g, mul_assoc, show a * ((y - b) / a) + b = y by field_simp; ring]
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hind,
    ← integral_indicator measurableSet_Ioi]
  set F : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator fun x ↦ ψ (a * x + b) * g x
  have hshift : ∫ y : ℝ, F ((y - b) / a) = ∫ z : ℝ, F (z / a) := by
    simpa [sub_eq_add_neg, add_comm] using
      (integral_add_right_eq_self (fun z : ℝ ↦ F (z / a)) (-b))
  have hscale : ∫ z : ℝ, F (z / a) = a * ∫ x : ℝ, F x := by
    have hinv := Measure.integral_comp_mul_left (g := fun z : ℝ ↦ F (z / a)) a
    rw [abs_inv, abs_of_pos ha, smul_eq_mul] at hinv
    have heq : ∫ x : ℝ, F (a * x / a) = ∫ x : ℝ, F x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [mul_div_cancel_left₀ _ ha.ne'])
    rw [heq] at hinv
    exact ((inv_mul_eq_iff_eq_mul₀ ha.ne').mp hinv.symm)
  rw [hshift, hscale]
  congr 2
  ext x
  simp [F, g, mul_assoc]

/-- Affine scaling specialization for unweighted `cumPastEntropy` at infinite horizon `⊤`. -/
theorem cumPastEntropy_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    cumPastEntropy (μ.map fun x ↦ a * x + b) γ ⊤ = a * cumPastEntropy μ γ ⊤ := by
  simpa [cumPastEntropy_def] using
    weightedFracCumPastEntropy_map_affine h0 (fun _ ↦ 1) γ ha hb

end BasicProperties

/-! ### 2. Expectation Representation and Convexity of `meanRemainingPastScore` -/

section MeanRemainingPastScore

private lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) :
    Integrable f μ :=
  ⟨hf_meas, (hasFiniteIntegral_iff_ofReal hf_nn).mpr hfin⟩

private lemma countable_measure_singleton_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    {x : ℝ | μ {x} ≠ 0}.Countable := by
  have heq : {x : ℝ | μ {x} ≠ 0} = {x : ℝ | ¬ ContinuousAt (cdf μ) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, ne_eq, not_iff_not]
    exact (Measure.continuousAt_cdf_iff μ x).symm
  rw [heq]
  exact (monotone_cdf μ).countable_not_continuousAt

/-- Expectation representation of WFGCPE in terms of `meanRemainingPastScore`:
$\mathcal{CE}_\psi^\gamma(\mu; s) =
  \mathbb{E}_\mu[\mathrm{meanRemainingPastScore}(\mu, \psi, \gamma, s, X)]$
via Tonelli in `ℝ≥0∞` followed by Bochner integration on `ℝ`. -/
theorem weightedFracCumPastEntropy_eq_integral_meanRemainingPastScore {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iic 0) = 0) {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) {s : ℝ≥0∞} (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x) {γ : ℝ}
    (hγ : 0 < γ)
    (hint : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (supportInterval s)) :
    weightedFracCumPastEntropy μ ψ γ s =
      ∫ u in Set.Ioi (0 : ℝ), meanRemainingPastScore μ ψ γ s u ∂μ := by
  classical
  set c : ℝ := (Real.Gamma (γ + 1))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  set f : ℝ → ℝ := fun x ↦
    if x ∈ supportInterval s then c * (ψ x * (-Real.log (cdf μ x)) ^ γ) else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_supportInterval s)
      (measurable_const.mul (hψ_meas.mul
        (((monotone_cdf μ).measurable.log.neg).pow_const γ))) measurable_const
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    split_ifs with hx
    · exact mul_nonneg hc.le (mul_nonneg (hψ_nn x hx)
        (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
    · exact le_rfl
  set K : ℝ → ℝ → ℝ≥0∞ := fun u x ↦ if u < x then ENNReal.ofReal (f x) else 0
  have hK_meas : Measurable (uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hf_meas.comp measurable_snd).ennreal_ofReal measurable_const
  have hton := lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ)) hK_meas.aemeasurable
  have hRHS_eq : (∫⁻ x, ∫⁻ u, K u x ∂μ) =
      ∫⁻ x in supportInterval s,
        ENNReal.ofReal (c * (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)) := by
    have hinner : (fun x : ℝ ↦ ∫⁻ u, K u x ∂μ) =ᵐ[volume]
        (supportInterval s).indicator
          (fun x ↦ ENNReal.ofReal (c * (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))) := by
      filter_upwards [(countable_measure_singleton_ne_zero μ).ae_notMem volume] with x hx0
      have hx0' : μ {x} = 0 := not_not.mp hx0
      have hind : (fun u ↦ K u x) = (Set.Iio x).indicator (fun _ ↦ ENNReal.ofReal (f x)) := by
        ext u; by_cases hu : u < x <;> simp [K, hu]
      rw [hind, lintegral_indicator measurableSet_Iio, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        measure_congr (Iio_ae_eq_Iic' hx0'), ← ofReal_cdf μ x, ← ENNReal.ofReal_mul (hf_nn x)]
      by_cases hxs : x ∈ supportInterval s
      · rw [Set.indicator_of_mem hxs]; dsimp [f]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxs h)]; ring_nf
      · rw [Set.indicator_of_notMem hxs]; dsimp [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxs), zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hinner, lintegral_indicator (measurableSet_supportInterval s)]
  have hRHS_lt : (∫⁻ x, ∫⁻ u, K u x ∂μ) < ⊤ := by
    rw [hRHS_eq]
    have hint_c : IntegrableOn (fun x ↦ c * (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
        (supportInterval s) := hint.const_mul c
    have hnn_c : 0 ≤ᵐ[volume.restrict (supportInterval s)]
        fun x ↦ c * (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) :=
      ae_restrict_of_forall_mem (measurableSet_supportInterval s) fun x hx ↦
        mul_nonneg hc.le (mul_nonneg (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
          (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
    exact (lintegral_ofReal_ne_top_iff_integrable hint_c.aestronglyMeasurable hnn_c).mpr hint_c
      |>.lt_top
  have hLHS_lt : (∫⁻ u, ∫⁻ x, K u x ∂volume ∂μ) < ⊤ := hton ▸ hRHS_lt
  have hae_fin : ∀ᵐ u ∂μ, ∫⁻ x, K u x < ⊤ := ae_lt_top (hK_meas.lintegral_prod_right') hLHS_lt.ne
  have hscore_eq : ∀ u, ENNReal.ofReal (meanRemainingPastScore μ ψ γ s u) =
      if ∫⁻ x, K u x < ⊤ then ∫⁻ x, K u x else 0 := fun u ↦ by
    have hind : (fun x ↦ K u x) =
        (supportInterval s ∩ Set.Ioi u).indicator
          (fun x ↦ ENNReal.ofReal (c * (ψ x * (-Real.log (cdf μ x)) ^ γ))) := by
      ext x
      by_cases hmem : x ∈ supportInterval s ∩ Set.Ioi u
      · have hxu : u < x := hmem.2
        have hxs : x ∈ supportInterval s := hmem.1
        rw [Set.indicator_of_mem hmem]
        dsimp only [K, f]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxu h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hxs h)]
      · rw [Set.indicator_of_notMem hmem]
        by_cases hux : u < x
        · have hxns : x ∉ supportInterval s := fun hs ↦ hmem ⟨hs, hux⟩
          dsimp only [K, f]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hux h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hxns), ENNReal.ofReal_zero]
        · dsimp only [K]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hux)]
    have hnn_sub : 0 ≤ᵐ[volume.restrict (supportInterval s ∩ Set.Ioi u)]
        fun x ↦ c * (ψ x * (-Real.log (cdf μ x)) ^ γ) :=
      ae_restrict_of_forall_mem ((measurableSet_supportInterval s).inter measurableSet_Ioi)
        fun x hx ↦ mul_nonneg hc.le (mul_nonneg (hψ_nn x hx.1)
          (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
    have hmeas_sub : AEStronglyMeasurable (fun x ↦ c * (ψ x * (-Real.log (cdf μ x)) ^ γ))
        (volume.restrict (supportInterval s ∩ Set.Ioi u)) :=
      (measurable_const.mul (hψ_meas.mul
        (((monotone_cdf μ).measurable.log.neg).pow_const γ))).aestronglyMeasurable
    have hlin_eq : ∫⁻ x, K u x =
        ∫⁻ x in supportInterval s ∩ Set.Ioi u,
          ENNReal.ofReal (c * (ψ x * (-Real.log (cdf μ x)) ^ γ)) := by
      rw [hind, lintegral_indicator ((measurableSet_supportInterval s).inter measurableSet_Ioi)]
    rw [meanRemainingPastScore_def, ← integral_const_mul]
    split_ifs with hfin
    · have hint_sub : IntegrableOn (fun x ↦ c * (ψ x * (-Real.log (cdf μ x)) ^ γ))
          (supportInterval s ∩ Set.Ioi u) :=
        (lintegral_ofReal_ne_top_iff_integrable hmeas_sub hnn_sub).mp (hlin_eq ▸ hfin.ne)
      change ENNReal.ofReal (∫ x in supportInterval s ∩ Set.Ioi u,
        c * (ψ x * (-Real.log (cdf μ x)) ^ γ)) = ∫⁻ x, K u x
      rw [ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub, hlin_eq]
    · have hnint : ¬ IntegrableOn (fun x ↦ c * (ψ x * (-Real.log (cdf μ x)) ^ γ))
          (supportInterval s ∩ Set.Ioi u) := fun hi ↦
        hfin (hlin_eq.symm ▸
          ((lintegral_ofReal_ne_top_iff_integrable hmeas_sub hnn_sub).mpr hi).lt_top)
      change ENNReal.ofReal (∫ x in supportInterval s ∩ Set.Ioi u,
        c * (ψ x * (-Real.log (cdf μ x)) ^ γ)) = 0
      rw [integral_undef hnint, ENNReal.ofReal_zero]
  have hscore_toReal : ∀ u, meanRemainingPastScore μ ψ γ s u =
      ((∫⁻ x, K u x).toReal) := fun u ↦ by
    have h0 : 0 ≤ meanRemainingPastScore μ ψ γ s u := by
      rw [meanRemainingPastScore_def]
      exact mul_nonneg hc.le (setIntegral_nonneg
        ((measurableSet_supportInterval s).inter measurableSet_Ioi) fun x hx ↦
          mul_nonneg (hψ_nn x hx.1) (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
    have h := congrArg ENNReal.toReal (hscore_eq u)
    rw [ENNReal.toReal_ofReal h0] at h
    split_ifs at h with hfin
    · exact h
    · have htop : ∫⁻ x, K u x = ⊤ := eq_top_iff.mpr (not_lt.mp hfin)
      simpa [htop] using h
  have hmeas_score : Measurable (meanRemainingPastScore μ ψ γ s) := by
    rw [show meanRemainingPastScore μ ψ γ s = fun u ↦ (∫⁻ x, K u x).toReal from
      funext hscore_toReal]
    exact hK_meas.lintegral_prod_right'.ennreal_toReal
  have hae_ofReal : (fun u ↦ ENNReal.ofReal (meanRemainingPastScore μ ψ γ s u)) =ᵐ[μ]
      fun u ↦ ∫⁻ x, K u x := hae_fin.mono fun u hu ↦ by
    dsimp only; rw [hscore_eq u, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  have hscore_nn : 0 ≤ᵐ[μ] meanRemainingPastScore μ ψ γ s := ae_of_all _ fun u ↦ by
    rw [meanRemainingPastScore_def]
    exact mul_nonneg hc.le (setIntegral_nonneg
      ((measurableSet_supportInterval s).inter measurableSet_Ioi) fun x hx ↦
        mul_nonneg (hψ_nn x hx.1) (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
  have hscore_int : Integrable (meanRemainingPastScore μ ψ γ s) μ := by
    refine integrable_of_lintegral_ofReal_lt_top hmeas_score.aestronglyMeasurable hscore_nn ?_
    rwa [lintegral_congr_ae hae_ofReal]
  have hμ_Iic_eq : ∫ u in Set.Ioi (0 : ℝ), meanRemainingPastScore μ ψ γ s u ∂μ =
      ∫ u, meanRemainingPastScore μ ψ γ s u ∂μ := by
    have hadd := setIntegral_union (μ := μ) (Set.Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl)
      measurableSet_Ioi hscore_int.integrableOn hscore_int.integrableOn
    rw [Set.Iic_union_Ioi, setIntegral_univ,
      setIntegral_measure_zero (f := meanRemainingPastScore μ ψ γ s) hμ0, zero_add] at hadd
    exact hadd.symm
  rw [hμ_Iic_eq]
  have hLHS_real : ∫ u, meanRemainingPastScore μ ψ γ s u ∂μ =
      (∫⁻ u, ∫⁻ x, K u x ∂volume ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hscore_nn hmeas_score.aestronglyMeasurable,
      lintegral_congr_ae hae_ofReal]
  have hRHS_real : weightedFracCumPastEntropy μ ψ γ s = (∫⁻ x, ∫⁻ u, K u x ∂μ).toReal := by
    rw [hRHS_eq]
    have hint_c : IntegrableOn (fun x ↦ c * (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
        (supportInterval s) := hint.const_mul c
    have hnn_c : 0 ≤ᵐ[volume.restrict (supportInterval s)]
        fun x ↦ c * (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) :=
      ae_restrict_of_forall_mem (measurableSet_supportInterval s) fun x hx ↦
        mul_nonneg hc.le (mul_nonneg (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
          (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_c hnn_c, ENNReal.toReal_ofReal]
    · rw [weightedFracCumPastEntropy_def, ← integral_const_mul]
    · exact setIntegral_nonneg (measurableSet_supportInterval s) fun x hx ↦
        mul_nonneg hc.le (mul_nonneg (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
          (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))
  rw [hLHS_real, hton, hRHS_real]

/-- `meanRemainingPastScore` is globally antitone on `ℝ` when `-1 < γ`, `ψ ≥ 0` on
`supportInterval s`, and `ψ * (-log (cdf μ)) ^ γ` is integrable on `supportInterval s`. -/
theorem antitone_meanRemainingPastScore {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : -1 < γ) (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hint : IntegrableOn (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) (supportInterval s)) :
    Antitone (meanRemainingPastScore μ ψ γ s) := by
  intro u₁ u₂ hu
  rw [meanRemainingPastScore_def, meanRemainingPastScore_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  refine setIntegral_mono_set (hint.mono_set Set.inter_subset_left) ?_ ?_
  · refine ae_restrict_of_forall_mem ((measurableSet_supportInterval s).inter measurableSet_Ioi)
      fun x hx ↦ mul_nonneg (hψ_nn x hx.1) (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ)
  · exact Eventually.of_forall (Set.inter_subset_inter_right _ (Set.Ioi_subset_Ioi hu))

/-- `meanRemainingPastScore` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_meanRemainingPastScore {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : -1 < γ) (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hint : IntegrableOn (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) (supportInterval s)) :
    AntitoneOn (meanRemainingPastScore μ ψ γ s) (Set.Ici 0) :=
  (antitone_meanRemainingPastScore hγ hψ_nn hint).antitoneOn _

private lemma convexOn_setIntegral_Ioi_of_antitone {h : ℝ → ℝ}
    (h_anti : AntitoneOn h (Set.Ioi 0)) (hint : IntegrableOn h (Set.Ioi 0)) :
    ConvexOn ℝ (Set.Ici 0) (fun u ↦ ∫ x in Set.Ioi u, h x) := by
  refine ⟨convex_Ici 0, ?_⟩
  have h_ordered : ∀ {u₁ u₂ a b : ℝ}, u₁ ∈ Set.Ici (0 : ℝ) → u₁ ≤ u₂ →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (fun u ↦ ∫ x in Set.Ioi u, h x) (a • u₁ + b • u₂) ≤
        a • (fun u ↦ ∫ x in Set.Ioi u, h x) u₁ + b • (fun u ↦ ∫ x in Set.Ioi u, h x) u₂ := by
    intro u₁ u₂ a b hu₁ hle ha hb hab
    dsimp only
    simp only [smul_eq_mul]
    set G : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi u, h x
    rcases hle.eq_or_lt with rfl | _
    · rw [show a * u₁ + b * u₁ = u₁ by linear_combination u₁ * hab]
      exact le_of_eq (by linear_combination G u₁ * hab.symm)
    set u : ℝ := a * u₁ + b * u₂
    have hau : u - u₁ = b * (u₂ - u₁) := by dsimp [u]; rw [show a = 1 - b by linarith]; ring
    have hbu : u₂ - u = a * (u₂ - u₁) := by dsimp [u]; rw [show b = 1 - a by linarith]; ring
    have hu1_le : u₁ ≤ u := by nlinarith
    have hu_le2 : u ≤ u₂ := by nlinarith
    rcases hu1_le.eq_or_lt with heq1 | hu1_lt
    · have hb0 : b = 0 := by nlinarith
      subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; dsimp [u]
      rw [show 1 * u₁ + 0 * u₂ = u₁ by ring, show 1 * G u₁ + 0 * G u₂ = G u₁ by ring]
    rcases hu_le2.eq_or_lt with heq2 | hu2_lt
    · have ha0 : a = 0 := by nlinarith
      subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; dsimp [u]
      rw [show 0 * u₁ + 1 * u₂ = u₂ by ring, show 0 * G u₁ + 1 * G u₂ = G u₂ by ring]
    have hu_pos : 0 < u := lt_of_le_of_lt hu₁ hu1_lt
    have hint1 : IntegrableOn h (Set.Ioi u₁) := hint.mono_set (Set.Ioi_subset_Ioi hu₁)
    have hintu : IntegrableOn h (Set.Ioi u) := hint.mono_set (Set.Ioi_subset_Ioi hu_pos.le)
    have hint_u1_u : IntegrableOn h (Set.Ioc u₁ u) := hint1.mono_set fun _ hx ↦ hx.1
    have hint_u_u2 : IntegrableOn h (Set.Ioc u u₂) := hintu.mono_set fun _ hx ↦ hx.1
    have hsplit1 : G u₁ - G u = ∫ x in Set.Ioc u₁ u, h x := by
      have hunion : Set.Ioc u₁ u ∪ Set.Ioi u = Set.Ioi u₁ := Set.Ioc_union_Ioi_eq_Ioi hu1_lt.le
      have hdisj : Disjoint (Set.Ioc u₁ u) (Set.Ioi u) := Set.Ioc_disjoint_Ioi_same
      have hadd := setIntegral_union hdisj measurableSet_Ioi hint_u1_u hintu
      rw [hunion] at hadd
      change G u₁ = (∫ x in Set.Ioc u₁ u, h x) + G u at hadd
      linarith
    have hsplit2 : G u - G u₂ = ∫ x in Set.Ioc u u₂, h x := by
      have hunion : Set.Ioc u u₂ ∪ Set.Ioi u₂ = Set.Ioi u := Set.Ioc_union_Ioi_eq_Ioi hu2_lt.le
      have hdisj : Disjoint (Set.Ioc u u₂) (Set.Ioi u₂) := Set.Ioc_disjoint_Ioi_same
      have hint2 : IntegrableOn h (Set.Ioi u₂) := hint.mono_set (Set.Ioi_subset_Ioi (by linarith))
      have hadd := setIntegral_union hdisj measurableSet_Ioi hint_u_u2 hint2
      rw [hunion] at hadd
      change G u = (∫ x in Set.Ioc u u₂, h x) + G u₂ at hadd
      linarith
    have hlow : (u - u₁) * h u ≤ G u₁ - G u := by
      rw [hsplit1]
      calc (u - u₁) * h u = ∫ _ in Set.Ioc u₁ u, h u := by
            simp [Real.volume_real_Ioc_of_le hu1_lt.le]
        _ ≤ ∫ x in Set.Ioc u₁ u, h x :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              hint_u1_u measurableSet_Ioc fun x hx ↦ h_anti (lt_of_le_of_lt hu₁ hx.1) hu_pos hx.2
    have hhigh : G u - G u₂ ≤ (u₂ - u) * h u := by
      rw [hsplit2]
      calc ∫ x in Set.Ioc u u₂, h x ≤ ∫ _ in Set.Ioc u u₂, h u :=
            setIntegral_mono_on hint_u_u2 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun x hx ↦ h_anti hu_pos (hu_pos.trans hx.1) hx.1.le
        _ = (u₂ - u) * h u := by simp [Real.volume_real_Ioc_of_le hu2_lt.le]
    have hcomb : a * (G u₁ - G u) ≥ b * (G u - G u₂) := by
      calc a * (G u₁ - G u) ≥ a * ((u - u₁) * h u) := mul_le_mul_of_nonneg_left hlow ha
        _ = b * ((u₂ - u) * h u) := by rw [hau, hbu]; ring
        _ ≥ b * (G u - G u₂) := mul_le_mul_of_nonneg_left hhigh hb
    linarith [show a * G u + b * G u = G u by rw [← add_mul, hab, one_mul]]
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rcases le_total u₁ u₂ with hle | hge
  · exact h_ordered hu₁ hle ha hb hab
  · have hswap := h_ordered hu₂ hge hb ha (by linarith)
    dsimp only at hswap ⊢
    simp only [smul_eq_mul] at hswap ⊢
    rw [show a * u₁ + b * u₂ = b * u₂ + a * u₁ by ring,
      show a * (∫ x in Set.Ioi u₁, h x) + b * (∫ x in Set.Ioi u₂, h x) =
        b * (∫ x in Set.Ioi u₂, h x) + a * (∫ x in Set.Ioi u₁, h x) by ring]
    exact hswap

/-- Convexity of `u ↦ meanRemainingPastScore μ ψ γ s u` on `[0, ∞)` whenever `0 ≤ γ`, `ψ ≥ 0`
is antitone on `supportInterval s`, `0 < cdf μ x` on `supportInterval s`, and the score integrand
is integrable on `supportInterval s`. -/
theorem convexOn_meanRemainingPastScore {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : 0 ≤ γ) (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hψ_anti : AntitoneOn ψ (supportInterval s))
    (hcdf_pos : ∀ x ∈ supportInterval s, 0 < cdf μ x)
    (hint : IntegrableOn (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) (supportInterval s)) :
    ConvexOn ℝ (Set.Ici 0) (meanRemainingPastScore μ ψ γ s) := by
  classical
  set c : ℝ := (Real.Gamma (γ + 1))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le
  set h : ℝ → ℝ := fun x ↦
    if x ∈ supportInterval s then c * (ψ x * (-Real.log (cdf μ x)) ^ γ) else 0
  have h_anti : AntitoneOn h (Set.Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ hle
    dsimp only [h]
    by_cases hx2 : x₂ ∈ supportInterval s
    · have hx1 : x₁ ∈ supportInterval s :=
        ⟨hx₁, (ENNReal.ofReal_le_ofReal hle).trans_lt hx2.2⟩
      rw [ite_eq_left_iff.mpr (fun ha ↦ absurd hx1 ha),
        ite_eq_left_iff.mpr (fun ha ↦ absurd hx2 ha)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hψ_anti hx1 hx2 hle) ?_ ?_ (hψ_nn x₁ hx1)) hc
      · refine Real.rpow_le_rpow (neg_log_cdf_nonneg μ x₂) ?_ hγ
        exact neg_le_neg (Real.log_le_log (hcdf_pos x₁ hx1) (monotone_cdf μ hle))
      · exact Real.rpow_nonneg (neg_log_cdf_nonneg μ x₂) γ
    · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hx2)]
      split_ifs with hx1
      · exact mul_nonneg hc (mul_nonneg (hψ_nn x₁ hx1)
          (Real.rpow_nonneg (neg_log_cdf_nonneg μ x₁) γ))
      · exact le_rfl
  have hint_h : IntegrableOn h (Set.Ioi 0) := by
    have heq : (Set.Ioi (0 : ℝ)).indicator h =
        (supportInterval s).indicator (fun x ↦ c * (ψ x * (-Real.log (cdf μ x)) ^ γ)) := by
      ext x
      by_cases hx : x ∈ supportInterval s
      · rw [Set.indicator_of_mem hx.1, Set.indicator_of_mem hx]
        dsimp only [h]
        rw [ite_eq_left_iff.mpr (fun ha ↦ absurd hx ha)]
      · rw [Set.indicator_of_notMem hx]
        by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hx0]
          dsimp only [h]
          rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hx)]
        · rw [Set.indicator_of_notMem hx0]
    have hint' : Integrable ((Set.Ioi (0 : ℝ)).indicator h) := by
      rw [heq, integrable_indicator_iff (measurableSet_supportInterval s)]
      exact hint.const_mul c
    exact (integrable_indicator_iff measurableSet_Ioi).mp hint'
  have hconv := convexOn_setIntegral_Ioi_of_antitone h_anti hint_h
  have hG_eq : Set.EqOn (fun u ↦ ∫ x in Set.Ioi u, h x)
      (meanRemainingPastScore μ ψ γ s) (Set.Ici 0) := by
    intro u _
    dsimp only
    rw [meanRemainingPastScore_def, show (Real.Gamma (γ + 1))⁻¹ = c from rfl, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi,
      ← integral_indicator ((measurableSet_supportInterval s).inter measurableSet_Ioi)]
    congr 1
    ext x
    by_cases hmem : x ∈ supportInterval s ∩ Set.Ioi u
    · rw [Set.indicator_of_mem hmem.2, Set.indicator_of_mem hmem]
      dsimp only [h]
      rw [ite_eq_left_iff.mpr (fun ha ↦ absurd hmem.1 ha)]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hxu : x ∈ Set.Ioi u
      · have hxns : x ∉ supportInterval s := fun hs ↦ hmem ⟨hs, hxu⟩
        rw [Set.indicator_of_mem hxu]
        dsimp only [h]
        rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hxns)]
      · rw [Set.indicator_of_notMem hxu]
  exact hconv.congr hG_eq

end MeanRemainingPastScore

/-! ### 3. Limits as `γ → 0⁺` and `γ → 1` -/

section Limits

lemma mul_neg_log_rpow_le_one {u γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : u * (-Real.log u) ^ γ ≤ 1 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  have hnl : 0 ≤ -Real.log u := neg_log_nonneg_of_Icc hu0 hu1
  by_cases hle : -Real.log u ≤ 1
  · calc u * (-Real.log u) ^ γ ≤ u * 1 ^ γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnl hle hγ0) hu0
      _ = u := by simp
      _ ≤ 1 := hu1
  · have h1lt : 1 ≤ -Real.log u := (not_le.mp hle).le
    have hlog_inv : -Real.log u ≤ u⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    calc u * (-Real.log u) ^ γ ≤ u * (-Real.log u) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1lt hγ1) hu0
      _ = u * (-Real.log u) := by rw [Real.rpow_one]
      _ ≤ u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv hu0
      _ = 1 - u := by field_simp [hu_pos.ne']
      _ ≤ 1 := by linarith

lemma mul_neg_log_rpow_le_const {u γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hγ : 0 < γ) :
    u * (-Real.log u) ^ γ ≤ (γ / Real.exp 1) ^ γ := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · rw [zero_mul]
    positivity
  have hnl : 0 ≤ -Real.log u := neg_log_nonneg_of_Icc hu0 hu1
  set t : ℝ := (-Real.log u) / γ
  have hexp_t : Real.exp (-t) * t ≤ (Real.exp 1)⁻¹ := by
    have hadd := Real.add_one_le_exp (t - 1)
    have hsub : t ≤ Real.exp (t - 1) := by linarith
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)] at hsub
    calc Real.exp (-t) * t ≤ Real.exp (-t) * (Real.exp t / Real.exp 1) := by
          gcongr; rw [le_div_iff₀ (Real.exp_pos 1)]; exact hsub
      _ = (Real.exp (-t) * Real.exp t) / Real.exp 1 := by ring
      _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_div]
  have hu_pow : u ^ (1 / γ) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos hu_pos]
    congr 1
    dsimp only [t]
    field_simp [hγ.ne']
  have hbase : u ^ (1 / γ) * (-Real.log u) ≤ γ / Real.exp 1 := by
    rw [hu_pow, show -Real.log u = γ * t by dsimp only [t]; field_simp [hγ.ne']]
    calc Real.exp (-t) * (γ * t) = γ * (Real.exp (-t) * t) := by ring
      _ ≤ γ * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hexp_t hγ.le
      _ = γ / Real.exp 1 := (div_eq_mul_inv γ (Real.exp 1)).symm
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hu0 _) hnl) hbase hγ.le
  rw [Real.mul_rpow (Real.rpow_nonneg hu0 _) hnl, ← Real.rpow_mul hu0, one_div_mul_cancel hγ.ne',
    Real.rpow_one] at hpow
  exact hpow

lemma mul_neg_log_rpow_le_one_sub_rpow {u γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hγ : 0 < γ) :
    u * (-Real.log u) ^ γ ≤ (max 2 (2 * γ / Real.exp 1)) ^ γ * (1 - u) ^ γ := by
  set M : ℝ := max 2 (2 * γ / Real.exp 1)
  by_cases hu_half : 1 / 2 ≤ u
  · have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_half
    have hlog : -Real.log u ≤ 2 * (1 - u) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at h1
      have h3 : (1 - u) / u ≤ 2 * (1 - u) := by
        rw [div_le_iff₀ hu_pos]
        nlinarith [sub_nonneg.mpr hu1]
      calc -Real.log u ≤ u⁻¹ - 1 := h1
        _ = (1 - u) / u := by field_simp [hu_pos.ne']
        _ ≤ 2 * (1 - u) := h3
    calc u * (-Real.log u) ^ γ ≤ 1 * (-Real.log u) ^ γ :=
          mul_le_mul_of_nonneg_right hu1 (Real.rpow_nonneg (neg_log_nonneg_of_Icc hu0 hu1) γ)
      _ = (-Real.log u) ^ γ := one_mul _
      _ ≤ (2 * (1 - u)) ^ γ :=
          Real.rpow_le_rpow (neg_log_nonneg_of_Icc hu0 hu1) hlog hγ.le
      _ = 2 ^ γ * (1 - u) ^ γ := Real.mul_rpow (by norm_num) (sub_nonneg.mpr hu1)
      _ ≤ M ^ γ * (1 - u) ^ γ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by norm_num) (le_max_left _ _) hγ.le)
            (Real.rpow_nonneg (sub_nonneg.mpr hu1) γ)
  · have hu_le : u ≤ 1 / 2 := (not_le.mp hu_half).le
    have h1u : 1 / 2 ≤ 1 - u := by linarith
    have hpow1 : (1 : ℝ) ≤ 2 ^ γ * (1 - u) ^ γ := by
      calc (1 : ℝ) = (2 * (1 / 2 : ℝ)) ^ γ := by norm_num
        _ = 2 ^ γ * (1 / 2 : ℝ) ^ γ := Real.mul_rpow (by norm_num) (by norm_num)
        _ ≤ 2 ^ γ * (1 - u) ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) h1u hγ.le) (by positivity)
    calc u * (-Real.log u) ^ γ ≤ (γ / Real.exp 1) ^ γ := mul_neg_log_rpow_le_const hu0 hu1 hγ
      _ = (γ / Real.exp 1) ^ γ * 1 := (mul_one _).symm
      _ ≤ (γ / Real.exp 1) ^ γ * (2 ^ γ * (1 - u) ^ γ) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = (2 * γ / Real.exp 1) ^ γ * (1 - u) ^ γ := by
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num),
            mul_comm (γ / Real.exp 1) 2, mul_div_assoc']
      _ ≤ M ^ γ * (1 - u) ^ γ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγ.le)
            (Real.rpow_nonneg (sub_nonneg.mpr hu1) γ)

lemma continuousOn_mul_neg_log_rpow {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (fun u : ℝ ↦ u * (-Real.log u) ^ γ) (Set.Icc 0 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · have htend : Tendsto (fun x : ℝ ↦ x * (-Real.log x) ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have hsub : (fun x : ℝ ↦ x * (-Real.log x) ^ γ) =ᶠ[𝓝[>] 0]
          fun x ↦ (x ^ (1 / γ) * (-Real.log x)) ^ γ := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
        rw [Real.mul_rpow (Real.rpow_nonneg hx.1.le _) hnl, ← Real.rpow_mul hx.1.le,
          one_div_mul_cancel hγ.ne', Real.rpow_one]
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (1 / γ) * (-Real.log x)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-γ⁻¹ * y)) atTop (𝓝 0) := by
          have hmul := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hcomp := hmul.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hγ))
          have heq : (fun y : ℝ ↦ γ⁻¹ * (y * Real.exp (-γ⁻¹ * y))) =
              (fun x ↦ x ^ 1 * Real.exp (-x)) ∘ (fun y ↦ γ⁻¹ * y) := by
            ext y; simp [mul_assoc]
          have hlim : Tendsto (fun y : ℝ ↦ γ⁻¹ * (y * Real.exp (-γ⁻¹ * y))) atTop (𝓝 0) := by
            rw [heq]; exact hcomp
          simpa [mul_inv_cancel_left₀ hγ.ne'] using hlim.const_mul γ
        have hlog_top : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
          tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
        have hsub2 : (fun x : ℝ ↦ (-Real.log x) * Real.exp (-γ⁻¹ * (-Real.log x))) =ᶠ[𝓝[>] 0]
            fun x ↦ x ^ (1 / γ) * (-Real.log x) := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          rw [← one_div, Real.rpow_def_of_pos hx, mul_comm (Real.log x) (1 / γ), neg_mul_neg]
          ring
        exact (h1.comp hlog_top).congr' hsub2
      have hp := h0.rpow_const (.inr hγ.le)
      rw [Real.zero_rpow hγ.ne'] at hp
      exact hp.congr' hsub.symm
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx hdist ↦ ?_⟩
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simpa using hε
    · have h0 : (0 : ℝ) * (-Real.log 0) ^ γ = 0 := zero_mul _
      rw [h0]
      exact hδ_lt hx_pos (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist ⊢
        exact hdist.trans_le (min_le_left _ _))
  · exact (continuous_id.continuousAt.mul
      ((Real.continuousAt_log hu_pos.ne').neg.rpow_const (Or.inr hγ.le))).continuousWithinAt

private lemma tendsto_inv_Gamma_add_one_zero :
    Tendsto (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹) 0 := by
    have hd : DifferentiableAt ℝ Real.Gamma (0 + 1) := Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      linarith
    have hadd : ContinuousAt (fun γ : ℝ ↦ γ + (1 : ℝ)) 0 :=
      continuousAt_id.add continuousAt_const
    have hcg : ContinuousAt (fun γ : ℝ ↦ Real.Gamma (γ + 1)) 0 :=
      hd.continuousAt.comp_of_eq hadd rfl
    exact hcg.inv₀ (by simp)
  simpa using hcont.tendsto

private lemma tendsto_inv_Gamma_add_one_one :
    Tendsto (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹) (𝓝 (1 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹) 1 := by
    have hd : DifferentiableAt ℝ Real.Gamma (1 + 1) := Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      linarith
    have hadd : ContinuousAt (fun γ : ℝ ↦ γ + (1 : ℝ)) 1 :=
      continuousAt_id.add continuousAt_const
    have hcg : ContinuousAt (fun γ : ℝ ↦ Real.Gamma (γ + 1)) 1 :=
      hd.continuousAt.comp_of_eq hadd rfl
    have hne : Real.Gamma ((1 : ℝ) + 1) ≠ 0 := by
      rw [one_add_one_eq_two, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      simp
    exact hcg.inv₀ hne
  have h1 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    rw [one_add_one_eq_two, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    simp
  simpa only [h1] using hcont.tendsto

/-- General `γ → 0⁺` limit of WFGCPE on a finite interval `(0, b)`: without any restriction on
`cdf μ`, the limit equals `∫ x in {x ∈ Set.Ioo 0 b | cdf μ x < 1}, ψ x * cdf μ x`. -/
theorem tendsto_weightedFracCumPastEntropy_nhdsGT_zero_of_finite_gen {μ : Measure ℝ}
    {ψ : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hψ : IntegrableOn ψ (Set.Ioo 0 b)) :
    Tendsto (fun γ : ℝ ↦ weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b)) (𝓝[>] 0)
      (𝓝 (∫ x in {x ∈ Set.Ioo (0 : ℝ) b | cdf μ x < 1}, ψ x * cdf μ x)) := by
  simp_rw [weightedFracCumPastEntropy_def, supportInterval_ofReal_of_pos hb]
  have hint : Tendsto (fun γ : ℝ ↦
      ∫ x in Set.Ioo (0 : ℝ) b, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (𝓝[>] 0)
      (𝓝 (∫ x in {x ∈ Set.Ioo (0 : ℝ) b | cdf μ x < 1}, ψ x * cdf μ x)) := by
    have hlim_eq : ∫ x in {x ∈ Set.Ioo (0 : ℝ) b | cdf μ x < 1}, ψ x * cdf μ x =
        ∫ x in Set.Ioo (0 : ℝ) b, if cdf μ x < 1 then ψ x * cdf μ x else 0 := by
      have hset : {x ∈ Set.Ioo (0 : ℝ) b | cdf μ x < 1} =
          Set.Ioo (0 : ℝ) b ∩ {x : ℝ | cdf μ x < 1} := rfl
      rw [hset, ← integral_indicator (measurableSet_Ioo.inter
          (measurableSet_lt (monotone_cdf μ).measurable measurable_const)),
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext x
      by_cases h1 : x ∈ Set.Ioo (0 : ℝ) b <;> by_cases h2 : cdf μ x < 1 <;> simp [h1, h2]
    rw [hlim_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |ψ x|) ?_ ?_ hψ.norm ?_
    · exact Eventually.of_forall fun γ ↦
        (hψ.aestronglyMeasurable.mul ((monotone_cdf μ).measurable.aestronglyMeasurable)).mul
          ((((monotone_cdf μ).measurable.log.neg).pow_const γ).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
      refine ae_of_all _ fun x ↦ ?_
      rw [mul_assoc, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (cdf_nonneg μ x) (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ))]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (mul_neg_log_rpow_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hγ.1.le hγ.2.le)
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ ?_
      by_cases hcdf1 : cdf μ x < 1
      · rcases (cdf_nonneg μ x).eq_or_lt with h0 | hpos
        · have hlim0 : (if cdf μ x < 1 then ψ x * cdf μ x else 0) = 0 := by simp [← h0]
          rw [hlim0]
          simpa only [← h0, mul_zero, zero_mul] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
        · have hlog_pos : 0 < -Real.log (cdf μ x) := neg_pos.mpr (Real.log_neg hpos hcdf1)
          have hpow : Tendsto (fun γ : ℝ ↦ (-Real.log (cdf μ x)) ^ γ) (𝓝[>] 0) (𝓝 1) := by
            have hc : Tendsto (fun γ : ℝ ↦ (-Real.log (cdf μ x)) ^ γ) (𝓝 0)
                (𝓝 ((-Real.log (cdf μ x)) ^ (0 : ℝ))) :=
              (Real.continuousAt_const_rpow hlog_pos.ne').tendsto
            simpa using hc.mono_left nhdsWithin_le_nhds
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcdf1 h)]
          simpa only [mul_one] using
            (tendsto_const_nhds.mul hpow :
              Tendsto (fun γ : ℝ ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (𝓝[>] 0)
                (𝓝 (ψ x * cdf μ x * 1)))
      · have h1 : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (not_lt.mp hcdf1)
        have hlim0 : (if cdf μ x < 1 then ψ x * cdf μ x else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcdf1)
        rw [hlim0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
        simp [h1, Real.zero_rpow hγ.ne']
  simpa only [one_mul] using (tendsto_inv_Gamma_add_one_zero.mono_left nhdsWithin_le_nhds).mul hint

/-- `γ → 0⁺` limit of WFGCPE on `(0, b)` when `cdf μ x < 1` on `(0, b)`. -/
theorem tendsto_weightedFracCumPastEntropy_nhdsGT_zero_of_finite {μ : Measure ℝ} {ψ : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hb_supp : ∀ x ∈ Set.Ioo (0 : ℝ) b, cdf μ x < 1)
    (hψ : IntegrableOn ψ (Set.Ioo 0 b)) :
    Tendsto (fun γ : ℝ ↦ weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b)) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioo (0 : ℝ) b, ψ x * cdf μ x)) := by
  have heq : {x ∈ Set.Ioo (0 : ℝ) b | cdf μ x < 1} = Set.Ioo (0 : ℝ) b :=
    Set.sep_eq_self_iff_mem_true.mpr hb_supp
  rw [← heq]
  exact tendsto_weightedFracCumPastEntropy_nhdsGT_zero_of_finite_gen hb hψ

/-- Antiderivative expectation identity for the `γ → 0⁺` limit on `(0, b)`: if `μ` is carried
by `[0, b]` and `Ψ` has derivative `ψ` on `[0, b]`, then
`∫ x in Set.Ioo 0 b, ψ x * cdf μ x = Ψ b - ∫ x, Ψ x ∂μ`. -/
theorem setIntegral_mul_cdf_Ioo_eq_sub_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ψ Ψ : ℝ → ℝ} {b : ℝ} (hμ0 : μ (Set.Iio 0) = 0) (hμb : μ (Set.Ioi b) = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt Ψ (ψ x) x)
    (hψ : IntegrableOn ψ (Set.Ioo 0 b)) :
    ∫ x in Set.Ioo (0 : ℝ) b, ψ x * cdf μ x = Ψ b - ∫ x, Ψ x ∂μ := by
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hμ_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) b := by
    have h1 : ∀ᵐ x ∂μ, 0 ≤ x := ae_iff.mpr (by
      have heq : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp [not_le]
      rw [heq]; exact hμ0)
    have h2 : ∀ᵐ x ∂μ, x ≤ b := ae_iff.mpr (by
      have heq : {a : ℝ | ¬ a ≤ b} = Set.Ioi b := by ext a; simp [not_le]
      rw [heq]; exact hμb)
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  set K : ℝ → ℝ → ℝ := fun x u ↦ if u ≤ x then ψ x else 0
  have hK_int : Integrable (uncurry K) ((volume.restrict (Set.Ioo (0 : ℝ) b)).prod μ) := by
    have hmeas : AEStronglyMeasurable (uncurry K)
        ((volume.restrict (Set.Ioo (0 : ℝ) b)).prod μ) := by
      refine AEStronglyMeasurable.congr
        ((hψ.aestronglyMeasurable.comp_fst).indicator
          (measurableSet_le measurable_snd measurable_fst))
        (ae_of_all _ fun p ↦ ?_)
      dsimp [uncurry, K]
      by_cases h : p.2 ≤ p.1 <;> simp [h]
    have hbound : Integrable (fun p : ℝ × ℝ ↦ |ψ p.1|)
        ((volume.restrict (Set.Ioo (0 : ℝ) b)).prod μ) :=
      (hψ.norm.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun p ↦ by simp)
    refine hbound.mono hmeas (ae_of_all _ fun p ↦ ?_)
    dsimp [uncurry, K]
    split_ifs <;> simp
  have hfub := integral_integral_swap hK_int
  have hLHS : (∫ x in Set.Ioo (0 : ℝ) b, ∫ u, K x u ∂μ) =
      ∫ x in Set.Ioo (0 : ℝ) b, ψ x * cdf μ x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    have hind : K x = (Set.Iic x).indicator (fun _ ↦ ψ x) := by
      ext u; dsimp [K]; by_cases h : u ≤ x <;> simp [h]
    rw [hind, integral_indicator measurableSet_Iic, integral_const,
      Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, cdf_eq_real, Measure.real_def]
    ring
  have hRHS_ae : (fun u ↦ ∫ x in Set.Ioo (0 : ℝ) b, K x u) =ᵐ[μ] fun u ↦ Ψ b - Ψ u := by
    filter_upwards [hμ_Icc] with u hu
    have hind : (fun x ↦ K x u) = (Set.Ici u).indicator ψ := by
      ext x; dsimp [K]; by_cases h : u ≤ x <;> simp [h]
    rw [hind, ← integral_indicator measurableSet_Ioo]
    have hae : (Set.Ioo (0 : ℝ) b).indicator ((Set.Ici u).indicator ψ) =ᵐ[volume]
        (Set.Ioc u b).indicator ψ := by
      filter_upwards [(Set.countable_singleton (0 : ℝ) |>.union
        (Set.countable_singleton u) |>.union (Set.countable_singleton b)).ae_notMem volume]
        with x hx
      have hxu : x ≠ u := fun h ↦ hx (Or.inl (Or.inr h))
      have hxb : x ≠ b := fun h ↦ hx (Or.inr h)
      by_cases h1 : u < x <;> by_cases h2 : x < b
      · have h0x : 0 < x := hu.1.trans_lt h1
        rw [Set.indicator_of_mem (⟨h0x, h2⟩ : x ∈ Set.Ioo 0 b),
          Set.indicator_of_mem (h1.le : x ∈ Set.Ici u),
          Set.indicator_of_mem (⟨h1, h2.le⟩ : x ∈ Set.Ioc u b)]
      · have hn1 : x ∉ Set.Ioo (0 : ℝ) b := fun h ↦ h2 h.2
        have hn2 : x ∉ Set.Ioc u b := fun h ↦ h2 (lt_of_le_of_ne h.2 hxb)
        simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
      · have hle : x < u := lt_of_le_of_ne (not_lt.mp h1) hxu
        simp [Set.indicator_apply, hle.not_ge, h1]
      · have hn1 : x ∉ Set.Ioo (0 : ℝ) b := fun h ↦ h2 h.2
        have hn2 : x ∉ Set.Ioc u b := fun h ↦ h1 h.1
        simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
    have hint_ub : IntervalIntegrable ψ volume u b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hψ.mono_set (Set.Ioo_subset_Ioo_left hu.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Ψ) (f' := ψ)
      (fun x hx ↦ hderiv x (by rw [Set.uIcc_of_le hu.2] at hx; exact ⟨hu.1.trans hx.1, hx.2⟩))
      hint_ub
    rw [intervalIntegral.integral_of_le hu.2] at hftc
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, hftc]
  have hΨ_int : Integrable Ψ μ := by
    have hmeas_Ψ : AEStronglyMeasurable Ψ μ := by
      have hcont_ae : AEStronglyMeasurable Ψ (μ.restrict (Set.Icc 0 b)) :=
        hΨ_cont.aestronglyMeasurable measurableSet_Icc
      have heq_μ : μ.restrict (Set.Icc 0 b) = μ := Measure.restrict_eq_self_of_ae_mem hμ_Icc
      rwa [heq_μ] at hcont_ae
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ_cont
    refine Integrable.of_bound hmeas_Ψ C (hμ_Icc.mono fun x hx ↦ hC x hx)
  rw [← hLHS, hfub, integral_congr_ae hRHS_ae, integral_sub (integrable_const _) hΨ_int,
    integral_const, probReal_univ, one_smul]

/-- Divergence to `⊤` in `ℝ≥0∞` as `γ → 0⁺` on `(0, ∞)` when `∫⁻ x in Ioi 0, ψ x * cdf μ x = ⊤`
and `cdf μ x < 1` a.e. on `(0, ∞)`. -/
theorem tendsto_lintegral_weightedFracCumPastEntropy_nhdsGT_zero {μ : Measure ℝ} {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ)
    (hcdf_lt : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), cdf μ x < 1)
    (hdiv : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * cdf μ x) = ⊤) :
    Tendsto (fun γ : ℝ ↦
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (γ + 1))⁻¹ * ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
      (𝓝[>] 0) (𝓝 ⊤) := by
  refine tendsto_iff_seq_tendsto.mpr fun γ hγ_lim ↦ ?_
  have hγ_inv : Tendsto (fun n ↦ (Real.Gamma (γ n + 1))⁻¹) atTop (𝓝 1) :=
    tendsto_inv_Gamma_add_one_zero.comp (hγ_lim.mono_right nhdsWithin_le_nhds)
  have hfatou : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * cdf μ x) ≤
      liminf (fun n ↦ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal
        ((Real.Gamma (γ n + 1))⁻¹ * ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ n)) atTop := by
    have hlim_ae : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
        Tendsto (fun n ↦ ENNReal.ofReal ((Real.Gamma (γ n + 1))⁻¹ * ψ x * cdf μ x *
          (-Real.log (cdf μ x)) ^ γ n)) atTop (𝓝 (ENNReal.ofReal (ψ x * cdf μ x))) := by
      filter_upwards [hcdf_lt, ae_restrict_mem measurableSet_Ioi] with x hlt _
      rcases (cdf_nonneg μ x).eq_or_lt with h0 | hpos
      · simp only [← h0, mul_zero, zero_mul, ENNReal.ofReal_zero]
        exact tendsto_const_nhds
      · have hlog_pos : 0 < -Real.log (cdf μ x) := neg_pos.mpr (Real.log_neg hpos hlt)
        have hpow : Tendsto (fun n ↦ (-Real.log (cdf μ x)) ^ γ n) atTop (𝓝 1) := by
          have hc : Tendsto (fun n ↦ (-Real.log (cdf μ x)) ^ γ n) atTop
              (𝓝 ((-Real.log (cdf μ x)) ^ (0 : ℝ))) :=
            (Real.continuousAt_const_rpow (a := -Real.log (cdf μ x))
              hlog_pos.ne').tendsto.comp (hγ_lim.mono_right nhdsWithin_le_nhds)
          simpa using hc
        have hmul : Tendsto (fun n ↦ (Real.Gamma (γ n + 1))⁻¹ * ψ x * cdf μ x *
            (-Real.log (cdf μ x)) ^ γ n) atTop (𝓝 (1 * ψ x * cdf μ x * 1)) :=
          ((hγ_inv.mul_const _).mul_const _).mul hpow
        have hof : Tendsto (fun n ↦ ENNReal.ofReal ((Real.Gamma (γ n + 1))⁻¹ * ψ x * cdf μ x *
            (-Real.log (cdf μ x)) ^ γ n)) atTop (𝓝 (ENNReal.ofReal (1 * ψ x * cdf μ x * 1))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
        simpa only [one_mul, mul_one] using hof
    have hmeas_n : ∀ n : ℕ, Measurable (fun x ↦ ENNReal.ofReal ((Real.Gamma (γ n + 1))⁻¹ * ψ x *
        cdf μ x * (-Real.log (cdf μ x)) ^ γ n)) := fun n ↦
      (((measurable_const.mul hψ_meas).mul (monotone_cdf μ).measurable).mul
        (((monotone_cdf μ).measurable.log.neg).pow_const (γ n))).ennreal_ofReal
    have hliminf :
        ∫⁻ x in Set.Ioi (0 : ℝ),
          liminf (fun n : ℕ ↦ ENNReal.ofReal ((Real.Gamma (γ n + 1))⁻¹ * ψ x *
            cdf μ x * (-Real.log (cdf μ x)) ^ γ n)) atTop ≤
        liminf (fun n : ℕ ↦ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.Gamma (γ n + 1))⁻¹ * ψ x *
            cdf μ x * (-Real.log (cdf μ x)) ^ γ n)) atTop :=
      lintegral_liminf_le hmeas_n
    have heq : (fun x ↦ liminf (fun n ↦ ENNReal.ofReal ((Real.Gamma (γ n + 1))⁻¹ * ψ x *
        cdf μ x * (-Real.log (cdf μ x)) ^ γ n)) atTop) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun x ↦ ENNReal.ofReal (ψ x * cdf μ x) :=
      hlim_ae.mono fun x hx ↦ hx.liminf_eq
    rwa [lintegral_congr_ae heq] at hliminf
  rw [hdiv] at hfatou
  exact tendsto_of_le_liminf_of_limsup_le hfatou le_top

/-- For `ψ(x) = x` and any measure `μ` with `cdf μ x → 1` as `x → +∞`,
`∫ x in Set.Ioo 0 b, x * cdf μ x → +∞` as `b → +∞`. -/
theorem tendsto_integral_id_mul_cdf_Ioo_atTop (μ : Measure ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ x in Set.Ioo (0 : ℝ) b, x * cdf μ x) atTop atTop := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set a : ℝ := max M 1
  have ha1 : 1 ≤ a := le_max_right M 1
  have hcdf_a : 1 / 2 ≤ cdf μ a := (hM a (le_max_left M 1)).le
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop
      (by positivity : 0 < (1 / 2 : ℝ)))
  filter_upwards [eventually_ge_atTop a] with b hb
  have ha0 : 0 < a := by linarith
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) b := Set.Ioo_subset_Ioo_left ha0.le
  have hint_id : IntegrableOn (fun x : ℝ ↦ x * cdf μ x) (Set.Ioo 0 b) := by
    refine Integrable.mono' (g := fun _ ↦ b) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (continuous_id.measurable.mul (monotone_cdf μ).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (cdf_nonneg μ x))]
    exact (mul_le_of_le_one_right hx.1.le (cdf_le_one μ x)).trans hx.2.le
  have h1 : (1 / 2 : ℝ) * (b + (-a)) ≤ ∫ x in Set.Ioo a b, x * cdf μ x := by
    calc (1 / 2 : ℝ) * (b + (-a)) = ∫ _ in Set.Ioo a b, (1 / 2 : ℝ) := by
          simp [Real.volume_real_Ioo_of_le hb]; ring
      _ ≤ ∫ x in Set.Ioo a b, x * cdf μ x := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hint_id.mono_set hsub) measurableSet_Ioo fun x hx ↦ ?_
          have hx1 : 1 ≤ x := ha1.trans hx.1.le
          have hcdf_x : 1 / 2 ≤ cdf μ x := hcdf_a.trans (monotone_cdf μ hx.1.le)
          nlinarith
  exact h1.trans (setIntegral_mono_set hint_id
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ mul_nonneg hx.1.le (cdf_nonneg μ x))
    (Eventually.of_forall hsub))

/-- Unbounded `γ → 0⁺` divergence in `ℝ≥0∞` for `ψ(x) = x` when `∀ x > 0, cdf μ x < 1`. -/
theorem tendsto_lintegral_id_mul_cdf_nhdsGT_zero {μ : Measure ℝ}
    (hcdf_lt : ∀ x > 0, cdf μ x < 1) :
    Tendsto (fun γ : ℝ ↦
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (γ + 1))⁻¹ * x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
      (𝓝[>] 0) (𝓝 ⊤) := by
  refine tendsto_lintegral_weightedFracCumPastEntropy_nhdsGT_zero measurable_id
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hcdf_lt x hx) ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set a : ℝ := max M 1
  have ha1 : 1 ≤ a := le_max_right M 1
  have hcdf_a : 1 / 2 ≤ cdf μ a := (hM a (le_max_left M 1)).le
  have hle : ENNReal.ofReal (1 / 2 : ℝ) * volume (Set.Ioi a) ≤
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * cdf μ x) := by
    have h1 : ENNReal.ofReal (1 / 2 : ℝ) * volume (Set.Ioi a) =
        ∫⁻ _ in Set.Ioi a, ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [setLIntegral_const]
    rw [h1]
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : a < x) ↦ ?_)
      (lintegral_mono_set (Set.Ioi_subset_Ioi (by linarith : 0 ≤ a)))
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hcdf_a.trans (monotone_cdf μ hx.le)])
  rw [Real.volume_Ioi, ENNReal.mul_top (by simp)] at hle
  exact top_unique hle

/-- Continuity at `γ = 1` for WFGCPE on any horizon `s` under local two-exponent integrability
`0 < γ₁ < 1 < γ₂`. -/
theorem tendsto_weightedFracCumPastEntropy_one {μ : Measure ℝ} {ψ : ℝ → ℝ} {s : ℝ≥0∞}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (supportInterval s)))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (h1 : γ₁ < 1) (h2 : 1 < γ₂)
    (hint₁ : IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₁)
      (supportInterval s))
    (hint₂ : IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₂)
      (supportInterval s)) :
    Tendsto (fun γ : ℝ ↦ weightedFracCumPastEntropy μ ψ γ s) (𝓝 1)
      (𝓝 (weightedCumPastEntropy μ ψ s)) := by
  rw [weightedCumPastEntropy_def]
  simp_rw [weightedFracCumPastEntropy_def]
  have hint : Tendsto (fun γ : ℝ ↦
      ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (𝓝 1)
      (𝓝 (∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₁ +
        |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₂) ?_ ?_ (hint₁.add hint₂) ?_
    · exact Eventually.of_forall fun γ ↦
        (hψ_meas.mul ((monotone_cdf μ).measurable.aestronglyMeasurable)).mul
          ((((monotone_cdf μ).measurable.log.neg).pow_const γ).aestronglyMeasurable)
    · filter_upwards [Icc_mem_nhds h1 h2] with γ ⟨hγ1, hγ2⟩
      refine ae_of_all _ fun x ↦ ?_
      have hnl : 0 ≤ -Real.log (cdf μ x) := neg_log_cdf_nonneg μ x
      have hpow : (-Real.log (cdf μ x)) ^ γ ≤
          (-Real.log (cdf μ x)) ^ γ₁ + (-Real.log (cdf μ x)) ^ γ₂ := by
        by_cases hle1 : -Real.log (cdf μ x) ≤ 1
        · exact le_add_of_le_of_nonneg
            (Real.rpow_le_rpow_of_exponent_ge' hnl hle1 hγ₁.le hγ1)
            (Real.rpow_nonneg hnl γ₂)
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hnl γ₁)
            (Real.rpow_le_rpow_of_exponent_le (not_le.mp hle1).le hγ2)
      rw [mul_assoc, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (cdf_nonneg μ x) (Real.rpow_nonneg hnl γ))]
      calc |ψ x| * (cdf μ x * (-Real.log (cdf μ x)) ^ γ)
          ≤ |ψ x| * (cdf μ x * ((-Real.log (cdf μ x)) ^ γ₁ + (-Real.log (cdf μ x)) ^ γ₂)) := by
              have hc : 0 ≤ cdf μ x := cdf_nonneg μ x
              gcongr
        _ = |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₁ +
              |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₂ := by ring
    · refine ae_of_all _ fun x ↦ ?_
      have hcont : ContinuousAt (fun γ : ℝ ↦ (-Real.log (cdf μ x)) ^ γ) 1 :=
        Real.continuousAt_const_rpow' one_ne_zero
      exact tendsto_const_nhds.mul hcont.tendsto
  have hmul : Tendsto (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹ *
      ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (𝓝 1)
      (𝓝 (1 * ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ))) :=
    tendsto_inv_Gamma_add_one_one.mul hint
  have hgamma1 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    rw [one_add_one_eq_two, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    simp
  rw [hgamma1, one_mul]
  simpa only [one_mul] using hmul

/-- Continuity at `γ = 1` on a finite interval `(0, b)` assuming only
`IntegrableOn ψ (Set.Ioo 0 b)`. -/
theorem tendsto_weightedFracCumPastEntropy_one_of_finite {μ : Measure ℝ} {ψ : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hψ : IntegrableOn ψ (Set.Ioo 0 b)) :
    Tendsto (fun γ : ℝ ↦ weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b)) (𝓝 1)
      (𝓝 (weightedCumPastEntropy μ ψ (ENNReal.ofReal b))) := by
  have hint_pow : ∀ {γ : ℝ}, 0 < γ →
      IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
        (supportInterval (ENNReal.ofReal b)) := by
    intro γ hγ
    rw [supportInterval_ofReal_of_pos hb]
    have hmeas : AEStronglyMeasurable (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
        (volume.restrict (Set.Ioo 0 b)) :=
      ((hψ.norm.aestronglyMeasurable).mul (monotone_cdf μ).measurable.aestronglyMeasurable).mul
        ((((monotone_cdf μ).measurable.log.neg).pow_const γ).aestronglyMeasurable)
    refine (hψ.norm.const_mul ((γ / Real.exp 1) ^ γ)).mono hmeas (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (cdf_nonneg μ x))
        (Real.rpow_nonneg (neg_log_cdf_nonneg μ x) γ)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
      Real.norm_eq_abs, mul_assoc, mul_comm ((γ / Real.exp 1) ^ γ) |ψ x|]
    exact mul_le_mul_of_nonneg_left
      (mul_neg_log_rpow_le_const (cdf_nonneg μ x) (cdf_le_one μ x) hγ) (abs_nonneg _)
  exact tendsto_weightedFracCumPastEntropy_one
    (supportInterval_ofReal_of_pos hb ▸ hψ.aestronglyMeasurable)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (hint_pow (by norm_num)) (hint_pow (by norm_num))

/-- `γ → 0⁺` limit of normalized WFGCPE on `(0, b)` when `cdf μ x < 1` on `(0, b)` and
`0 < weightedCumPastEntropy μ ψ (ENNReal.ofReal b)`. -/
theorem tendsto_normWeightedFracCumPastEntropy_nhdsGT_zero {μ : Measure ℝ} {ψ : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hb_supp : ∀ x ∈ Set.Ioo (0 : ℝ) b, cdf μ x < 1)
    (hψ : IntegrableOn ψ (Set.Ioo 0 b))
    (hpos : 0 < weightedCumPastEntropy μ ψ (ENNReal.ofReal b)) :
    Tendsto (fun γ : ℝ ↦ normWeightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b)) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioo (0 : ℝ) b, ψ x * cdf μ x)) := by
  simp_rw [normWeightedFracCumPastEntropy_def]
  have hnum := tendsto_weightedFracCumPastEntropy_nhdsGT_zero_of_finite hb hb_supp hψ
  have hden : Tendsto (fun γ : ℝ ↦ (weightedCumPastEntropy μ ψ (ENNReal.ofReal b)) ^ γ)
      (𝓝[>] 0) (𝓝 1) := by
    have hc := (Real.continuousAt_const_rpow
      (a := weightedCumPastEntropy μ ψ (ENNReal.ofReal b)) (b := (0 : ℝ)) hpos.ne').tendsto
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun γ : ℝ ↦ weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b) /
      (weightedCumPastEntropy μ ψ (ENNReal.ofReal b)) ^ γ) (𝓝[>] 0)
      (𝓝 ((∫ x in Set.Ioo (0 : ℝ) b, ψ x * cdf μ x) / 1)) := hnum.div hden one_ne_zero
  simpa only [div_one] using hdiv

/-- Normalized WFGCPE tends to `1` as `γ → 1` whenever `0 < weightedCumPastEntropy μ ψ s` and
local two-exponent integrability holds. -/
theorem tendsto_normWeightedFracCumPastEntropy_one {μ : Measure ℝ} {ψ : ℝ → ℝ} {s : ℝ≥0∞}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (supportInterval s)))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (h1 : γ₁ < 1) (h2 : 1 < γ₂)
    (hint₁ : IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₁)
      (supportInterval s))
    (hint₂ : IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₂)
      (supportInterval s))
    (hpos : 0 < weightedCumPastEntropy μ ψ s) :
    Tendsto (fun γ : ℝ ↦ normWeightedFracCumPastEntropy μ ψ γ s) (𝓝 1) (𝓝 1) := by
  simp_rw [normWeightedFracCumPastEntropy_def]
  have hnum := tendsto_weightedFracCumPastEntropy_one hψ_meas hγ₁ h1 h2 hint₁ hint₂
  have hden : Tendsto (fun γ : ℝ ↦ (weightedCumPastEntropy μ ψ s) ^ γ)
      (𝓝 1) (𝓝 (weightedCumPastEntropy μ ψ s)) := by
    simpa using (Real.continuousAt_const_rpow (a := weightedCumPastEntropy μ ψ s)
      (b := (1 : ℝ)) hpos.ne').tendsto
  have hdiv : Tendsto (fun γ : ℝ ↦ weightedFracCumPastEntropy μ ψ γ s /
      (weightedCumPastEntropy μ ψ s) ^ γ) (𝓝 1)
      (𝓝 (weightedCumPastEntropy μ ψ s / weightedCumPastEntropy μ ψ s)) :=
    hnum.div hden hpos.ne'
  simpa only [div_self hpos.ne'] using hdiv

end Limits

end InformationTheory
