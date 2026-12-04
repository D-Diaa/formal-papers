module

public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

/-!
# Generalized $\lambda$-Regularity, Schweizer--Szech Bounds, and Barlow's Lemma

Foundational definitions and structural theorems for $\lambda$-regular survival distributions
($\lambda \in [0, 1]$) interpolating monotone hazard rate laws ($\lambda = 0$, `IsIFR`) and
regular laws ($\lambda = 1$), following Schweizer--Szech (2019), together with Barlow--Proschan's
(1981) sign-change integral inequality.

## Main declarations

- `ProbabilityTheory.genCumHazardFun`: generalized cumulative hazard $R_\lambda(\mu, x)$ equal to
  `cumHazardFun μ x` for $\lambda = 0$ and $(S_\mu(x)^{-\lambda} - 1)/\lambda$ for $\lambda \ne 0$.
- `ProbabilityTheory.genHazardRate`: right-hand generalized hazard rate
  $\mathrm{d}/\mathrm{d}x_+ R_\lambda(\mu, x)$.
- `ProbabilityTheory.IsLambdaRegular`: $\lambda$-regularity class $\mathcal{P}_\lambda$ of
  absolutely continuous probability laws on $[0, \infty)$ with convex generalized cumulative hazard.
- `ProbabilityTheory.isLambdaRegular_zero_iff`: equivalence with `IsIFR` at $\lambda = 0$.
- `ProbabilityTheory.isLambdaRegular_iff_exists_rpow`,
  `ProbabilityTheory.isLambdaRegular_of_withDensity_nondecreasing_hazard`: Schweizer--Szech Lemma 1
  characterization and density constructor.
- `ProbabilityTheory.IsLambdaRegular.integrable_id`,
  `ProbabilityTheory.IsLambdaRegular.integral_id_pos`,
  `ProbabilityTheory.IsLambdaRegular.map_mul`: finite positive mean for $\lambda < 1$ and scale
  invariance.
- `ProbabilityTheory.generalizedParetoMeasure_isLambdaRegular`: $\lambda$-regularity of Lomax /
  generalized Pareto laws with $0 \le \xi \le 1$.
- `ProbabilityTheory.integral_nonneg_of_antitone_mul_sign_change`: Barlow--Proschan (1981),
  Chapter 4, Lemma 7.1.
- `ProbabilityTheory.integral_mul_survivalFun_nonneg_of_sign_change`,
  `ProbabilityTheory.integral_sq_survivalFun_ge_of_isLambdaRegular`: convex-hazard survival
  comparison and Schweizer--Szech Proposition 10.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Generalized cumulative hazard, generalized hazard rate, and `IsLambdaRegular` -/

section Definitions

/-- Generalized cumulative hazard $R_\lambda(\mu, x)$ equal to $-\log S_\mu(x)$ when $\lambda = 0$
and $(S_\mu(x)^{-\lambda} - 1) / \lambda$ otherwise. Totalized to `0` when $S_\mu(x) = 0$ and
$\lambda \ne 0$. -/
noncomputable def genCumHazardFun (lam : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  if lam = 0 then cumHazardFun μ x else (survivalFun μ x ^ (-lam) - 1) / lam

/-- Definitional expansion of `genCumHazardFun`. -/
theorem genCumHazardFun_def (lam : ℝ) (μ : Measure ℝ) (x : ℝ) :
    genCumHazardFun lam μ x =
      if lam = 0 then cumHazardFun μ x else (survivalFun μ x ^ (-lam) - 1) / lam := by rfl

/-- At `lam = 0`, `genCumHazardFun 0 μ x` reduces to `cumHazardFun μ x`. -/
@[simp]
theorem genCumHazardFun_zero_lam (μ : Measure ℝ) (x : ℝ) :
    genCumHazardFun 0 μ x = cumHazardFun μ x := by
  simp [genCumHazardFun_def]

/-- Expansion of `genCumHazardFun` when `lam ≠ 0`. -/
theorem genCumHazardFun_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (μ : Measure ℝ) (x : ℝ) :
    genCumHazardFun lam μ x = (survivalFun μ x ^ (-lam) - 1) / lam := by
  simp [genCumHazardFun_def, hlam]

/-- Right-hand generalized hazard rate `derivWithin (genCumHazardFun lam μ) (Set.Ici x) x`. -/
noncomputable def genHazardRate (lam : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  derivWithin (genCumHazardFun lam μ) (Set.Ici x) x

/-- Definitional expansion of `genHazardRate`. -/
theorem genHazardRate_def (lam : ℝ) (μ : Measure ℝ) (x : ℝ) :
    genHazardRate lam μ x = derivWithin (genCumHazardFun lam μ) (Set.Ici x) x := by rfl

/-- At `lam = 0`, `genHazardRate 0 μ x` reduces to `hazardRate μ x`. -/
@[simp]
theorem genHazardRate_zero_lam (μ : Measure ℝ) (x : ℝ) :
    genHazardRate 0 μ x = hazardRate μ x := by
  simp only [genHazardRate_def, hazardRate_def]
  congr 1; ext t; exact genCumHazardFun_zero_lam μ t

/-- A real probability measure $\mu$ is $\lambda$-regular ($\lambda \in [0, 1]$) when it is
supported on $[0, \infty)$, is absolutely continuous with respect to Lebesgue measure, and its
generalized cumulative hazard $R_\lambda(\mu, \cdot)$ is convex on the positive-survival
domain $\{x \ge 0 \mid 0 < S_\mu(x)\}$. -/
def IsLambdaRegular (lam : ℝ) (μ : Measure ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧ IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ μ ≪ volume ∧
    ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} (genCumHazardFun lam μ)

/-- Definitional expansion of `IsLambdaRegular`. -/
theorem isLambdaRegular_def (lam : ℝ) (μ : Measure ℝ) :
    IsLambdaRegular lam μ =
      (0 ≤ lam ∧ lam ≤ 1 ∧ IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ μ ≪ volume ∧
        ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} (genCumHazardFun lam μ)) := by rfl

end Definitions

/-! ### 2. Basic survival, positivity, inversion, and monotonicity properties -/

section BasicAPI

/-- On `{x | 0 < survivalFun μ x}`, `genCumHazardFun` is nonnegative for `0 ≤ lam`. -/
theorem genCumHazardFun_nonneg_of_survivalFun_pos {lam : ℝ} (hlam : 0 ≤ lam) {μ : Measure ℝ}
    {x : ℝ} (hx : 0 < survivalFun μ x) : 0 ≤ genCumHazardFun lam μ x := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [genCumHazardFun_zero_lam]; exact cumHazardFun_nonneg μ x
  · rw [genCumHazardFun_of_ne_zero hpos.ne']
    refine div_nonneg (sub_nonneg.mpr ?_) hpos.le
    rw [Real.rpow_neg hx.le, one_le_inv₀ (Real.rpow_pos_of_pos hx lam)]
    exact Real.rpow_le_one hx.le (survivalFun_le_one μ x) hpos.le

/-- At any point of unit survival, `genCumHazardFun` vanishes. -/
theorem genCumHazardFun_eq_zero_of_survivalFun_eq_one (lam : ℝ) {μ : Measure ℝ} {x : ℝ}
    (hx : survivalFun μ x = 1) : genCumHazardFun lam μ x = 0 := by
  rw [genCumHazardFun_def]; split_ifs
  · exact cumHazardFun_of_survivalFun_eq_one hx
  · simp [hx]

/-- Inversion formula for `survivalFun` when `0 < lam` and `0 < survivalFun μ x`. -/
theorem survivalFun_eq_rpow_genCumHazardFun {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    survivalFun μ x = (1 + lam * genCumHazardFun lam μ x) ^ (-1 / lam) := by
  rw [genCumHazardFun_of_ne_zero hlam.ne', mul_div_cancel₀ _ hlam.ne', add_sub_cancel,
    ← Real.rpow_mul hx.le]
  have hpow : -lam * (-1 / lam) = 1 := by field_simp [hlam.ne']
  rw [hpow, Real.rpow_one]

/-- Exponential inversion formula for `survivalFun` at `lam = 0`. -/
theorem survivalFun_eq_exp_neg_genCumHazardFun {μ : Measure ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    survivalFun μ x = Real.exp (-genCumHazardFun 0 μ x) := by
  rw [genCumHazardFun_zero_lam]; exact survivalFun_eq_exp_neg_cumHazardFun hx

/-- Monotonicity of `genCumHazardFun lam μ` on `{x | 0 < survivalFun μ x}` for `0 ≤ lam`. -/
theorem monotoneOn_genCumHazardFun {lam : ℝ} (hlam : 0 ≤ lam) (μ : Measure ℝ) :
    MonotoneOn (genCumHazardFun lam μ) {x : ℝ | 0 < survivalFun μ x} := by
  intro x hx y hy hxy
  have hx0 : 0 < survivalFun μ x := hx
  have hy0 : 0 < survivalFun μ y := hy
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [genCumHazardFun_zero_lam, genCumHazardFun_zero_lam, cumHazardFun_def, cumHazardFun_def]
    exact neg_le_neg (Real.log_le_log hy0 (antitone_survivalFun μ hxy))
  · rw [genCumHazardFun_of_ne_zero hpos.ne', genCumHazardFun_of_ne_zero hpos.ne']
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1) hpos.le
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le,
      inv_le_inv₀ (Real.rpow_pos_of_pos hx0 lam) (Real.rpow_pos_of_pos hy0 lam)]
    exact Real.rpow_le_rpow hy0.le (antitone_survivalFun μ hxy) hpos.le

/-- Nonnegativity of the regularity parameter $\lambda$ from `IsLambdaRegular`. -/
theorem IsLambdaRegular.lam_nonneg {lam : ℝ} {μ : Measure ℝ} (h : IsLambdaRegular lam μ) :
    0 ≤ lam := h.1

/-- Upper bound $\lambda \le 1$ from `IsLambdaRegular`. -/
theorem IsLambdaRegular.lam_le_one {lam : ℝ} {μ : Measure ℝ} (h : IsLambdaRegular lam μ) :
    lam ≤ 1 := h.2.1

/-- Probability measure property from `IsLambdaRegular`. -/
theorem IsLambdaRegular.isProbabilityMeasure {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : IsProbabilityMeasure μ := h.2.2.1

/-- Nonnegative support `μ (Set.Iio 0) = 0` from `IsLambdaRegular`. -/
theorem IsLambdaRegular.measure_Iio_zero {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : μ (Set.Iio 0) = 0 := h.2.2.2.1

/-- Lebesgue absolute continuity from `IsLambdaRegular`. -/
theorem IsLambdaRegular.absolutelyContinuous {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : μ ≪ volume := h.2.2.2.2.1

/-- Convexity of `genCumHazardFun lam μ` on $\{x \ge 0 \mid 0 < S_\mu(x)\}$. -/
theorem IsLambdaRegular.convexOn_genCumHazardFun {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) :
    ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} (genCumHazardFun lam μ) := h.2.2.2.2.2

/-- Atomlessness (`NullSingletonClass`) from Lebesgue absolute continuity. -/
theorem IsLambdaRegular.nullSingletonClass {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : NullSingletonClass μ :=
  ⟨fun t ↦ h.absolutelyContinuous (measure_singleton t)⟩

/-- Continuity of `cdf μ` for a $\lambda$-regular measure. -/
theorem IsLambdaRegular.continuous_cdf {lam : ℝ} {μ : Measure ℝ} (h : IsLambdaRegular lam μ) :
    Continuous (cdf μ) := by
  let _ := h.isProbabilityMeasure; let _ := h.nullSingletonClass
  exact Measure.continuous_cdf_of_noAtoms μ

/-- Continuity of `survivalFun μ` for a $\lambda$-regular measure. -/
theorem IsLambdaRegular.continuous_survivalFun {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : Continuous (survivalFun μ) := by
  let _ := h.isProbabilityMeasure; let _ := h.nullSingletonClass
  exact continuous_survivalFun_of_noAtoms μ

/-- Initial survival `survivalFun μ 0 = 1` for a $\lambda$-regular measure. -/
theorem IsLambdaRegular.survivalFun_zero {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : survivalFun μ 0 = 1 := by
  let _ := h.isProbabilityMeasure; let _ := h.nullSingletonClass
  exact survivalFun_zero_eq_one_of_measure_Iio_eq_zero h.measure_Iio_zero

/-- Initial generalized cumulative hazard `genCumHazardFun lam μ 0 = 0`. -/
theorem IsLambdaRegular.genCumHazardFun_zero {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) : genCumHazardFun lam μ 0 = 0 :=
  genCumHazardFun_eq_zero_of_survivalFun_eq_one lam h.survivalFun_zero

/-- At $\lambda = 0$, `IsLambdaRegular 0 μ` coincides with `IsIFR μ` together with probability,
$[0, \infty)$-support, and Lebesgue absolute continuity. -/
theorem isLambdaRegular_zero_iff (μ : Measure ℝ) :
    IsLambdaRegular 0 μ ↔
      IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ μ ≪ volume ∧ IsIFR μ := by
  rw [isLambdaRegular_def, isIFR_iff_convexOn_cumHazardFun]
  have heq : genCumHazardFun 0 μ = cumHazardFun μ := funext (genCumHazardFun_zero_lam μ)
  rw [heq]
  exact ⟨fun ⟨_, _, hp, h0, hac, hconv⟩ ↦ ⟨hp, h0, hac, hconv⟩,
    fun ⟨hp, h0, hac, hconv⟩ ↦ ⟨le_rfl, zero_le_one, hp, h0, hac, hconv⟩⟩

end BasicAPI

/-! ### 3. Lipschitz regularity, right-hand hazard rate, and Lemma 1 -/

section HazardCalculus

private theorem exists_gt_survivalFun_pos {μ : Measure ℝ} (hcont : Continuous (survivalFun μ))
    {x : ℝ} (hx : 0 < survivalFun μ x) : ∃ x' > x, 0 < survivalFun μ x' := by
  have hmem := (hcont.continuousAt (x := x)) (Ioi_mem_nhds hx)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨x + r / 2, by linarith, hr (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Local Lipschitz property of `genCumHazardFun` on `[0, x]` wherever `0 < survivalFun μ x`. -/
theorem IsLambdaRegular.lipschitzOnWith_genCumHazardFun {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) {x : ℝ} (hx0 : 0 ≤ x) (hxS : 0 < survivalFun μ x) :
    ∃ K : ℝ≥0, LipschitzOnWith K (genCumHazardFun lam μ) (Set.Icc 0 x) := by
  obtain ⟨x', hxx', hx'S⟩ := exists_gt_survivalFun_pos h.continuous_survivalFun hxS
  set D := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  set R := genCumHazardFun lam μ
  have hsub : Set.Icc 0 x ⊆ D := fun t ht ↦
    ⟨ht.1, hxS.trans_le (antitone_survivalFun μ ht.2)⟩
  have hxD : x ∈ D := ⟨hx0, hxS⟩
  have hx'D : x' ∈ D := ⟨hx0.trans hxx'.le, hx'S⟩
  set M : ℝ := (R x' - R x) / (x' - x)
  have hM0 : 0 ≤ M := div_nonneg
    (sub_nonneg.mpr (monotoneOn_genCumHazardFun h.lam_nonneg μ hxS hx'S hxx'.le))
    (sub_pos.mpr hxx').le
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc 0 x → v ∈ Set.Icc 0 x → u ≤ v →
      dist (R u) (R v) ≤ M * dist u v := fun u v hu hv huv ↦ by
    rcases huv.eq_or_lt with rfl | huv_lt
    · simp
    have hmono : (R v - R u) / (v - u) ≤ M := by
      rcases hv.2.eq_or_lt with rfl | hvx
      · exact h.convexOn_genCumHazardFun.slope_mono_adjacent (hsub hu) hx'D huv_lt hxx'
      · exact (h.convexOn_genCumHazardFun.slope_mono_adjacent (hsub hu) hxD huv_lt hvx).trans
          (h.convexOn_genCumHazardFun.slope_mono_adjacent (hsub hv) hx'D hvx hxx')
    have hnn : 0 ≤ R v - R u := sub_nonneg.mpr <|
      monotoneOn_genCumHazardFun h.lam_nonneg μ (hsub hu).2 (hsub hv).2 huv
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact (div_le_iff₀ (sub_pos.mpr huv_lt)).mp hmono
  refine ⟨⟨M, hM0⟩, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rcases le_total u v with huv | hvu
  · exact hle hu hv huv
  · rw [dist_comm (R u), dist_comm u]; exact hle hv hu hvu

/-- Interval absolute continuity of `genCumHazardFun` on `[0, x]` wherever `0 < survivalFun μ x`.
-/
theorem IsLambdaRegular.absolutelyContinuousOnInterval_genCumHazardFun {lam : ℝ}
    {μ : Measure ℝ} (h : IsLambdaRegular lam μ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxS : 0 < survivalFun μ x) :
    AbsolutelyContinuousOnInterval (genCumHazardFun lam μ) 0 x := by
  obtain ⟨K, hK⟩ := h.lipschitzOnWith_genCumHazardFun hx0 hxS
  exact (hK.mono (Set.uIcc_of_le hx0).le).absolutelyContinuousOnInterval

private theorem mem_interior_posSurvivalDomain {μ : Measure ℝ} (hcont : Continuous (survivalFun μ))
    {x : ℝ} (hx0 : 0 < x) (hxS : 0 < survivalFun μ x) :
    x ∈ interior {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := by
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp ((hcont.continuousAt (x := x)) (Ioi_mem_nhds hxS))
  refine mem_interior.mpr ⟨Set.Ioo (max 0 (x - r)) (x + r), fun t ht ↦ ?_, isOpen_Ioo,
    ⟨max_lt hx0 (by linarith), by linarith⟩⟩
  refine ⟨(le_max_left 0 _).trans ht.1.le, hr (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [ht.1, le_max_right (0 : ℝ) (x - r)]
  · linarith [ht.2]

private theorem hasDerivWithinAt_genCumHazardFun_zero {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧
      HasDerivWithinAt (genCumHazardFun lam μ) r₀ (Set.Ici 0) 0 ∧
      r₀ = sInf (slope (genCumHazardFun lam μ) 0 ''
        {y : ℝ | 0 < y ∧ 0 < survivalFun μ y}) := by
  set D := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  set R := genCumHazardFun lam μ
  set S₀ := {y : ℝ | 0 < y ∧ 0 < survivalFun μ y}
  obtain ⟨x', hx'0, hx'S⟩ := exists_gt_survivalFun_pos h.continuous_survivalFun
    (by rw [h.survivalFun_zero]; exact one_pos)
  have h0D : (0 : ℝ) ∈ D := ⟨le_rfl, by rw [h.survivalFun_zero]; exact one_pos⟩
  have hne : (slope R 0 '' S₀).Nonempty := ⟨slope R 0 x', x', ⟨hx'0, hx'S⟩, rfl⟩
  have hbdd : BddBelow (slope R 0 '' S₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (monotoneOn_genCumHazardFun h.lam_nonneg μ h0D.2 hy.2 hy.1.le))
      hy.1.le
  set r₀ := sInf (slope R 0 '' S₀)
  have hr₀0 : 0 ≤ r₀ := le_csInf hne fun _ ⟨y, hy, hyeq⟩ ↦ by
    rw [← hyeq, slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (monotoneOn_genCumHazardFun h.lam_nonneg μ h0D.2 hy.2 hy.1.le))
      hy.1.le
  have htend : Tendsto (slope R 0) (𝓝[>] 0) (𝓝 r₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right r₀ hε)
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    have hzD : z ∈ D := ⟨hz.1.le, hy.2.trans_le (antitone_survivalFun μ hz.2.le)⟩
    have hz_ge : r₀ ≤ slope R 0 z := csInf_le hbdd ⟨z, ⟨hz.1, hzD.2⟩, rfl⟩
    have hz_le : slope R 0 z ≤ slope R 0 y :=
      h.convexOn_genCumHazardFun.monotoneOn_slope_gt h0D ⟨hzD, hz.1⟩ ⟨⟨hy.1.le, hy.2⟩, hy.1⟩
        hz.2.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hd_ioi : HasDerivWithinAt R r₀ (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by ext z; simp
    simpa [hdiff] using htend
  exact ⟨r₀, hr₀0, hasDerivWithinAt_Ioi_iff_Ici.mp hd_ioi, rfl⟩

/-- Monotonicity of the right-hand generalized hazard rate `genHazardRate` on the positive-survival
domain `{x ≥ 0 | 0 < survivalFun μ x}`. -/
theorem IsLambdaRegular.monotoneOn_genHazardRate {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) :
    MonotoneOn (genHazardRate lam μ) {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} := by
  set D := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  set R := genCumHazardFun lam μ
  have hIoi_eq : ∀ {t : ℝ}, 0 < t → 0 < survivalFun μ t →
      genHazardRate lam μ t = derivWithin R (Set.Ioi t) t := fun {t} ht0 htS ↦ by
    have ht : t ∈ interior D := mem_interior_posSurvivalDomain h.continuous_survivalFun ht0 htS
    have hd := h.convexOn_genCumHazardFun.hasDerivWithinAt_rightDeriv_of_mem_interior ht
    exact (hasDerivWithinAt_Ioi_iff_Ici.mp hd).derivWithin (uniqueDiffWithinAt_Ici t)
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hx0 | hx_pos
  · subst hx0
    rcases hxy.eq_or_lt with rfl | hy_pos
    · exact le_rfl
    obtain ⟨r₀, _, hd₀, hr₀_eq⟩ := hasDerivWithinAt_genCumHazardFun_zero h
    have hg₀ : genHazardRate lam μ 0 = r₀ := hd₀.derivWithin (uniqueDiffWithinAt_Ici 0)
    have hy_int : y ∈ interior D :=
      mem_interior_posSurvivalDomain h.continuous_survivalFun hy_pos hy.2
    have h0S : (0 : ℝ) ∈ {x : ℝ | 0 < survivalFun μ x} := by
      simpa only [Set.mem_ofPred_eq, h.survivalFun_zero] using one_pos
    have hr₀_le : r₀ ≤ slope R 0 y := by
      rw [hr₀_eq]
      exact csInf_le (by
        refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩
        rw [slope_def_field, sub_zero]
        exact div_nonneg (sub_nonneg.mpr
          (monotoneOn_genCumHazardFun h.lam_nonneg μ h0S hz.2 hz.1.le)) hz.1.le)
        ⟨y, ⟨hy_pos, hy.2⟩, rfl⟩
    have hs_le : slope R 0 y ≤ derivWithin R (Set.Iio y) y :=
      h.convexOn_genCumHazardFun.slope_le_leftDeriv_of_mem_interior
        ⟨le_rfl, h0S⟩ hy_int hy_pos
    have hlr : derivWithin R (Set.Iio y) y ≤ derivWithin R (Set.Ioi y) y :=
      h.convexOn_genCumHazardFun.leftDeriv_le_rightDeriv_of_mem_interior hy_int
    rw [hg₀, hIoi_eq hy_pos hy.2]
    exact hr₀_le.trans (hs_le.trans hlr)
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    rw [hIoi_eq hx_pos hx.2, hIoi_eq hy_pos hy.2]
    exact h.convexOn_genCumHazardFun.monotoneOn_rightDeriv
      (mem_interior_posSurvivalDomain h.continuous_survivalFun hx_pos hx.2)
      (mem_interior_posSurvivalDomain h.continuous_survivalFun hy_pos hy.2) hxy

/-- Nonnegativity of `genHazardRate` on the positive-survival domain. -/
theorem IsLambdaRegular.genHazardRate_nonneg {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) {x : ℝ} (hx0 : 0 ≤ x) (hxS : 0 < survivalFun μ x) :
    0 ≤ genHazardRate lam μ x := by
  obtain ⟨r₀, hr₀, hd₀, _⟩ := hasDerivWithinAt_genCumHazardFun_zero h
  have hg₀ : genHazardRate lam μ 0 = r₀ := hd₀.derivWithin (uniqueDiffWithinAt_Ici 0)
  have h0D : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
    ⟨le_rfl, by rw [h.survivalFun_zero]; exact one_pos⟩
  exact hr₀.trans (hg₀ ▸ h.monotoneOn_genHazardRate h0D ⟨hx0, hxS⟩ hx0)

/-- Fundamental theorem of calculus for `genCumHazardFun` and `genHazardRate`:
$R_\lambda(\mu, x) = \int_0^x r_\lambda(\mu, t)\,\mathrm{d}t$ on $\{x \ge 0 \mid 0 < S_\mu(x)\}$. -/
theorem IsLambdaRegular.genCumHazardFun_eq_integral_genHazardRate {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) {x : ℝ} (hx0 : 0 ≤ x) (hxS : 0 < survivalFun μ x) :
    genCumHazardFun lam μ x = ∫ t in (0 : ℝ)..x, genHazardRate lam μ t := by
  have hac := h.absolutelyContinuousOnInterval_genCumHazardFun hx0 hxS
  have hftc := hac.integral_deriv_eq_sub
  rw [h.genCumHazardFun_zero, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hac.ae_differentiableAt] with t hdiff htmem
  rw [Set.uIoc_of_le hx0] at htmem
  have hmem : t ∈ Set.uIcc 0 x := by rw [Set.uIcc_of_le hx0]; exact ⟨htmem.1.le, htmem.2⟩
  have hda : DifferentiableAt ℝ (genCumHazardFun lam μ) t := hdiff hmem
  rw [genHazardRate_def, hda.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)]

/-- Schweizer--Szech (2019), Lemma 1 characterization for $0 < \lambda \le 1$:
an absolutely continuous probability law $\mu$ supported on $[0, \infty)$ is $\lambda$-regular
iff $F_\mu(x) = 1 - (1 + \lambda R(x))^{-1/\lambda}$ on $\{x \ge 0 \mid 0 < S_\mu(x)\}$
for a non-decreasing convex function $R$ with $R(0) = 0$. -/
theorem isLambdaRegular_iff_exists_rpow {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hac : μ ≪ volume) :
    IsLambdaRegular lam μ ↔
      ∃ R : ℝ → ℝ, ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} R ∧
        MonotoneOn R {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} ∧ R 0 = 0 ∧
        ∀ x, 0 ≤ x → 0 < survivalFun μ x → cdf μ x = 1 - (1 + lam * R x) ^ (-1 / lam) := by
  let _ : NullSingletonClass μ := ⟨fun t ↦ hac (measure_singleton t)⟩
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  constructor
  · intro hreg
    refine ⟨genCumHazardFun lam μ, hreg.convexOn_genCumHazardFun,
      (monotoneOn_genCumHazardFun hlam0.le μ).mono fun _ hx ↦ hx.2,
      hreg.genCumHazardFun_zero, fun x _ hxS ↦ ?_⟩
    have hS := survivalFun_eq_rpow_genCumHazardFun hlam0 hxS
    rw [survivalFun_def] at hS
    linarith
  · rintro ⟨R, hconv, hmono, hR0, hcdf⟩
    refine ⟨hlam0.le, hlam1, ‹_›, h0, hac, ?_⟩
    refine hconv.congr fun x hx ↦ ?_
    have hx_cdf := hcdf x hx.1 hx.2
    have hSx : survivalFun μ x = (1 + lam * R x) ^ (-1 / lam) := by
      rw [survivalFun_def, hx_cdf, sub_sub_cancel]
    have hRx_nn : 0 ≤ R x := by
      have h0D : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := ⟨le_rfl, by rw [hS0]; norm_num⟩
      simpa [hR0] using hmono h0D hx hx.1
    have hpos : 0 < 1 + lam * R x := by positivity
    rw [genCumHazardFun_of_ne_zero hlam0.ne', hSx, ← Real.rpow_mul hpos.le]
    have hpow : (-1 / lam) * (-lam) = 1 := by field_simp [hlam0.ne']
    rw [hpow, Real.rpow_one, add_sub_cancel_left, mul_div_cancel_left₀ _ hlam0.ne']

/-- Density constructor for `IsLambdaRegular`: if $\mu$ is a probability law on $[0, \infty)$ with
density $f$ satisfying $f(x) = r(x) S_\mu(x)^{1+\lambda}$ a.e. on $\{x \ge 0 \mid 0 < S_\mu(x)\}$
for a non-decreasing function $r$, then $\mu$ is $\lambda$-regular. -/
theorem isLambdaRegular_of_withDensity_nondecreasing_hazard {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    {f r : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f)
    (hrmono : MonotoneOn r {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x})
    (hfeq : ∀ᵐ x ∂volume, 0 ≤ x → 0 < survivalFun μ x → f x = r x * survivalFun μ x ^ (1 + lam)) :
    IsLambdaRegular lam μ := by
  have hac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  let _ : NullSingletonClass μ := ⟨fun t ↦ hac (measure_singleton t)⟩
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hD_conv : Convex ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} :=
    Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
      ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hRep : ∀ x, 0 ≤ x → 0 < survivalFun μ x →
      genCumHazardFun lam μ x = ∫ t in (0 : ℝ)..x, r t := fun x hx0 hxS ↦ by
    have hac_cdf := TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
      hμ hfm hnn 0 x
    have hac_S : AbsolutelyContinuousOnInterval (survivalFun μ) 0 x := by
      have heq : survivalFun μ = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
      rw [heq]
      exact (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub hac_cdf
    have hS_pos_Icc : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 < survivalFun μ t := fun t ht ↦ by
      rw [Set.uIcc_of_le hx0] at ht
      exact hxS.trans_le (antitone_survivalFun μ ht.2)
    have hR_ac : AbsolutelyContinuousOnInterval (genCumHazardFun lam μ) 0 x := by
      rcases hlam0.eq_or_lt with rfl | hlam_pos
      · have heq : genCumHazardFun 0 μ = fun t ↦ -Real.log (survivalFun μ t) := by
          ext t; rw [genCumHazardFun_zero_lam, cumHazardFun_def]
        rw [heq]
        exact (hac_S.log fun t ht ↦ (hS_pos_Icc t ht).ne').neg
      · have hcd : ContDiffOn ℝ 1 (fun s : ℝ ↦ (s ^ (-lam) - 1) / lam)
            (Set.Ioi (survivalFun μ x / 2)) :=
          ((contDiffOn_id.rpow_const_of_ne fun s hs ↦
            ne_of_gt (lt_trans (half_pos hxS) hs)).sub contDiffOn_const).div_const _
        have hφ_lip : LocallyLipschitzOn (Set.Ioi (survivalFun μ x / 2))
            (fun s : ℝ ↦ (s ^ (-lam) - 1) / lam) :=
          hcd.locallyLipschitzOn (convex_Ioi _)
        have hcomp := hφ_lip.comp_absolutelyContinuousOnInterval
          (fun t ht ↦ lt_of_lt_of_le (half_lt_self hxS) (by
            rw [Set.uIcc_of_le hx0] at ht; exact antitone_survivalFun μ ht.2)) hac_S
        refine hcomp.congr fun t _ ↦ ?_
        simp only [Function.comp_apply, genCumHazardFun_of_ne_zero hlam_pos.ne']
    have hae_deriv : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) x →
        HasDerivAt (genCumHazardFun lam μ) (r t) t := by
      filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn, hfeq]
        with t hcdf_d hft htmem
      rw [Set.uIoc_of_le hx0] at htmem
      have htS : 0 < survivalFun μ t := hxS.trans_le (antitone_survivalFun μ htmem.2)
      have hSd : HasDerivAt (survivalFun μ) (-f t) t := by
        have h1 := (hasDerivAt_const t (1 : ℝ)).sub hcdf_d
        simpa only [zero_sub] using h1.congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ survivalFun_def μ u)
      have hft_eq : f t = r t * survivalFun μ t ^ (1 + lam) := hft htmem.1.le htS
      rcases hlam0.eq_or_lt with rfl | hlam_pos
      · have hd := (hSd.log htS.ne').neg.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
          show genCumHazardFun 0 μ u = -(Real.log (survivalFun μ u)) by
            rw [genCumHazardFun_zero_lam, cumHazardFun_def])
        refine hd.congr_deriv ?_
        rw [hft_eq, add_zero, Real.rpow_one]
        field_simp [htS.ne']
      · have hrp :=
          ((hSd.rpow_const (Or.inl htS.ne')).sub_const 1 |>.div_const lam).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦
            show genCumHazardFun lam μ u = (survivalFun μ u ^ (-lam) - 1) / lam by
              exact genCumHazardFun_of_ne_zero hlam_pos.ne' μ u)
        refine hrp.congr_deriv ?_
        rw [hft_eq, show -lam - 1 = -(1 + lam) by ring, Real.rpow_neg htS.le]
        field_simp [hlam_pos.ne', (Real.rpow_pos_of_pos htS (1 + lam)).ne']
    have hftc := hR_ac.integral_deriv_eq_sub
    rw [genCumHazardFun_eq_zero_of_survivalFun_eq_one lam hS0, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_congr_ae (hae_deriv.mono fun t ht hmem ↦ (ht hmem).deriv)
  have hconv_le : ∀ ⦃u v : ℝ⦄, u ∈ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} →
      v ∈ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} → u ≤ v →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      genCumHazardFun lam μ (a * u + b * v) ≤
        a * genCumHazardFun lam μ u + b * genCumHazardFun lam μ v := by
    intro u v hu hv huv a b ha hb hab
    rcases huv.eq_or_lt with rfl | hlt
    · have : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
      rw [this, ← add_mul, hab, one_mul]
    set z := a * u + b * v
    have hzD : z ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
      hD_conv hu hv ha hb hab
    have huz : u ≤ z := by
      calc u = (a + b) * u := by rw [hab, one_mul]
        _ = a * u + b * u := add_mul a b u
        _ ≤ a * u + b * v := by gcongr
    have hzv : z ≤ v := by
      calc a * u + b * v ≤ a * v + b * v := by gcongr
        _ = (a + b) * v := (add_mul a b v).symm
        _ = v := by rw [hab, one_mul]
    have hr_int_0v : MonotoneOn r (Set.uIcc 0 v) := by
      rw [Set.uIcc_of_le hv.1]
      exact hrmono.mono fun t ht ↦ ⟨ht.1, hv.2.trans_le (antitone_survivalFun μ ht.2)⟩
    have hint_0u : IntervalIntegrable r volume 0 u :=
      (hr_int_0v.mono (by
        rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hv.1]
        exact Set.Icc_subset_Icc_right (huz.trans hzv))).intervalIntegrable
    have hint_0z : IntervalIntegrable r volume 0 z :=
      (hr_int_0v.mono (by
        rw [Set.uIcc_of_le hzD.1, Set.uIcc_of_le hv.1]
        exact Set.Icc_subset_Icc_right hzv)).intervalIntegrable
    have hint_uz : IntervalIntegrable r volume u z :=
      (hr_int_0v.mono (by
        rw [Set.uIcc_of_le huz, Set.uIcc_of_le hv.1]
        exact Set.Icc_subset_Icc hu.1 hzv)).intervalIntegrable
    have hint_zv : IntervalIntegrable r volume z v :=
      (hr_int_0v.mono (by
        rw [Set.uIcc_of_le hzv, Set.uIcc_of_le hv.1]
        exact Set.Icc_subset_Icc_left hzD.1)).intervalIntegrable
    have h1 : ∫ t in u..z, r t ≤ (z - u) * r z := by
      have hle := intervalIntegral.integral_mono_on huz hint_uz intervalIntegrable_const
        fun t ht ↦ hrmono ⟨hu.1.trans ht.1, hzD.2.trans_le (antitone_survivalFun μ ht.2)⟩ hzD ht.2
      simpa [mul_comm] using hle
    have h2 : (v - z) * r z ≤ ∫ t in z..v, r t := by
      have hle := intervalIntegral.integral_mono_on hzv intervalIntegrable_const hint_zv
        fun t ht ↦ hrmono hzD ⟨hzD.1.trans ht.1, hv.2.trans_le (antitone_survivalFun μ ht.2)⟩ ht.1
      simpa [mul_comm] using hle
    have hsu : (∫ t in (0 : ℝ)..z, r t) - (∫ t in (0 : ℝ)..u, r t) = ∫ t in u..z, r t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_0u hint_uz]
    have hsv : (∫ t in (0 : ℝ)..v, r t) - (∫ t in (0 : ℝ)..z, r t) = ∫ t in z..v, r t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_0z hint_zv]
    have hdiff : b * (v - z) = a * (z - u) := by
      calc b * (v - (a * u + b * v)) = b * ((a + b) * v - (a * u + b * v)) := by rw [hab, one_mul]
        _ = a * (a * u + b * v - (a + b) * u) := by ring
        _ = a * (a * u + b * v - u) := by rw [hab, one_mul]
    rw [hRep u hu.1 hu.2, hRep v hv.1 hv.2, hRep z hzD.1 hzD.2]
    have hmul1 : a * (∫ t in (0 : ℝ)..z, r t) - a * (∫ t in (0 : ℝ)..u, r t) ≤
        a * ((z - u) * r z) := by nlinarith
    have hmul2 : b * ((v - z) * r z) ≤
        b * (∫ t in (0 : ℝ)..v, r t) - b * (∫ t in (0 : ℝ)..z, r t) := by nlinarith
    have hdiff_r : a * ((z - u) * r z) = b * ((v - z) * r z) := by
      calc a * ((z - u) * r z) = a * (z - u) * r z := by ring
        _ = b * (v - z) * r z := by rw [hdiff]
        _ = b * ((v - z) * r z) := by ring
    have hsum : (a + b) * (∫ t in (0 : ℝ)..z, r t) ≤
        a * (∫ t in (0 : ℝ)..u, r t) + b * (∫ t in (0 : ℝ)..v, r t) := by
      linarith
    rwa [hab, one_mul] at hsum
  refine ⟨hlam0, hlam1, ‹_›, h0, hac, hD_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hconv_le hx hy hxy ha hb hab
  · rw [add_comm (a * x), add_comm (a * _)]
    exact hconv_le hy hx hyx hb ha (by linarith)

end HazardCalculus

/-! ### 4. Scale invariance, finite positive mean, and generalized Pareto laws -/

section ScalingMeanAndPareto

/-- Scale invariance of $\lambda$-regularity under positive linear rescaling $V \mapsto c V$. -/
theorem IsLambdaRegular.map_mul {lam : ℝ} {μ : Measure ℝ} (h : IsLambdaRegular lam μ)
    {c : ℝ} (hc : 0 < c) : IsLambdaRegular lam (μ.map (c * ·)) := by
  let _ := h.isProbabilityMeasure
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have hprob : IsProbabilityMeasure (μ.map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr ‹_›
  have hIio : (μ.map (c * ·)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio]
    have hpre : (c * ·) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
      ext x; simp [hc]
    rw [hpre, h.measure_Iio_zero]
  have hac : (μ.map (c * ·)) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    rw [Measure.map_apply hmeas hs]
    refine h.absolutelyContinuous ?_
    rw [Real.volume_preimage_mul_left hc.ne', hvol, mul_zero]
  have hS_map : ∀ t : ℝ, survivalFun (μ.map (c * ·)) t = survivalFun μ (t / c) := fun t ↦ by
    rw [survivalFun_def, survivalFun_def, cdf_eq_real, cdf_eq_real,
      measureReal_def, measureReal_def, Measure.map_apply hmeas measurableSet_Iic]
    have hpre : (c * ·) ⁻¹' Set.Iic t = Set.Iic (t / c) := by
      ext y; simp [le_div_iff₀ hc, mul_comm]
    rw [hpre]
  have hR_map : ∀ t : ℝ, genCumHazardFun lam (μ.map (c * ·)) t = genCumHazardFun lam μ (t / c) :=
    fun t ↦ by
      simp only [genCumHazardFun_def, cumHazardFun_def, hS_map t]
  refine ⟨h.lam_nonneg, h.lam_le_one, hprob, hIio, hac, ?_⟩
  have hD : {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (μ.map (c * ·)) t} =
      (fun t ↦ t / c) ⁻¹' {y : ℝ | 0 ≤ y ∧ 0 < survivalFun μ y} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS_map t]
    exact ⟨fun ⟨ht0, htS⟩ ↦ ⟨div_nonneg ht0 hc.le, htS⟩,
      fun ⟨hd0, htS⟩ ↦ ⟨(div_nonneg_iff.mp hd0).elim And.left fun ⟨_, hneg⟩ ↦
        (hc.not_ge hneg).elim, htS⟩⟩
  rw [hD]
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
    have hx' := (h.convexOn_genCumHazardFun.1 hx hy ha hb hab).2
    refine ⟨div_nonneg (add_nonneg (mul_nonneg ha (by nlinarith [div_mul_cancel₀ x hc.ne']))
      (mul_nonneg hb (by nlinarith [div_mul_cancel₀ y hc.ne']))) hc.le, ?_⟩
    simpa [smul_eq_mul, add_div, mul_div_assoc] using hx'
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, smul_eq_mul, hR_map] at hx hy ⊢
    have hcv := h.convexOn_genCumHazardFun.2 hx hy ha hb hab
    simpa [smul_eq_mul, add_div, mul_div_assoc] using hcv

private theorem integrableOn_rpow_one_add_Ioi {c lam x₀ : ℝ} (hc : 0 < c) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hx₀ : 0 ≤ x₀) :
    IntegrableOn (fun x : ℝ ↦ (1 + lam * c * x) ^ (-1 / lam)) (Set.Ioi x₀) volume := by
  have hα : 0 < lam * c := mul_pos hlam0 hc
  have hneg : -1 / lam < -1 := by
    rw [div_lt_iff₀ hlam0]; linarith
  have hle : ∀ x ∈ Set.Ioi (max x₀ 1),
      (1 + lam * c * x) ^ (-1 / lam) ≤ (lam * c) ^ (-1 / lam) * x ^ (-1 / lam) := by
    intro x hx
    have hx1 : 1 < x := (le_max_right x₀ 1).trans_lt hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    calc (1 + lam * c * x) ^ (-1 / lam)
        ≤ (lam * c * x) ^ (-1 / lam) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) ?_
          exact (div_neg_of_neg_of_pos (by norm_num) hlam0).le
      _ = (lam * c) ^ (-1 / lam) * x ^ (-1 / lam) :=
          Real.mul_rpow (by positivity) hx0.le
  have hint_tail : IntegrableOn (fun x : ℝ ↦ (1 + lam * c * x) ^ (-1 / lam))
      (Set.Ioi (max x₀ 1)) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt hneg (by positivity : 0 < max x₀ 1)).const_mul
      ((lam * c) ^ (-1 / lam))).mono' ?_ ?_
    · refine (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ Or.inl ?_).aestronglyMeasurable measurableSet_Ioi
      have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
      positivity
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
      have hpos1 : 0 ≤ (1 + lam * c * x) ^ (-1 / lam) := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg hpos1]
      exact hle x hx
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ (1 + lam * c * x) ^ (-1 / lam))
      (Set.Ioc x₀ (max x₀ 1)) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 + lam * c * x) ^ (-1 / lam))
        (Set.Icc x₀ (max x₀ 1)) := by
      refine ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun x hx ↦ Or.inl ?_
      have hxnn : 0 ≤ x := hx₀.trans hx.1
      positivity
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit : Set.Ioi x₀ = Set.Ioc x₀ (max x₀ 1) ∪ Set.Ioi (max x₀ 1) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; exact (le_or_gt x (max x₀ 1)).imp (fun hle ↦ ⟨hx, hle⟩) id
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact (le_max_left x₀ 1).trans_lt hx
  rw [hsplit]
  exact hint_Ioc.union hint_tail

/-- Every $\lambda$-regular law with $0 \le \lambda < 1$ has integrable survival function on
$(0, \infty)$. -/
theorem IsLambdaRegular.integrableOn_survivalFun_Ioi {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) (hlam1 : lam < 1) :
    IntegrableOn (survivalFun μ) (Set.Ioi 0) volume := by
  let _ := h.isProbabilityMeasure
  obtain ⟨x₁, hx₁0, hx₁_lt⟩ : ∃ x₁ > (0 : ℝ), survivalFun μ x₁ < 1 := by
    have ht := tendsto_survivalFun_atTop μ (Iio_mem_nhds zero_lt_one)
    obtain ⟨M, hM⟩ := eventually_atTop.mp ht
    exact ⟨max M 1, by positivity, hM _ (le_max_left M 1)⟩
  rcases (survivalFun_nonneg μ x₁).eq_or_lt with hx₁_zero | hx₁_pos
  · have hsub : IntegrableOn (survivalFun μ) (Set.Ioc 0 x₁) volume :=
      (integrableOn_survivalFun_Ioc μ 0 x₁)
    have hzero : IntegrableOn (survivalFun μ) (Set.Ioi x₁) volume := by
      refine (integrableOn_zero).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      exact le_antisymm (survivalFun_nonneg μ x)
        ((antitone_survivalFun μ hx.le).trans hx₁_zero.symm.le)
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x₁ ∪ Set.Ioi x₁ := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hx ↦ (le_or_gt x x₁).imp (fun hle ↦ ⟨hx, hle⟩) id,
        fun h2 ↦ h2.elim And.left hx₁0.trans⟩
    rw [hsplit]; exact hsub.union hzero
  · set R := genCumHazardFun lam μ
    have hRx₁_pos : 0 < R x₁ := by
      dsimp only [R]
      rcases h.lam_nonneg.eq_or_lt with rfl | hlam0
      · rw [genCumHazardFun_zero_lam, cumHazardFun_def, neg_pos]
        exact Real.log_neg hx₁_pos hx₁_lt
      · rw [genCumHazardFun_of_ne_zero hlam0.ne']
        refine div_pos (sub_pos.mpr ?_) hlam0
        rw [Real.rpow_neg hx₁_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hx₁_pos lam)]
        exact Real.rpow_lt_one hx₁_pos.le hx₁_lt hlam0
    set c : ℝ := R x₁ / x₁
    have hc_pos : 0 < c := div_pos hRx₁_pos hx₁0
    have hR_ge : ∀ x ≥ x₁, 0 < survivalFun μ x → c * x ≤ R x := fun x hxx₁ hxS ↦ by
      rcases hxx₁.eq_or_lt with rfl | hlt
      · simp [c, div_mul_cancel₀ _ hx₁0.ne']
      have h0D : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
        ⟨le_rfl, by rw [h.survivalFun_zero]; exact one_pos⟩
      have hxD : x ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := ⟨hx₁0.le.trans hlt.le, hxS⟩
      have hslope := h.convexOn_genCumHazardFun.slope_mono_adjacent h0D hxD hx₁0 hlt
      rw [h.genCumHazardFun_zero, sub_zero, sub_zero] at hslope
      have hslope' : c ≤ (R x - R x₁) / (x - x₁) := hslope
      have : c * (x - x₁) ≤ R x - R x₁ := (le_div_iff₀ (sub_pos.mpr hlt)).mp hslope'
      have hcx₁ : c * x₁ = R x₁ := div_mul_cancel₀ _ hx₁0.ne'
      linarith
    have hIoc : IntegrableOn (survivalFun μ) (Set.Ioc 0 x₁) volume :=
      integrableOn_survivalFun_Ioc μ 0 x₁
    have hIoi : IntegrableOn (survivalFun μ) (Set.Ioi x₁) volume := by
      rcases h.lam_nonneg.eq_or_lt with rfl | hlam0
      · have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Set.Ioi x₁) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : -c < 0) x₁)
        refine hexp.mono' (measurable_survivalFun μ).aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : x₁ < x) ↦ ?_
        rw [Real.norm_of_nonneg (survivalFun_nonneg μ x)]
        rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hxS
        · rw [← hx0]; positivity
        · rw [survivalFun_eq_exp_neg_genCumHazardFun hxS, Real.exp_le_exp]
          linarith [hR_ge x hx.le hxS]
      · have hrpow := integrableOn_rpow_one_add_Ioi hc_pos hlam0 hlam1 hx₁0.le
        refine hrpow.mono' (measurable_survivalFun μ).aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : x₁ < x) ↦ ?_
        rw [Real.norm_of_nonneg (survivalFun_nonneg μ x)]
        rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hxS
        · have hx_nn : 0 ≤ x := hx₁0.le.trans hx.le
          rw [← hx0]; exact Real.rpow_nonneg (by positivity) _
        · rw [survivalFun_eq_rpow_genCumHazardFun hlam0 hxS]
          have hx_nn : 0 ≤ x := hx₁0.le.trans hx.le
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hlam0.le)
          have := hR_ge x hx.le hxS
          nlinarith [hlam0]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x₁ ∪ Set.Ioi x₁ := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hx ↦ (le_or_gt x x₁).imp (fun hle ↦ ⟨hx, hle⟩) id,
        fun h2 ↦ h2.elim And.left hx₁0.trans⟩
    rw [hsplit]; exact hIoc.union hIoi

/-- Every $\lambda$-regular law with $0 \le \lambda < 1$ has finite mean (`Integrable id μ`). -/
theorem IsLambdaRegular.integrable_id {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) (hlam1 : lam < 1) : Integrable id μ := by
  let _ := h.isProbabilityMeasure
  have hS_int := h.integrableOn_survivalFun_Ioi hlam1
  have hnn : ∀ᵐ x ∂μ, (0 : ℝ) ≤ id x := by
    rw [ae_iff]; convert h.measure_Iio_zero using 2; ext x; simp
  have hlt : ∫⁻ x : ℝ, ENNReal.ofReal (id x) ∂μ < ⊤ := by
    rw [lintegral_eq_lintegral_meas_lt μ hnn aemeasurable_id]
    have heq : (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), μ {a : ℝ | t < id a}) =
        ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rfl
    rw [heq]
    exact ((lintegral_ofReal_ne_top_iff_integrable (measurable_survivalFun μ).aestronglyMeasurable
      (ae_of_all _ fun t ↦ survivalFun_nonneg μ t)).mpr hS_int).lt_top
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  exact hlt

/-- Every $\lambda$-regular law with $0 \le \lambda < 1$ has strictly positive mean. -/
theorem IsLambdaRegular.integral_id_pos {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) (hlam1 : lam < 1) : 0 < ∫ x : ℝ, x ∂μ := by
  let _ := h.isProbabilityMeasure
  have hint := h.integrable_id hlam1
  rw [← integral_survivalFun_Ioi_zero_eq_integral h.measure_Iio_zero hint]
  have hhalf : (1 / 2 : ℝ) < survivalFun μ 0 := by rw [h.survivalFun_zero]; norm_num
  obtain ⟨r, hr0, hr⟩ :=
    Metric.mem_nhds_iff.mp ((h.continuous_survivalFun.continuousAt (x := 0)) (Ioi_mem_nhds hhalf))
  have hsub : Set.Ioc 0 (r / 2) ⊆ Set.Ioi 0 := fun t ht ↦ ht.1
  have hge : ∀ t ∈ Set.Ioc 0 (r / 2), (1 / 2 : ℝ) ≤ survivalFun μ t := fun t ht ↦ by
    have hd : dist t 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
    exact (hr hd).le
  have hIoc : (1 / 2 : ℝ) * (r / 2) ≤ ∫ t in Set.Ioc 0 (r / 2), survivalFun μ t := by
    have hconst := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_survivalFun_Ioc μ 0 (r / 2)) measurableSet_Ioc hge
    simpa [Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ r / 2), mul_comm] using hconst
  have htail : ∫ t in Set.Ioc 0 (r / 2), survivalFun μ t ≤ ∫ t in Set.Ioi 0, survivalFun μ t :=
    setIntegral_mono_set (h.integrableOn_survivalFun_Ioi hlam1)
      (ae_of_all _ fun t ↦ survivalFun_nonneg μ t) (Eventually.of_forall hsub)
  have hpos : 0 < (1 / 2 : ℝ) * (r / 2) := by positivity
  exact hpos.trans_le (hIoc.trans htail)

/-- Generalized Pareto / Lomax distributions `generalizedParetoMeasure s ξ` with $s > 0$ and
$0 \le \xi \le 1$ belong to $\mathcal{P}_\xi$. -/
theorem generalizedParetoMeasure_isLambdaRegular {s ξ : ℝ} (hs : 0 < s) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) : IsLambdaRegular ξ (TauCeti.Probability.generalizedParetoMeasure s ξ) := by
  set μ := TauCeti.Probability.generalizedParetoMeasure s ξ
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have hIio : μ (Set.Iio 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact (TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure s ξ).mono
      fun _ hx hlt ↦ hx.1.not_gt hlt
  have hac : μ ≪ volume := by
    rw [show μ = volume.withDensity (TauCeti.Probability.generalizedParetoPDF s ξ) from
      TauCeti.Probability.generalizedParetoMeasure_eq_withDensity s ξ]
    exact withDensity_absolutelyContinuous _ _
  rcases hξ0.eq_or_lt with rfl | hξ_pos
  · rw [isLambdaRegular_zero_iff]
    refine ⟨hprob, hIio, hac, ?_⟩
    rw [show μ = expMeasure s⁻¹ from TauCeti.Probability.generalizedParetoMeasure_zero]
    exact isIFR_expMeasure (inv_pos.mpr hs)
  · refine ⟨hξ_pos.le, hξ1, hprob, hIio, hac, ?_⟩
    have hD : {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} = Set.Ici 0 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
      intro hx
      have hpos : 0 < 1 + ξ * x / s := add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (mul_nonneg hξ_pos.le hx) hs.le)
      rw [survivalFun_def, TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs
        hξ_pos.ne' hx hpos, sub_sub_cancel]
      exact Real.rpow_pos_of_pos hpos _
    rw [hD]
    have heq : Set.EqOn (genCumHazardFun ξ μ) (fun x ↦ x / s) (Set.Ici 0) := fun x hx ↦ by
      have hx0 : 0 ≤ x := hx
      have hpos : 0 < 1 + ξ * x / s := add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (mul_nonneg hξ_pos.le hx0) hs.le)
      have hSx : survivalFun μ x = (1 + ξ * x / s) ^ (-1 / ξ) := by
        rw [survivalFun_def, TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs
          hξ_pos.ne' hx0 hpos, sub_sub_cancel]
      rw [genCumHazardFun_of_ne_zero hξ_pos.ne', hSx, ← Real.rpow_mul hpos.le]
      have hpow : (-1 / ξ) * (-ξ) = 1 := by field_simp [hξ_pos.ne']
      rw [hpow, Real.rpow_one, add_sub_cancel_left]
      field_simp [hξ_pos.ne', hs.ne']
    refine (ConvexOn.congr (f := fun x : ℝ ↦ x / s) ?_ heq.symm)
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, add_div, mul_div_assoc]; exact le_rfl

end ScalingMeanAndPareto

/-! ### 5. Barlow--Proschan (1981), Chapter 4, Lemma 7.1 -/

section BarlowLemma

/-- **Barlow--Proschan (1981), Chapter 4, Lemma 7.1**: if $g$ satisfies
$\int_0^\infty g(x)\,\mathrm{d}x = 0$, changes sign from nonnegative on $(0, c]$ to nonpositive on
$(c, \infty)$ for some $c \ge 0$, and $h$ is antitone on $[0, \infty)$, then
$\int_0^\infty h(x) g(x)\,\mathrm{d}x \ge 0$. -/
theorem integral_nonneg_of_antitone_mul_sign_change {g h : ℝ → ℝ}
    (hh : AntitoneOn h (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c)
    (hg_nonneg : ∀ x ∈ Set.Ioc 0 c, 0 ≤ g x) (hg_nonpos : ∀ x ∈ Set.Ioi c, g x ≤ 0)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hg_zero : ∫ x in Set.Ioi (0 : ℝ), g x = 0)
    (hhg_int : IntegrableOn (fun x ↦ h x * g x) (Set.Ioi 0) volume) :
    0 ≤ ∫ x in Set.Ioi (0 : ℝ), h x * g x := by
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), h c * g x ≤ h x * g x := fun x hx ↦ by
    rcases le_or_gt x c with hxc | hcx
    · have hhx : h c ≤ h x :=
        hh (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le) (Set.mem_Ici.mpr hc) hxc
      exact mul_le_mul_of_nonneg_right hhx (hg_nonneg x ⟨hx, hxc⟩)
    · have hhx : h x ≤ h c :=
        hh (Set.mem_Ici.mpr hc) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le) hcx.le
      exact mul_le_mul_of_nonpos_right hhx (hg_nonpos x hcx)
  have hint := setIntegral_mono_on (hg_int.const_mul (h c)) hhg_int measurableSet_Ioi hpt
  rw [integral_const_mul, hg_zero, mul_zero] at hint
  exact hint

/-- Continuous $g(0) > 0$ specialization of Barlow's lemma: continuity on $[0, \infty)$, $g(0) > 0$,
and at most one sign change on $[0, \infty)$ automatically enforce a transition from nonnegative to
nonpositive. -/
theorem integral_nonneg_of_antitone_mul_continuous_pos_zero {g h : ℝ → ℝ}
    (hh : AntitoneOn h (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : 0 < g 0)
    (hg_one_sign : ¬ ∃ x y z : ℝ, 0 ≤ x ∧ x < y ∧ y < z ∧ g x * g y < 0 ∧ g y * g z < 0)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hg_zero : ∫ x in Set.Ioi (0 : ℝ), g x = 0)
    (hhg_int : IntegrableOn (fun x ↦ h x * g x) (Set.Ioi 0) volume) :
    0 ≤ ∫ x in Set.Ioi (0 : ℝ), h x * g x := by
  by_cases hneg : ∃ y > (0 : ℝ), g y < 0
  · set S := {y : ℝ | 0 ≤ y ∧ g y < 0}
    have hS_ne : S.Nonempty := by obtain ⟨y, hy0, hy⟩ := hneg; exact ⟨y, hy0.le, hy⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hy ↦ hy.1⟩
    set c := sInf S
    have hc_pos : 0 < c := by
      have hmem := (hg_cont.continuousWithinAt (Set.mem_Ici.mpr le_rfl)) (Ioi_mem_nhds hg0)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
      have hle : δ ≤ c := le_csInf hS_ne fun y hy ↦ by
        by_contra! hy_lt
        have hdist : y ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici 0 :=
          ⟨by simp [abs_of_nonneg hy.1, hy_lt], hy.1⟩
        exact (hδ hdist).not_gt hy.2
      exact hδ0.trans_le hle
    have hg_c : ContinuousAt g c := hg_cont.continuousAt (Ici_mem_nhds hc_pos)
    have hgc_nonneg : 0 ≤ g c := by
      by_contra! hlt
      obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (hg_c (Iio_mem_nhds hlt))
      set u : ℝ := max 0 (c - δ / 2)
      have hu0 : 0 ≤ u := le_max_left _ _
      have huc : u < c := max_lt hc_pos (by linarith)
      have hudist : dist u c < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huc)]
        have : c - δ / 2 ≤ u := le_max_right _ _
        linarith
      exact huc.not_ge (csInf_le hS_bdd ⟨hu0, hδ hudist⟩)
    have hnonneg : ∀ x ∈ Set.Ioc 0 c, 0 ≤ g x := fun x hx ↦ by
      by_contra! hxneg
      have hxeq : x = c := le_antisymm hx.2 (csInf_le hS_bdd ⟨hx.1.le, hxneg⟩)
      rw [hxeq] at hxneg
      exact hxneg.not_ge hgc_nonneg
    have hnonpos : ∀ z ∈ Set.Ioi c, g z ≤ 0 := fun z hz ↦ by
      by_contra! hgz
      obtain ⟨y, hyS, hyz⟩ := exists_lt_of_csInf_lt hS_ne hz
      have hcy : c < y := by
        by_contra! hyc
        rcases hyS.1.eq_or_lt with hy0 | hy0
        · rw [← hy0] at hyS; exact hg0.not_gt hyS.2
        · exact hyS.2.not_ge (hnonneg y ⟨hy0, hyc⟩)
      exact hg_one_sign ⟨0, y, z, le_rfl, hc_pos.trans hcy, hyz,
        mul_neg_of_pos_of_neg hg0 hyS.2, mul_neg_of_neg_of_pos hyS.2 hgz⟩
    exact integral_nonneg_of_antitone_mul_sign_change hh hc_pos.le hnonneg hnonpos
      hg_int hg_zero hhg_int
  · push Not at hneg
    have hae0 : g =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hneg) hg_int).mp hg_zero
    have hae0' : ∀ᵐ x ∂volume, x ∈ Set.Ioi (0 : ℝ) → g x = 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mp hae0
    have heq0 : ∫ x in Set.Ioi (0 : ℝ), h x * g x = 0 := by
      calc ∫ x in Set.Ioi (0 : ℝ), h x * g x
          = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) :=
            setIntegral_congr_ae measurableSet_Ioi
              (hae0'.mono fun x hx hmem ↦ by simp [hx hmem])
        _ = 0 := by simp
    exact heq0.ge

end BarlowLemma

/-! ### 6. Convex-hazard survival comparison and Schweizer--Szech Proposition 10 -/

section SurvivalComparison

/-- Convex-hazard survival comparison inequality: if $0 \le \lambda < 1$, $\mu$ is
$\lambda$-regular, and a bounded continuous kernel $A : (0, 1] \to \mathbb{R}$ changes sign at
most once from nonpositive on $(0, s_c]$ to nonnegative on $[s_c, 1]$ with
$\int_0^1 A(s) s^{-\lambda}\,\mathrm{d}s \ge 0$, then
$\int_0^\infty A(S_\mu(x)) S_\mu(x)\,\mathrm{d}x \ge 0$. -/
theorem integral_mul_survivalFun_nonneg_of_sign_change {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) (hlam1 : lam < 1) {A : ℝ → ℝ}
    (hAcont : ContinuousOn A (Set.Ioc 0 1))
    (hAbdd : ∃ M : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |A s| ≤ M)
    {s_c : ℝ} (hs_c0 : 0 < s_c) (hs_c1 : s_c < 1)
    (hA_neg : ∀ s ∈ Set.Ioc 0 s_c, A s ≤ 0)
    (hA_pos : ∀ s ∈ Set.Icc s_c 1, 0 ≤ A s)
    (hA_int : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) 1, A s * s ^ (-lam)) :
    0 ≤ ∫ x in Set.Ioi (0 : ℝ), A (survivalFun μ x) * survivalFun μ x := by
  let _ := h.isProbabilityMeasure
  set S := survivalFun μ
  set R := genCumHazardFun lam μ
  obtain ⟨M, hM⟩ := hAbdd
  have hM0 : 0 ≤ M := (abs_nonneg (A 1)).trans (hM 1 ⟨zero_lt_one, le_rfl⟩)
  -- Find x_c > 0 with S(x_c) = s_c by Intermediate Value Theorem.
  obtain ⟨x_hi, hx_hi0, hx_hi_lt⟩ : ∃ x₁ > (0 : ℝ), S x₁ < s_c := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_survivalFun_atTop μ (Iio_mem_nhds hs_c0))
    exact ⟨max K 1, by positivity, hK _ (le_max_left K 1)⟩
  have hivt := intermediate_value_Icc' hx_hi0.le h.continuous_survivalFun.continuousOn
  rw [h.survivalFun_zero] at hivt
  obtain ⟨x_c, hx_c_mem, hx_c_eq⟩ := hivt ⟨hx_hi_lt.le, hs_c1.le⟩
  have hx_c0 : 0 < x_c := by
    rcases hx_c_mem.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, h.survivalFun_zero] at hx_c_eq; linarith
    · exact hpos
  have hx_cS : 0 < S x_c := by dsimp only [S]; rw [hx_c_eq]; exact hs_c0
  have hx_c_lt_one : S x_c < 1 := by dsimp only [S]; rw [hx_c_eq]; exact hs_c1
  -- Choose the supporting slope m > 0 at x_c.
  set D := {t : ℝ | 0 ≤ t ∧ 0 < S t}
  have hx_c_int : x_c ∈ interior D :=
    mem_interior_posSurvivalDomain h.continuous_survivalFun hx_c0 hx_cS
  set m : ℝ := derivWithin R (Set.Ioi x_c) x_c
  have h0S : 0 < S 0 := by dsimp only [S]; rw [h.survivalFun_zero]; exact one_pos
  have h0D : (0 : ℝ) ∈ D := ⟨le_rfl, h0S⟩
  have hm_pos : 0 < m := by
    have hRx_c_pos : 0 < R x_c := by
      dsimp only [R]
      rcases h.lam_nonneg.eq_or_lt with rfl | hlam0
      · rw [genCumHazardFun_zero_lam, cumHazardFun_def, neg_pos]
        exact Real.log_neg hx_cS hx_c_lt_one
      · rw [genCumHazardFun_of_ne_zero hlam0.ne']
        refine div_pos (sub_pos.mpr ?_) hlam0
        rw [Real.rpow_neg hx_cS.le, one_lt_inv₀ (Real.rpow_pos_of_pos hx_cS lam)]
        exact Real.rpow_lt_one hx_cS.le hx_c_lt_one hlam0
    have h1 : 0 < slope R 0 x_c := by
      rw [slope_def_field]; dsimp only [R]; rw [h.genCumHazardFun_zero, sub_zero, sub_zero]
      exact div_pos hRx_c_pos hx_c0
    have h2 : slope R 0 x_c ≤ derivWithin R (Set.Iio x_c) x_c :=
      h.convexOn_genCumHazardFun.slope_le_leftDeriv_of_mem_interior h0D hx_c_int hx_c0
    have h3 : derivWithin R (Set.Iio x_c) x_c ≤ m :=
      h.convexOn_genCumHazardFun.leftDeriv_le_rightDeriv_of_mem_interior hx_c_int
    linarith
  -- Key estimate on every interval [0, y] with y > x_c and S(y) > 0:
  -- ∫ s in (S y)..1, A s * s ^ (-lam) ≤ m * ∫ x in 0..y, A (S x) * S x.
  have hbound_y : ∀ y : ℝ, x_c < y → 0 < S y →
      ∫ s in (S y)..1, A s * s ^ (-lam) ≤ m * ∫ x in (0 : ℝ)..y, A (S x) * S x := by
    intro y hy_gt hyS
    set s₀ : ℝ := S y
    have hs₀_le_sc : s₀ ≤ s_c := hx_c_eq ▸ antitone_survivalFun μ hy_gt.le
    have hy0 : 0 ≤ y := (hx_c0.trans hy_gt).le
    let w : ℝ → ℝ := fun s ↦ A (max (min s 1) s₀) * (max s s₀) ^ (-lam)
    have hw_cont : Continuous w := by
      refine (hAcont.comp_continuous (by fun_prop) fun s ↦ ?_).mul ?_
      · exact ⟨lt_of_lt_of_le hyS (le_max_right _ _),
          max_le (min_le_right _ _) (hs₀_le_sc.trans hs_c1.le)⟩
      · exact (Continuous.rpow_const (by fun_prop) fun s ↦
          Or.inl (lt_of_lt_of_le hyS (le_max_right _ _)).ne')
    let Φ : ℝ → ℝ := fun s ↦ ∫ u in s_c..s, w u
    have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (w s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable s_c s)
        hw_cont.stronglyMeasurable.stronglyMeasurableAtFilter hw_cont.continuousAt
    have hR_ac := h.absolutelyContinuousOnInterval_genCumHazardFun hy0 hyS
    have hS_ac : AbsolutelyContinuousOnInterval S 0 y := by
      rcases h.lam_nonneg.eq_or_lt with rfl | hlam0
      · have hψ_lip : LocallyLipschitzOn (Set.Ioi (-1 : ℝ)) (fun r : ℝ ↦ Real.exp (-r)) :=
          (Real.contDiff_exp.comp contDiff_neg).contDiffOn.locallyLipschitzOn (convex_Ioi _)
        have hcomp := hψ_lip.comp_absolutelyContinuousOnInterval (fun t ht ↦ by
          rw [Set.uIcc_of_le hy0] at ht
          have := genCumHazardFun_nonneg_of_survivalFun_pos le_rfl
            (hyS.trans_le (antitone_survivalFun μ ht.2))
          exact lt_of_lt_of_le (by norm_num) this) hR_ac
        refine hcomp.congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hy0] at ht
        exact (survivalFun_eq_exp_neg_genCumHazardFun
          (hyS.trans_le (antitone_survivalFun μ ht.2))).symm
      · have hcd : ContDiffOn ℝ 1 (fun r : ℝ ↦ (1 + lam * r) ^ (-1 / lam))
            (Set.Ioi (-1 / (2 * lam))) :=
          (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).rpow_const_of_ne
            fun r hr ↦ by
              have hr' : -1 / (2 * lam) < r := hr
              have hdiv : -1 / 2 < lam * r := by
                have := mul_lt_mul_of_pos_left hr' hlam0
                rwa [show lam * (-1 / (2 * lam)) = -1 / 2 by field_simp [hlam0.ne']] at this
              dsimp; linarith
        have hψ_lip : LocallyLipschitzOn (Set.Ioi (-1 / (2 * lam)))
            (fun r : ℝ ↦ (1 + lam * r) ^ (-1 / lam)) :=
          hcd.locallyLipschitzOn (convex_Ioi _)
        have hcomp := hψ_lip.comp_absolutelyContinuousOnInterval (fun t ht ↦ by
          rw [Set.uIcc_of_le hy0] at ht
          have hnn := genCumHazardFun_nonneg_of_survivalFun_pos hlam0.le
            (hyS.trans_le (antitone_survivalFun μ ht.2))
          exact lt_of_lt_of_le (div_neg_of_neg_of_pos (by norm_num) (by positivity)) hnn) hR_ac
        refine hcomp.congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hy0] at ht
        exact (survivalFun_eq_rpow_genCumHazardFun hlam0
          (hyS.trans_le (antitone_survivalFun μ ht.2))).symm
    have hΦ_diff : Differentiable ℝ Φ := fun s ↦ (hΦ_deriv s).differentiableAt
    let B : ℝ≥0 := ⟨M * s₀ ^ (-lam), by positivity⟩
    have hΦ_bound : ∀ s : ℝ, ‖deriv Φ s‖₊ ≤ B := fun s ↦ by
      rw [(hΦ_deriv s).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
      change |w s| ≤ M * s₀ ^ (-lam)
      rw [abs_mul]
      have hmax_mem : max (min s 1) s₀ ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hyS (le_max_right _ _),
          max_le (min_le_right _ _) (hs₀_le_sc.trans hs_c1.le)⟩
      have hpow_pos : 0 < max s s₀ := lt_of_lt_of_le hyS (le_max_right _ _)
      have hpow_le : (max s s₀) ^ (-lam) ≤ s₀ ^ (-lam) :=
        Real.rpow_le_rpow_of_nonpos hyS (le_max_right _ _) (neg_nonpos.mpr h.lam_nonneg)
      rw [abs_of_nonneg (Real.rpow_nonneg hpow_pos.le _)]
      exact mul_le_mul (hM _ hmax_mem) hpow_le (Real.rpow_nonneg hpow_pos.le _) hM0
    have hΦS_ac : AbsolutelyContinuousOnInterval (Φ ∘ S) 0 y :=
      (lipschitzWith_of_nnNorm_deriv_le hΦ_diff hΦ_bound).comp_absolutelyContinuousOnInterval hS_ac
    have hΦS_deriv_ae : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) y →
        -m * (A (S t) * S t) ≤ deriv (Φ ∘ S) t := by
      have hne_0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
      have hne_y : ∀ᵐ t : ℝ, t ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
      have hne_xc : ∀ᵐ t : ℝ, t ≠ x_c := compl_mem_ae_iff.mpr (measure_singleton x_c)
      filter_upwards [hR_ac.ae_differentiableAt, hne_0, hne_y, hne_xc]
        with t hRdiff ht0 hty htxc htmem
      have ht_oo : t ∈ Set.Ioo 0 y :=
        ⟨lt_of_le_of_ne htmem.1 ht0.symm, lt_of_le_of_ne htmem.2 hty⟩
      have ht_uIcc : t ∈ Set.uIcc 0 y := by rw [Set.uIcc_of_le hy0]; exact htmem
      have htR : DifferentiableAt ℝ R t := hRdiff ht_uIcc
      have htS : 0 < S t := hyS.trans_le (antitone_survivalFun μ ht_oo.2.le)
      have htD : t ∈ D := ⟨ht_oo.1.le, htS⟩
      have hSt_deriv : HasDerivAt S (-deriv R t * S t ^ (1 + lam)) t := by
        rcases h.lam_nonneg.eq_or_lt with rfl | hlam0
        · have hev : S =ᶠ[𝓝 t] fun u ↦ Real.exp (-R u) := by
            filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with u hu
            exact survivalFun_eq_exp_neg_genCumHazardFun
              (hyS.trans_le (antitone_survivalFun μ hu.2.le))
          have hd := (htR.hasDerivAt.neg.exp).congr_of_eventuallyEq hev
          refine hd.congr_deriv ?_
          dsimp only [Pi.neg_apply, S, R]
          rw [← survivalFun_eq_exp_neg_genCumHazardFun htS, add_zero, Real.rpow_one]
          ring
        · have hR_pos : 0 < 1 + lam * R t := by
            have hRt_nn := genCumHazardFun_nonneg_of_survivalFun_pos hlam0.le htS
            linarith [mul_nonneg hlam0.le hRt_nn]
          have hev : S =ᶠ[𝓝 t] fun u ↦ (1 + lam * R u) ^ (-1 / lam) := by
            filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with u hu
            exact survivalFun_eq_rpow_genCumHazardFun hlam0
              (hyS.trans_le (antitone_survivalFun μ hu.2.le))
          have hbase : HasDerivAt (fun u ↦ 1 + lam * R u) (0 + lam * deriv R t) t :=
            (hasDerivAt_const t (1 : ℝ)).add (htR.hasDerivAt.const_mul lam)
          have hd := (hbase.rpow_const (Or.inl hR_pos.ne')).congr_of_eventuallyEq hev
          refine hd.congr_deriv ?_
          have hpow1 : (1 + lam * R t) ^ (-1 : ℝ) = S t ^ lam := by
            dsimp only [S, R]
            rw [survivalFun_eq_rpow_genCumHazardFun hlam0 htS, ← Real.rpow_mul hR_pos.le]
            congr 1; field_simp [hlam0.ne']
          have hpow2 : (1 + lam * R t) ^ (-1 / lam - 1) = S t ^ (1 + lam) := by
            have hS_eq : S t = (1 + lam * R t) ^ (-1 / lam) := by
              dsimp only [S, R]; exact survivalFun_eq_rpow_genCumHazardFun hlam0 htS
            rw [sub_eq_add_neg, Real.rpow_add hR_pos, ← hS_eq, hpow1, Real.rpow_add htS,
              Real.rpow_one]
          rw [hpow2, zero_add]
          field_simp [hlam0.ne']
      have hcomp := (hΦ_deriv (S t)).comp t hSt_deriv
      have hw_eq : w (S t) = A (S t) * S t ^ (-lam) := by
        have hS1 : S t ≤ 1 := survivalFun_le_one μ t
        have hS0 : s₀ ≤ S t := antitone_survivalFun μ ht_oo.2.le
        simp only [w, min_eq_left hS1, max_eq_left hS0]
      have hderiv_eq : deriv (Φ ∘ S) t = -deriv R t * (A (S t) * S t) := by
        rw [hcomp.deriv, hw_eq]
        have hmul_pow : S t ^ (-lam) * S t ^ (1 + lam) = S t := by
          rw [← Real.rpow_add htS, show -lam + (1 + lam) = 1 by ring, Real.rpow_one]
        calc A (S t) * S t ^ (-lam) * (-deriv R t * S t ^ (1 + lam))
            = -deriv R t * (A (S t) * (S t ^ (-lam) * S t ^ (1 + lam))) := by ring
          _ = -deriv R t * (A (S t) * S t) := by rw [hmul_pow]
      rw [hderiv_eq]
      rcases lt_or_gt_of_ne htxc with htx | hxt
      · have hR_le : deriv R t ≤ m := by
          have h1 := h.convexOn_genCumHazardFun.deriv_le_slope htD ⟨hx_c0.le, hx_cS⟩ htx htR
          have h2 := h.convexOn_genCumHazardFun.slope_le_leftDeriv_of_mem_interior htD hx_c_int htx
          have h3 := h.convexOn_genCumHazardFun.leftDeriv_le_rightDeriv_of_mem_interior hx_c_int
          exact h1.trans (h2.trans h3)
        have hA_nn : 0 ≤ A (S t) :=
          hA_pos (S t) ⟨hx_c_eq ▸ antitone_survivalFun μ htx.le, survivalFun_le_one μ t⟩
        have hmul := mul_le_mul_of_nonneg_right hR_le (mul_nonneg hA_nn htS.le)
        linarith
      · have hm_le : m ≤ deriv R t := by
          have h1 := h.convexOn_genCumHazardFun.rightDeriv_le_slope_of_mem_interior hx_c_int htD hxt
          have h2 := h.convexOn_genCumHazardFun.slope_le_deriv ⟨hx_c0.le, hx_cS⟩ htD hxt htR
          exact h1.trans h2
        have hA_np : A (S t) ≤ 0 :=
          hA_neg (S t) ⟨htS, hx_c_eq ▸ antitone_survivalFun μ hxt.le⟩
        have hmul := mul_le_mul_of_nonpos_right hm_le (mul_nonpos_of_nonpos_of_nonneg hA_np htS.le)
        linarith
    have hAS_int_y : IntervalIntegrable (fun t ↦ -m * (A (S t) * S t)) volume 0 y := by
      have hS_cont_on : ContinuousOn S (Set.Icc 0 y) := h.continuous_survivalFun.continuousOn
      have hcont : ContinuousOn (fun t ↦ -m * (A (S t) * S t)) (Set.Icc 0 y) := by
        refine continuousOn_const.mul ((hAcont.comp hS_cont_on
          fun t (ht : t ∈ Set.Icc 0 y) ↦ ⟨hyS.trans_le (antitone_survivalFun μ ht.2),
            survivalFun_le_one μ t⟩).mul hS_cont_on)
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy0]
      exact hcont.integrableOn_Icc
    have hint_le : ∫ t in (0 : ℝ)..y, -m * (A (S t) * S t) ≤
        ∫ t in (0 : ℝ)..y, deriv (Φ ∘ S) t := by
      refine intervalIntegral.integral_mono_ae_restrict hy0 hAS_int_y
        hΦS_ac.intervalIntegrable_deriv ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hΦS_deriv_ae] with t ht hder
      exact hder ht
    rw [hΦS_ac.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply,
      intervalIntegral.integral_const_mul] at hint_le
    have hS0_eq : S 0 = 1 := h.survivalFun_zero
    rw [hS0_eq] at hint_le
    have hΦ_diff_eq : Φ s₀ - Φ 1 = -∫ s in s₀..1, A s * s ^ (-lam) := by
      have hi1 : IntervalIntegrable w volume s_c s₀ := hw_cont.intervalIntegrable s_c s₀
      have hi2 : IntervalIntegrable w volume s₀ 1 := hw_cont.intervalIntegrable s₀ 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsub : Φ s₀ - Φ 1 = -∫ s in s₀..1, w s := by simp only [Φ]; linarith
      rw [hsub, neg_inj]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (hs₀_le_sc.trans hs_c1.le)] at hs
      simp only [w, min_eq_left hs.2, max_eq_left hs.1]
    rw [hΦ_diff_eq] at hint_le
    linarith
  -- Global integrability of x ↦ A (S x) * S x on (0, ∞) and s ↦ A s * s ^ (-lam) on (0, 1].
  have hAS_int : IntegrableOn (fun x ↦ A (S x) * S x) (Set.Ioi 0) volume := by
    let U : Set ℝ := {x : ℝ | 0 < S x}
    have hU_meas : MeasurableSet U := measurableSet_lt measurable_const (measurable_survivalFun μ)
    have hcontU : ContinuousOn (fun x ↦ A (S x) * S x) U :=
      (hAcont.comp h.continuous_survivalFun.continuousOn fun x hx ↦
        ⟨hx, survivalFun_le_one μ x⟩).mul h.continuous_survivalFun.continuousOn
    have hfun_eq : (fun x ↦ A (S x) * S x) = U.indicator (fun x ↦ A (S x) * S x) := by
      ext x; by_cases hx : x ∈ U
      · simp [hx]
      · have hx0 : S x = 0 := le_antisymm (not_lt.mp hx) (survivalFun_nonneg μ x)
        simp [hx, hx0]
    have hAS_meas :
        AEStronglyMeasurable (fun x ↦ A (S x) * S x) (volume.restrict (Set.Ioi 0)) := by
      rw [hfun_eq]
      exact ((aestronglyMeasurable_indicator_iff hU_meas).mpr
        (hcontU.aestronglyMeasurable hU_meas)).restrict
    refine ((h.integrableOn_survivalFun_Ioi hlam1).const_mul M).mono' hAS_meas ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (survivalFun_nonneg μ x)]
    rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hxpos
    · rw [← hx0]; simp
    · exact mul_le_mul_of_nonneg_right (hM _ ⟨hxpos, survivalFun_le_one μ x⟩) hxpos.le
  have hArpow_int : IntegrableOn (fun s ↦ A s * s ^ (-lam)) (Set.Ioc 0 1) volume := by
    have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (-lam)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-lam)) (Set.Ioc 0 1) :=
      continuousOn_id.rpow continuousOn_const fun s hs ↦ Or.inl hs.1.ne'
    have hmeas : AEStronglyMeasurable (fun s ↦ A s * s ^ (-lam)) (volume.restrict (Set.Ioc 0 1)) :=
      (hAcont.mul hrpow_cont).aestronglyMeasurable measurableSet_Ioc
    refine (hrpow.const_mul M).mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    exact mul_le_mul_of_nonneg_right (hM s hs) (Real.rpow_nonneg hs.1.le _)
  have hlim_lhs : ∀ {l : Filter ℝ} {a : ℝ → ℝ}, l.NeBot → l.IsCountablyGenerated →
      Tendsto a l (𝓝 0) → (∀ᶠ i in l, 0 < a i ∧ a i ≤ s_c) →
      Tendsto (fun i ↦ ∫ s in (a i)..1, A s * s ^ (-lam)) l
        (𝓝 (∫ s in Set.Ioo (0 : ℝ) 1, A s * s ^ (-lam))) := by
    intro l a _ _ ha_tend ha_ev
    have hIoo_eq : ∫ s in Set.Ioo (0 : ℝ) 1, A s * s ^ (-lam) =
        ∫ s in Set.Ioc (0 : ℝ) 1, A s * s ^ (-lam) :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hIoo_eq]
    have hint_eq : ∀ᶠ i in l, (∫ s in (a i)..1, A s * s ^ (-lam)) =
        ∫ s in Set.Ioc (0 : ℝ) 1, (Set.Ioc (a i) 1).indicator (fun s ↦ A s * s ^ (-lam)) s := by
      refine ha_ev.mono fun i hi ↦ ?_
      rw [intervalIntegral.integral_of_le (hi.2.trans hs_c1.le),
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hi.1.le)]
    refine Tendsto.congr' (hint_eq.mono fun _ h ↦ h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖A s * s ^ (-lam)‖) ?_ ?_ hArpow_int.norm ?_
    · refine ha_ev.mono fun i _ ↦ hArpow_int.aestronglyMeasurable.indicator measurableSet_Ioc
    · refine ha_ev.mono fun i _ ↦ ae_of_all _ fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioc (a i) 1
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_tend (Iio_mem_nhds hs.1)] with i hi
      have hmem : s ∈ Set.Ioc (a i) 1 := ⟨hi, hs.2⟩
      exact (Set.indicator_of_mem hmem (fun s ↦ A s * s ^ (-lam))).symm
  -- Pass to the limit as y → ∞ (if S > 0 everywhere) or as y → b⁻ where b = inf {y | S y = 0}.
  have hmain_bound : ∫ s in Set.Ioo (0 : ℝ) 1, A s * s ^ (-lam) ≤
      m * ∫ x in Set.Ioi (0 : ℝ), A (S x) * S x := by
    by_cases hpos_all : ∀ y ≥ (0 : ℝ), 0 < S y
    · have htend_lhs := hlim_lhs (atTop_neBot : (atTop : Filter ℝ).NeBot)
          inferInstance (tendsto_survivalFun_atTop μ) <| by
        filter_upwards [Ioi_mem_atTop x_c] with y hy
        exact ⟨hpos_all y (hx_c0.trans hy).le, hx_c_eq ▸ antitone_survivalFun μ hy.le⟩
      have htend_rhs : Tendsto (fun y : ℝ ↦ m * ∫ x in (0 : ℝ)..y, A (S x) * S x) atTop
          (𝓝 (m * ∫ x in Set.Ioi (0 : ℝ), A (S x) * S x)) := by
        refine tendsto_const_nhds.mul ?_
        have hint_eq : ∀ᶠ y : ℝ in atTop, ∫ x in (0 : ℝ)..y, A (S x) * S x =
            ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc 0 y).indicator (fun x ↦ A (S x) * S x) x := by
          filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
          rw [intervalIntegral.integral_of_le hy,
            MeasureTheory.setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
        refine Tendsto.congr' (hint_eq.mono fun _ h ↦ h.symm) ?_
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ ‖A (S x) * S x‖) ?_ ?_ hAS_int.norm ?_
        · exact Eventually.of_forall fun _ ↦
            hAS_int.aestronglyMeasurable.indicator measurableSet_Ioc
        · exact Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ by
            by_cases hx : x ∈ Set.Ioc 0 y
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ici_mem_atTop x] with y hy
          have hmem : x ∈ Set.Ioc 0 y := ⟨hx, hy⟩
          exact (Set.indicator_of_mem hmem (fun x ↦ A (S x) * S x)).symm
      refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
      filter_upwards [Ioi_mem_atTop x_c] with y hy
      exact hbound_y y hy (hpos_all y (hx_c0.trans hy).le)
    · push Not at hpos_all
      set T : Set ℝ := {y : ℝ | 0 ≤ y ∧ S y = 0}
      have hT_ne : T.Nonempty := by
        obtain ⟨y, hy0, hyle⟩ := hpos_all
        exact ⟨y, hy0, le_antisymm hyle (survivalFun_nonneg μ y)⟩
      have hT_bdd : BddBelow T := ⟨0, fun _ hy ↦ hy.1⟩
      set b : ℝ := sInf T
      have hxc_lt_b : x_c < b := by
        obtain ⟨δ, hδ0, hδ⟩ :=
          Metric.mem_nhds_iff.mp ((h.continuous_survivalFun.continuousAt (x := x_c))
            (Ioi_mem_nhds hx_cS))
        have hle : x_c + δ ≤ b := le_csInf hT_ne fun y hy ↦ by
          by_contra! hylt
          have hxy_le : x_c < y := by
            by_contra! hyxc
            have : S x_c ≤ S y := antitone_survivalFun μ hyxc
            linarith [hy.2, hx_cS]
          have hdist : dist y x_c < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy_le)]; linarith
          exact (hδ hdist).not_ge hy.2.le
        linarith
      have hb_pos : 0 < b := hx_c0.trans hxc_lt_b
      have hSb0 : S b = 0 := by
        by_contra! hSb
        have hSb_pos : 0 < S b := lt_of_le_of_ne (survivalFun_nonneg μ b) (Ne.symm hSb)
        obtain ⟨δ, hδ0, hδ⟩ :=
          Metric.mem_nhds_iff.mp ((h.continuous_survivalFun.continuousAt (x := b))
            (Ioi_mem_nhds hSb_pos))
        obtain ⟨y, hyT, hyb⟩ := exists_lt_of_csInf_lt hT_ne (lt_add_of_pos_right b hδ0)
        have hby : b ≤ y := csInf_le hT_bdd hyT
        have hdist : dist y b < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hby)]; linarith
        exact (hδ hdist).not_ge hyT.2.le
      have hS_pos_lt : ∀ y < b, 0 < S y := fun y hyb ↦ by
        by_contra! hyle
        have hy0 : 0 ≤ y := by
          by_contra! hneg
          have hS1 : S y = 1 := by
            dsimp only [S]
            rw [survivalFun_def, Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ
              h.measure_Iio_zero hneg, sub_zero]
          linarith
        exact hyb.not_ge (csInf_le hT_bdd ⟨hy0, le_antisymm hyle (survivalFun_nonneg μ y)⟩)
      have hS_zero_ge : ∀ x ≥ b, S x = 0 := fun x hxb ↦
        le_antisymm ((antitone_survivalFun μ hxb).trans hSb0.le) (survivalFun_nonneg μ x)
      have htend_S : Tendsto S (𝓝[<] b) (𝓝 0) := by
        rw [← hSb0]
        exact h.continuous_survivalFun.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hIoo_b_ev : ∀ᶠ y in 𝓝[<] b, y ∈ Set.Ioo x_c b := Ioo_mem_nhdsLT hxc_lt_b
      have htend_lhs := hlim_lhs (nhdsWithin_Iio_neBot (le_rfl : b ≤ b)) inferInstance htend_S <|
        hIoo_b_ev.mono fun y hy ↦ ⟨hS_pos_lt y hy.2, hx_c_eq ▸ antitone_survivalFun μ hy.1.le⟩
      have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), A (S x) * S x =
          ∫ x in Set.Ioc (0 : ℝ) b, A (S x) * S x := by
        have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b := by
          ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun hx ↦ (le_or_gt x b).imp (fun hle ↦ ⟨hx, hle⟩) id,
            fun h2 ↦ h2.elim And.left hb_pos.trans⟩
        rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hAS_int.mono_set Set.Ioc_subset_Ioi_self)
          (hAS_int.mono_set fun x hx ↦ hb_pos.trans hx)]
        have htail0 : ∫ x in Set.Ioi b, A (S x) * S x = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          rw [hS_zero_ge x hx.le, mul_zero]
        rw [htail0, add_zero]
      have htend_rhs : Tendsto (fun y : ℝ ↦ m * ∫ x in (0 : ℝ)..y, A (S x) * S x) (𝓝[<] b)
          (𝓝 (m * ∫ x in Set.Ioi (0 : ℝ), A (S x) * S x)) := by
        rw [hIoi_eq]
        refine tendsto_const_nhds.mul ?_
        have hint_eq : ∀ᶠ y in 𝓝[<] b, ∫ x in (0 : ℝ)..y, A (S x) * S x =
            ∫ x in Set.Ioc (0 : ℝ) b, (Set.Ioc 0 y).indicator (fun x ↦ A (S x) * S x) x := by
          refine hIoo_b_ev.mono fun y hy ↦ ?_
          have hy0 : 0 ≤ y := (hx_c0.trans hy.1).le
          rw [intervalIntegral.integral_of_le hy0,
            MeasureTheory.setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hy.2.le)]
        refine Tendsto.congr' (hint_eq.mono fun _ h ↦ h.symm) ?_
        have hAS_Ioc : IntegrableOn (fun x ↦ A (S x) * S x) (Set.Ioc 0 b) volume :=
          hAS_int.mono_set Set.Ioc_subset_Ioi_self
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ ‖A (S x) * S x‖) ?_ ?_ hAS_Ioc.norm ?_
        · exact Eventually.of_forall fun _ ↦
            hAS_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc
        · exact Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ by
            by_cases hx : x ∈ Set.Ioc 0 y
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
          rcases hx.2.eq_or_lt with rfl | hxb
          · rw [hSb0, mul_zero]
            exact tendsto_const_nhds.congr' (Eventually.of_forall fun y ↦ by
              by_cases hy : b ∈ Set.Ioc 0 y <;> simp [hy, hSb0])
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT hxb] with y hy
            have hmem : x ∈ Set.Ioc 0 y := ⟨hx.1, hy.1.le⟩
            exact (Set.indicator_of_mem hmem (fun x ↦ A (S x) * S x)).symm
      refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
      refine hIoo_b_ev.mono fun y hy ↦ hbound_y y hy.1 (hS_pos_lt y hy.2)
  have hmul_nn : 0 ≤ m * ∫ x in Set.Ioi (0 : ℝ), A (S x) * S x := hA_int.trans hmain_bound
  exact (mul_nonneg_iff_of_pos_left hm_pos).mp hmul_nn

/-- **Schweizer--Szech (2019), Proposition 10**: for any $\lambda$-regular distribution $\mu$ with
$0 \le \lambda < 1$,
$$
  \frac{1 - \lambda}{2 - \lambda} \int_0^\infty S_\mu(x)\,\mathrm{d}x
    \le \int_0^\infty S_\mu(x)^2\,\mathrm{d}x.
$$
Equivalently, $\mathbb{E}[\min(V, V_1)] \ge \frac{1 - \lambda}{2 - \lambda}\,\mathbb{E}[V]$
for $V, V_1 \stackrel{\mathrm{i.i.d.}}{\sim} \mu$. -/
theorem integral_sq_survivalFun_ge_of_isLambdaRegular {lam : ℝ} {μ : Measure ℝ}
    (h : IsLambdaRegular lam μ) (hlam1 : lam < 1) :
    (1 - lam) / (2 - lam) * ∫ x in Set.Ioi (0 : ℝ), survivalFun μ x ≤
      ∫ x in Set.Ioi (0 : ℝ), survivalFun μ x ^ 2 := by
  let s_c : ℝ := (1 - lam) / (2 - lam)
  have hlam_nn : 0 ≤ lam := h.lam_nonneg
  have hsc0 : 0 < s_c := div_pos (by linarith) (by linarith)
  have hsc1 : s_c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let A : ℝ → ℝ := fun s ↦ s - s_c
  have hA_int_eq : ∫ s in Set.Ioo (0 : ℝ) 1, A s * s ^ (-lam) = 0 := by
    have hIoc : ∫ s in Set.Ioo (0 : ℝ) 1, A s * s ^ (-lam) =
        ∫ s in (0 : ℝ)..1, (s ^ (1 - lam) - s_c * s ^ (-lam)) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s h0 hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 < s := hs.1
      simp only [A, sub_mul]
      rw [show s * s ^ (-lam) = s ^ (1 - lam) by
        rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_one]]
    have h1 : ∫ s in (0 : ℝ)..1, s ^ (1 - lam) = 1 / (2 - lam) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith), sub_zero]
      ring_nf
    have h2 : ∫ s in (0 : ℝ)..1, s ^ (-lam) = 1 / (1 - lam) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith), sub_zero]
      ring_nf
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - lam)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s_c * s ^ (-lam)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s_c
    rw [hIoc, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, h1, h2]
    dsimp only [s_c]
    field_simp [show 2 - lam ≠ 0 by linarith, show 1 - lam ≠ 0 by linarith]
    ring
  have hcomp := integral_mul_survivalFun_nonneg_of_sign_change h hlam1 (A := A)
    (Continuous.continuousOn (by fun_prop))
    ⟨1, fun s hs ↦ abs_le.mpr ⟨by linarith [hs.1, hsc1], by linarith [hs.2, hsc0]⟩⟩
    hsc0 hsc1 (fun s hs ↦ sub_nonpos.mpr hs.2) (fun s hs ↦ sub_nonneg.mpr hs.1)
    hA_int_eq.ge
  have hS1 : IntegrableOn (survivalFun μ) (Set.Ioi 0) volume :=
    h.integrableOn_survivalFun_Ioi hlam1
  have hS2 : IntegrableOn (fun x ↦ survivalFun μ x ^ 2) (Set.Ioi 0) volume := by
    refine hS1.mono' ((measurable_survivalFun μ).pow_const 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (survivalFun_nonneg μ x) (survivalFun_le_one μ x)
  have heq_sub : ∫ x in Set.Ioi (0 : ℝ), A (survivalFun μ x) * survivalFun μ x =
      (∫ x in Set.Ioi (0 : ℝ), survivalFun μ x ^ 2) -
        s_c * ∫ x in Set.Ioi (0 : ℝ), survivalFun μ x := by
    have hfun : (fun x ↦ A (survivalFun μ x) * survivalFun μ x) =
        fun x ↦ survivalFun μ x ^ 2 - s_c * survivalFun μ x := by
      ext x; simp only [A]; ring
    rw [hfun, integral_sub hS2 (hS1.const_mul s_c), integral_const_mul]
  linarith

end SurvivalComparison

end ProbabilityTheory
