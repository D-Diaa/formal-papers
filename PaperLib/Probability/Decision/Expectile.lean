/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import PaperLib.Probability.Decision.Expectile.Basic
public import PaperLib.Probability.Decision.Expectile.Variational
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Expectile Risk Measures, Kusuoka Representation, and Dual Norm

Quadratic growth around the variational `L²` expectile minimizer, coherence of expectiles on
`Lp ℝ 1 P` for $\alpha \in [1/2, 1)$, the Bellini–Klar–Müller–Rosazza Gianin Kusuoka
representation via expected shortfall and spectral risk measures, the dual expectile norm on
`Lp ℝ ⊤ P`, and concrete positive and negative witnesses on
`TauCeti.Probability.rademacherMeasure` and `Fin 2`.

## References

* W. K. Newey and J. L. Powell, *Asymmetric Least Squares Estimation and Testing*, Econometrica
  **55** (1987), no. 4, 819–847, doi:10.2307/1911031.
* M. C. Jones, *Expectiles and M-quantiles are quantiles*, Statistics & Probability Letters **20**
  (1994), no. 2, 149–153, doi:10.1016/0167-7152(94)90031-0.
* V. Krätschmer, A. Schied, and H. Zähle, *Comparative and qualitative robustness for
  law-invariant risk measures*, Finance and Stochastics **18** (2014), 271–295,
  doi:10.1007/s00780-013-0225-4.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009,
  doi:10.1137/1.9780898718751.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Expectile identities, quadratic growth, and nonnegative expectation bound -/

section ExpectileCore

/-- At level $\alpha = 1/2$, `measureExpectile μ (1 / 2)` equals the mean $\int y\,d\mu(y)$. -/
theorem measureExpectile_half {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    measureExpectile μ (1 / 2) = ∫ y, y ∂μ := by
  rw [measureExpectile_def]; exact expectile_half hμ

/-- At any Dirac measure `Measure.dirac c`, `measureExpectile (Measure.dirac c) α = c`. -/
@[simp] theorem measureExpectile_dirac {α : ℝ} (hα : α ∈ Ioo 0 1) (c : ℝ) :
    measureExpectile (Measure.dirac c) α = c := by
  rw [measureExpectile_def]
  exact expectile_eq_of_isExpectile (integrable_dirac (by simp)) hα (by simp [isExpectile_iff])

private lemma expectilePointwiseLoss_bregman_ge (α y x₀ x : ℝ) :
    min α (1 - α) * (x - x₀) ^ 2 ≤
      expectilePointwiseLoss α y x - expectilePointwiseLoss α y x₀ -
        2 * (α * (y - x₀)⁺ - (1 - α) * (y - x₀)⁻) * (x₀ - x) := by
  have hmα := min_le_left α (1 - α)
  have hm1α := min_le_right α (1 - α)
  rw [expectilePointwiseLoss_apply, expectilePointwiseLoss_apply]
  set u := y - x₀; set v := y - x
  have hsq : (x - x₀) ^ 2 = (v - u) ^ 2 := by dsimp [u, v]; ring
  have hvu : x₀ - x = v - u := by dsimp [u, v]; ring
  rw [hsq, hvu]
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · rw [posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu,
      posPart_eq_self.mpr hv, negPart_eq_zero.mpr hv]
    nlinarith [sq_nonneg (v - u)]
  · rw [posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu,
      posPart_eq_zero.mpr hv.le, negPart_eq_neg.mpr hv.le]
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg hu (neg_nonneg.mpr hv.le)]
  · rw [posPart_eq_zero.mpr hu.le, negPart_eq_neg.mpr hu.le,
      posPart_eq_self.mpr hv, negPart_eq_zero.mpr hv]
    nlinarith [sq_nonneg v, sq_nonneg u, mul_nonneg (neg_nonneg.mpr hu.le) hv]
  · rw [posPart_eq_zero.mpr hu.le, negPart_eq_neg.mpr hu.le,
      posPart_eq_zero.mpr hv.le, negPart_eq_neg.mpr hv.le]
    nlinarith [sq_nonneg (v - u)]

/-- Quadratic growth of the expected asymmetric squared loss `expectileLoss` around
`expectile P α X` on `L²`. -/
theorem expectileLoss_sub_expectile_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo 0 1) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (x : ℝ) :
    min α (1 - α) * (x - expectile P α X) ^ 2 ≤
      expectileLoss P α X x - expectileLoss P α X (expectile P α X) := by
  have hX1 : Integrable X P := hX.integrable one_le_two
  set x₀ := expectile P α X
  have hi_x := integrable_expectilePointwiseLoss hX α x
  have hi_x₀ := integrable_expectilePointwiseLoss hX α x₀
  have hpos_int : Integrable (fun ω ↦ (X ω - x₀)⁺) P := by
    simpa only [posPart_def, Pi.sub_def] using (hX1.sub (integrable_const x₀)).pos_part
  have hneg_int : Integrable (fun ω ↦ (X ω - x₀)⁻) P := by
    simpa only [negPart_def, Pi.sub_def] using (hX1.sub (integrable_const x₀)).neg_part
  have hi_g :
      Integrable (fun ω ↦ 2 * (α * (X ω - x₀)⁺ - (1 - α) * (X ω - x₀)⁻) * (x₀ - x)) P :=
    (((hpos_int.const_mul α).sub (hneg_int.const_mul (1 - α))).const_mul 2).mul_const (x₀ - x)
  have hscore : expectileScore P α X x₀ = 0 :=
    isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hX1 hα)
  rw [expectileScore_apply] at hscore
  have hgrad : ∫ ω, 2 * (α * (X ω - x₀)⁺ - (1 - α) * (X ω - x₀)⁻) * (x₀ - x) ∂P = 0 := by
    rw [integral_mul_const, integral_const_mul,
      integral_sub (hpos_int.const_mul α) (hneg_int.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, hscore]
    ring
  have hint := integral_mono (integrable_const _) ((hi_x.sub hi_x₀).sub hi_g) fun ω ↦
    expectilePointwiseLoss_bregman_ge α (X ω) x₀ x
  rw [integral_const, probReal_univ, one_smul] at hint
  have hsub1 := integral_sub (hi_x.sub hi_x₀) hi_g
  have hsub2 := integral_sub hi_x hi_x₀
  dsimp only [Pi.sub_apply] at hint hsub1 hsub2
  rw [expectileLoss_eq_integral_pointwise hX α x,
    expectileLoss_eq_integral_pointwise hX α x₀]
  linarith

/-- Upper expectation bound `measureExpectile μ α ≤ (α / (1 - α)) * ∫ y, y ∂μ` for nonnegative
laws and $\alpha \in [1/2, 1)$. -/
theorem measureExpectile_le_const_mul_integral_of_nonneg {α : ℝ} (hα : α ∈ Ico (1 / 2) 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (hnonneg : ∀ᵐ y ∂μ, 0 ≤ y) : measureExpectile μ α ≤ (α / (1 - α)) * ∫ y, y ∂μ := by
  have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hx_nonneg : 0 ≤ measureExpectile μ α := by
    rw [measureExpectile_def]; exact le_expectile_of_ae_le hμ hα_oo hnonneg
  have hscore : expectileScore μ α id (measureExpectile μ α) = 0 := by
    rw [measureExpectile_def]
    exact isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hμ hα_oo)
  rw [expectileScore_eq_posPart hμ] at hscore
  have hpos_int : Integrable (fun y : ℝ ↦ (id y - measureExpectile μ α)⁺) μ := by
    simpa only [posPart_def, Pi.sub_def] using (hμ.sub (integrable_const _)).pos_part
  have hint_le : ∫ y : ℝ, (id y - measureExpectile μ α)⁺ ∂μ ≤ ∫ y, y ∂μ :=
    integral_mono_ae hpos_int hμ (hnonneg.mono fun y hy ↦ by
      dsimp only; rw [posPart_def, id_eq]; exact max_le (by linarith) hy)
  change (1 - α) * ((∫ y : ℝ, y ∂μ) - measureExpectile μ α) +
    (2 * α - 1) * ∫ y : ℝ, (id y - measureExpectile μ α)⁺ ∂μ = 0 at hscore
  have hmul : (1 - α) * measureExpectile μ α ≤ α * ∫ y, y ∂μ := by
    nlinarith [mul_le_mul_of_nonneg_left hint_le (by linarith [hα.1] : 0 ≤ 2 * α - 1)]
  exact ((le_div_iff₀' (sub_pos.mpr hα.2)).mpr hmul).trans_eq (mul_div_right_comm _ _ _)

end ExpectileCore

/-! ### Coherent expectile risk measures on `Lp ℝ 1 P` -/

section ExpectileSpaces

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Expectile on `L¹(P)`** (`Lp ℝ 1 P`), defined via `PaperLib.ProbabilityTheory.expectile`. -/
noncomputable def l1Expectile (P : Measure Ω) (α : ℝ) (f : Lp ℝ 1 P) : ℝ := expectile P α f

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.l1Expectile`. -/
lemma l1Expectile_def (P : Measure Ω) (α : ℝ) :
    l1Expectile P α = fun f : Lp ℝ 1 P ↦ expectile P α f := (rfl)

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.l1Expectile`. -/
@[simp, grind =] lemma l1Expectile_apply (P : Measure Ω) (α : ℝ) (f : Lp ℝ 1 P) :
    l1Expectile P α f = expectile P α f := (rfl)

/-- **Coherence of the $\alpha$-expectile on `Lp ℝ 1 P`** for $\alpha \in [1/2, 1)$ relative to
`Lp.const 1 P (1 : ℝ)`. -/
theorem isCoherentRiskMeasure_l1Expectile {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1Expectile P α) := by
  have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ expectile_mono_ae (L1.integrable_coeFn f)
      (L1.integrable_coeFn g) hα_oo ((Lp.coeFn_le f g).mpr hfg), fun f c ↦ ?_⟩,
    fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)] with ω ha hs hc
      simp only [ha, Pi.add_apply, hs, Pi.smul_apply, hc, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [l1Expectile_apply, l1Expectile_apply,
      expectile_congr_ae (L1.integrable_coeFn (f + c • Lp.const 1 P (1 : ℝ))) hα_oo hae,
      expectile_add_const (L1.integrable_coeFn f) hα_oo c]
  · rw [l1Expectile_apply, l1Expectile_apply,
      expectile_congr_ae (L1.integrable_coeFn (c • f)) hα_oo (Lp.coeFn_smul c f),
      expectile_const_smul_of_nonneg (L1.integrable_coeFn f) hα_oo hc]
  · rw [l1Expectile_apply, l1Expectile_apply, l1Expectile_apply,
      expectile_congr_ae (L1.integrable_coeFn (f + g)) hα_oo (Lp.coeFn_add f g)]
    exact expectile_add_le (L1.integrable_coeFn f) (L1.integrable_coeFn g) hα_oo hα.1

/-- For $\alpha \in [1/2, 1)$, `l1Expectile P α` is a convex risk measure on `Lp ℝ 1 P`. -/
theorem isConvexRiskMeasure_l1Expectile {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) :
    IsConvexRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1Expectile P α) :=
  (isCoherentRiskMeasure_l1Expectile hα).isConvexRiskMeasure

private lemma norm_eq_integral_abs_coeFn (P : Measure Ω) (f : Lp ℝ 1 P) :
    ‖f‖ = ∫ ω, (|f| : Lp ℝ 1 P) ω ∂P := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_abs f).mono fun ω hω ↦ by simp [hω])

/-- Lower bound `‖f‖ ≤ l1Expectile P α |f|` on `Lp ℝ 1 P` for $\alpha \in [1/2, 1)$. -/
theorem norm_le_l1Expectile_abs {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f : Lp ℝ 1 P) : ‖f‖ ≤ l1Expectile P α |f| := by
  rw [norm_eq_integral_abs_coeFn P f, l1Expectile_apply]
  exact integral_le_expectile (L1.integrable_coeFn |f|) ⟨by linarith [hα.1], hα.2⟩ hα.1

/-- Lower norm-equivalence bound `((1 - α) / α) * ‖f‖ ≤ l1Expectile P α |f|` on `Lp ℝ 1 P` for
$\alpha \in [1/2, 1)$. -/
theorem mul_norm_le_l1Expectile_abs {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f : Lp ℝ 1 P) : (1 - α) / α * ‖f‖ ≤ l1Expectile P α |f| :=
  (mul_le_of_le_one_left (norm_nonneg f)
    ((div_le_one (by linarith [hα.1])).mpr (by linarith [hα.1]))).trans
    (norm_le_l1Expectile_abs hα f)

/-- Alternative lower norm-equivalence bound `(1 - (1 - α) / α) * ‖f‖ ≤ l1Expectile P α |f|` on
`Lp ℝ 1 P` for $\alpha \in [1/2, 1)$. -/
theorem one_sub_eta_mul_norm_le_l1Expectile_abs {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f : Lp ℝ 1 P) :
    (1 - (1 - α) / α) * ‖f‖ ≤ l1Expectile P α |f| := by
  have hnn : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα.2.le) (by linarith [hα.1])
  exact (mul_le_of_le_one_left (norm_nonneg f) (by linarith)).trans (norm_le_l1Expectile_abs hα f)

/-- Upper norm-equivalence bound `l1Expectile P α |f| ≤ (α / (1 - α)) * ‖f‖` on `Lp ℝ 1 P` for
$\alpha \in [1/2, 1)$. -/
theorem l1Expectile_abs_le_mul_norm {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f : Lp ℝ 1 P) : l1Expectile P α |f| ≤ α / (1 - α) * ‖f‖ := by
  have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  let _ : IsProbabilityMeasure (P.map (⇑|f|)) :=
    (Measure.isProbabilityMeasure_map_iff (L1.aemeasurable_coeFn |f|)).mpr inferInstance
  have hint_id : Integrable id (P.map (⇑|f|)) :=
    (integrable_map_measure aestronglyMeasurable_id (L1.aemeasurable_coeFn |f|)).mpr
      (L1.integrable_coeFn |f|)
  have hint_eq : ∫ x, id x ∂P.map (⇑|f|) = ∫ ω, (|f| : Lp ℝ 1 P) ω ∂P :=
    integral_map (L1.aemeasurable_coeFn |f|) aestronglyMeasurable_id
  rw [norm_eq_integral_abs_coeFn P f, l1Expectile_apply,
    expectile_eq_measureExpectile_map (L1.integrable_coeFn |f|) hα_oo, ← hint_eq]
  exact measureExpectile_le_const_mul_integral_of_nonneg hα hint_id
    (by rw [ae_map_iff (L1.aemeasurable_coeFn |f|) measurableSet_Ici]
        filter_upwards [Lp.coeFn_abs f] with ω hω; simp [hω])

/-- Nonnegativity of `f ↦ l1Expectile P α |f|` for $\alpha \in [1/2, 1)$. -/
theorem l1Expectile_abs_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f : Lp ℝ 1 P) : 0 ≤ l1Expectile P α |f| :=
  (norm_nonneg f).trans (norm_le_l1Expectile_abs hα f)

/-- Definiteness of the expectile norm `f ↦ l1Expectile P α |f|` on `Lp ℝ 1 P`. -/
theorem l1Expectile_abs_eq_zero_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f : Lp ℝ 1 P) : l1Expectile P α |f| = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ (Lp.norm_eq_zero_iff (by norm_num)).mp
      (le_antisymm (h ▸ norm_le_l1Expectile_abs hα f) (norm_nonneg f)), fun h ↦ ?_⟩
  subst h; exact le_antisymm (by simpa using l1Expectile_abs_le_mul_norm hα (0 : Lp ℝ 1 P))
    (l1Expectile_abs_nonneg hα 0)

/-- Absolute homogeneity of `f ↦ l1Expectile P α |f|` for $\alpha \in (0, 1)$. -/
theorem l1Expectile_abs_smul {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ioo 0 1) (c : ℝ) (f : Lp ℝ 1 P) :
    l1Expectile P α |c • f| = |c| * l1Expectile P α |f| := by
  have hae : (⇑|c • f| : Ω → ℝ) =ᵐ[P] |c| • ⇑|f| := by
    filter_upwards [Lp.coeFn_abs (c • f), Lp.coeFn_smul c f, Lp.coeFn_abs f] with ω h1 h2 h3
    dsimp only [Pi.smul_apply]; rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul]
  rw [l1Expectile_apply, l1Expectile_apply,
    expectile_congr_ae (L1.integrable_coeFn |c • f|) hα hae,
    expectile_const_smul_of_nonneg (L1.integrable_coeFn |f|) hα (abs_nonneg c)]

/-- Subadditivity (triangle inequality) of `f ↦ l1Expectile P α |f|` for $\alpha \in [1/2, 1)$. -/
theorem l1Expectile_abs_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (f g : Lp ℝ 1 P) :
    l1Expectile P α |f + g| ≤ l1Expectile P α |f| + l1Expectile P α |g| := by
  have hcoh := isCoherentRiskMeasure_l1Expectile (P := P) hα
  exact (hcoh.monotone ((Lp.coeFn_le |f + g| (|f| + |g|)).mp (by
    filter_upwards [Lp.coeFn_abs (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add |f| |g|, Lp.coeFn_abs f, Lp.coeFn_abs g] with ω h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5, Pi.add_apply]; exact abs_add_le (f ω) (g ω)))).trans
    (hcoh.map_add_le |f| |g|)

end ExpectileSpaces

/-! ### Kusuoka representation of expectiles -/

section KusuokaRepresentation

private lemma rockafellarUryasevObj_eq_expectedShortfall_of_mem {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {q : ℝ} (hq : q ∈ Ioo 0 1) {x : ℝ}
    (hle : μ.real (Iio x) ≤ q) (hge : q ≤ cdf μ x) :
    rockafellarUryasevObj μ q x = expectedShortfall μ q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hmax_map : ∫ y, max (y - x) 0 ∂μ = ∫ u in Ioo 0 1, max (μ.quantile u - x) 0 := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
    exact integral_map (Measure.measurable_quantile μ).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hsdiff : ∫ u in Ioo 0 1, max (μ.quantile u - x) 0 =
      ∫ u in Ioo q 1, max (μ.quantile u - x) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo hq.1.le le_rfl) fun u ⟨hu, hnot⟩ ↦
        max_eq_right (sub_nonpos.mpr ((Measure.quantile_le_iff μ hu.1 hu.2).mpr
          ((not_lt.mp fun hlt ↦ hnot ⟨hlt, hu.2⟩).trans hge)))
  have hcongr : ∫ u in Ioo q 1, max (μ.quantile u - x) 0 = ∫ u in Ioo q 1, (μ.quantile u - x) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ max_eq_left (sub_nonneg.mpr
      (((Measure.le_upperQuantile_iff μ hq.1 hq.2).mpr hle).trans
        (Measure.upperQuantile_le_quantile μ hq.1 hu.1 hu.2)))
  rw [rockafellarUryasevObj_apply, expectedShortfall_apply, hmax_map, hsdiff, hcongr,
    integral_sub (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
      (Ioo_subset_Ioo hq.1.le le_rfl)) (integrableOn_const (hs := by simp)),
    setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal h1q.le, smul_eq_mul,
    mul_sub, inv_mul_cancel_left₀ h1q.ne', add_sub_cancel]

private lemma measureExpectile_mean_sub_eq_ratio {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) : (∫ y, y ∂μ) - measureExpectile μ α =
      -((1 - (1 - α) / α) / ((1 - α) / α)) * ∫ y, max (y - measureExpectile μ α) 0 ∂μ := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα.1; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hscore : expectileScore μ α id (measureExpectile μ α) = 0 := by
    rw [measureExpectile_def]
    exact isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hμ ⟨hα_pos, hα.2⟩)
  rw [expectileScore_eq_posPart hμ] at hscore
  simp only [id_eq, posPart_def] at hscore
  rw [show (1 - (1 - α) / α) / ((1 - α) / α) = (2 * α - 1) / (1 - α) by
    field_simp [hα_pos.ne', h1α.ne']; ring]
  have hmul : (1 - α) * ((∫ y, y ∂μ) - measureExpectile μ α) =
      -(2 * α - 1) * ∫ y, max (y - measureExpectile μ α) 0 ∂μ := by linarith
  calc (∫ y, y ∂μ) - measureExpectile μ α =
        ((1 - α) * ((∫ y, y ∂μ) - measureExpectile μ α)) / (1 - α) := by field_simp [h1α.ne']
    _ = -((2 * α - 1) / (1 - α)) * ∫ y, max (y - measureExpectile μ α) 0 ∂μ := by rw [hmul]; ring

private lemma kusuoka_q_mem_Ico {α γ : ℝ} (hα : α ∈ Ioo (1 / 2) 1)
    (hγ : γ ∈ Ioc 0 (1 - (1 - α) / α)) :
    1 - (γ / (1 - γ)) * (((1 - α) / α) / (1 - (1 - α) / α)) ∈ Ico (0 : ℝ) 1 := by
  set η := (1 - α) / α; have hη_pos : 0 < η := div_pos (sub_pos.mpr hα.2) (by linarith [hα.1])
  have h1η_pos : 0 < 1 - η :=
    sub_pos.mpr ((div_lt_one (by linarith [hα.1])).mpr (by linarith [hα.1]))
  have h1γ_pos : 0 < 1 - γ := by linarith [hγ.2, hη_pos]
  refine ⟨?_, by linarith [mul_pos (div_pos hγ.1 h1γ_pos) (div_pos hη_pos h1η_pos)]⟩
  have hmul := mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ h1γ_pos hη_pos).mpr (by nlinarith [hγ.2]) : γ / (1 - γ) ≤ (1 - η) / η)
    (div_pos hη_pos h1η_pos).le
  rw [show ((1 - η) / η) * (η / (1 - η)) = 1 by field_simp [hη_pos.ne', h1η_pos.ne']] at hmul
  linarith

/-- Upper bound in the **Bellini–Klar–Müller–Rosazza Gianin Kusuoka representation** of
`measureExpectile μ α` for $\alpha \in [1/2, 1)$ and $\gamma \in [0, 1 - \eta]$, where
$\eta = (1 - \alpha)/\alpha$. -/
theorem kusuoka_expectile_le {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {γ : ℝ} (hγ : γ ∈ Icc 0 (1 - (1 - α) / α)) :
    let η := (1 - α) / α
    (1 - γ) * (∫ y, y ∂μ) +
        γ * expectedShortfall μ (1 - (γ / (1 - γ)) * (η / (1 - η))) ≤ measureExpectile μ α := by
  intro η
  have hint_le : ∫ y, y ∂μ ≤ measureExpectile μ α := by
    rw [measureExpectile_def]; exact integral_le_expectile hμ ⟨by linarith [hα.1], hα.2⟩ hα.1
  rcases hγ.1.eq_or_lt with rfl | hγ_pos
  · simpa using hint_le
  · have hα_gt : 1 / 2 < α := lt_of_le_of_ne hα.1 fun heq ↦ by
      have hη1 : η = 1 := by simp only [η, ← heq]; norm_num
      linarith [hγ.2]
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hα.2) (by linarith)
    have h1η_pos : 0 < 1 - η := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    rcases hγ.2.eq_or_lt with hγ_eq | hγ_lt
    · rw [show 1 - (γ / (1 - γ)) * (η / (1 - η)) = 0 by
          rw [hγ_eq, sub_sub_cancel, div_mul_div_comm, mul_comm (1 - η),
            div_self (mul_ne_zero hη_pos.ne' h1η_pos.ne'), sub_self],
        expectedShortfall_zero]
      linarith
    · have h1γ_pos : 0 < 1 - γ := by linarith [hη_pos]
      set q := 1 - (γ / (1 - γ)) * (η / (1 - η))
      have hq_mem := kusuoka_q_mem_Ico ⟨hα_gt, hα.2⟩ ⟨hγ_pos, hγ_lt.le⟩
      have hq0 : 0 < q := by
        have h2 := mul_lt_mul_of_pos_right ((div_lt_div_iff₀ h1γ_pos hη_pos).mpr (by nlinarith) :
          γ / (1 - γ) < (1 - η) / η) (div_pos hη_pos h1η_pos)
        rw [show ((1 - η) / η) * (η / (1 - η)) = 1 by field_simp [hη_pos.ne', h1η_pos.ne']] at h2
        linarith
      set x := measureExpectile μ α
      have hru := expectedShortfall_le_rockafellarUryasevObj hμ ⟨hq0, hq_mem.2⟩ x
      rw [rockafellarUryasevObj_apply] at hru
      have hmul := mul_le_mul_of_nonneg_left (by linarith : expectedShortfall μ q - x ≤
        (1 - q)⁻¹ * ∫ y, max (y - x) 0 ∂μ) hγ_pos.le
      rw [← mul_assoc, show γ * (1 - q)⁻¹ = (1 - γ) * ((1 - η) / η) by
        simp only [q]; field_simp [h1γ_pos.ne', hη_pos.ne', h1η_pos.ne', hγ_pos.ne']; ring] at hmul
      linarith [measureExpectile_mean_sub_eq_ratio hα hμ, show (1 - γ) * ((∫ y, y ∂μ) - x) +
        (1 - γ) * ((1 - η) / η) * ∫ y, max (y - x) 0 ∂μ = 0 by
        rw [measureExpectile_mean_sub_eq_ratio hα hμ]; ring]

private lemma ae_nonpos_of_integral_max_eq_zero {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf : Integrable (fun y ↦ max (f y) 0) μ) (h0 : ∫ y, max (f y) 0 ∂μ = 0) :
    ∀ᵐ y ∂μ, f y ≤ 0 :=
  ((integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_right _ _) hf).mp h0).mono fun _ hy ↦
    (le_max_left _ _).trans_eq hy

/-- Attainment in the **Bellini–Klar–Müller–Rosazza Gianin Kusuoka representation** of
`measureExpectile μ α` for $\alpha \in [1/2, 1)$. -/
theorem exists_kusuoka_expectile_eq {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    let η := (1 - α) / α
    ∃ γ ∈ Icc 0 (1 - η), (1 - γ) * (∫ y, y ∂μ) +
        γ * expectedShortfall μ (1 - (γ / (1 - γ)) * (η / (1 - η))) = measureExpectile μ α := by
  intro η; have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  rcases hα.1.eq_or_lt with hα_half | hα_gt
  · rw [← hα_half, measureExpectile_half hμ]
    exact ⟨0, ⟨le_rfl, by simp only [η, ← hα_half]; norm_num⟩, by simp⟩
  · have hη_pos : 0 < η := div_pos (sub_pos.mpr hα.2) (by linarith)
    have h1η_pos : 0 < 1 - η := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    set x := measureExpectile μ α; set q := μ.real (Iio x)
    rcases measureReal_nonneg.eq_or_lt with hq0 | hq_pos
    · have hae_ge : ∀ᵐ y ∂μ, x ≤ y := by
        have hq0' : μ.real (Iio x) = 0 := hq0.symm
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at hq0'
        rw [ae_iff]; convert hq0' using 2; ext y; simp [not_le]
      have hscore : α * ∫ y : ℝ, (y - x)⁺ ∂μ = (1 - α) * ∫ y : ℝ, (y - x)⁻ ∂μ := by
        have h := isExpectile_iff.mp (isExpectile_expectile hμ hα_oo)
        simpa only [← measureExpectile_def, id_eq] using h
      rw [integral_eq_zero_of_ae (hae_ge.mono fun y hy ↦
        negPart_eq_zero.mpr (sub_nonneg.mpr hy)), mul_zero] at hscore
      have hpos_int : Integrable (fun y : ℝ ↦ max (y - x) 0) μ := by
        simpa only [posPart_def, Pi.sub_def, id_eq] using (hμ.sub (integrable_const x)).pos_part
      have hae_le : ∀ᵐ y ∂μ, y ≤ x := (ae_nonpos_of_integral_max_eq_zero hpos_int
        (by simpa only [posPart_def] using
          (mul_eq_zero.mp hscore).resolve_left hα_oo.1.ne')).mono fun _ hy ↦ sub_nonpos.mp hy
      exact ⟨0, ⟨le_rfl, h1η_pos.le⟩, by
        simp [integral_congr_ae ((hae_ge.and hae_le).mono fun _ ⟨h1, h2⟩ ↦ h2.antisymm h1)]⟩
    · rcases (measureReal_le_one (μ := μ) (s := Iio x)).eq_or_lt with hq1 | hq_lt1
      · exfalso
        have hae_lt : ∀ᵐ y ∂μ, y < x := by
          have h1 : μ (Iio x) = 1 := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iio x)), ← measureReal_def, hq1,
              ENNReal.ofReal_one]
          rw [ae_iff]; convert (by rw [measure_compl measurableSet_Iio (measure_ne_top μ _),
            h1, measure_univ (μ := μ), tsub_self] : μ (Iio x)ᶜ = 0) using 2; ext y; simp
        have hscore : α * ∫ y : ℝ, (y - x)⁺ ∂μ = (1 - α) * ∫ y : ℝ, (y - x)⁻ ∂μ := by
          have h := isExpectile_iff.mp (isExpectile_expectile hμ hα_oo)
          simpa only [← measureExpectile_def, id_eq] using h
        rw [integral_eq_zero_of_ae (hae_lt.mono fun y hy ↦
          posPart_eq_zero.mpr (sub_nonpos.mpr hy.le)), mul_zero] at hscore
        have hneg_int : Integrable (fun y : ℝ ↦ max (x - y) 0) μ := by
          simpa only [posPart_def, Pi.sub_def, id_eq] using ((integrable_const x).sub hμ).pos_part
        have hneg0 : ∫ y : ℝ, max (x - y) 0 ∂μ = 0 := by
          have h := (mul_eq_zero.mp hscore.symm).resolve_left (sub_pos.mpr hα.2).ne'
          simpa only [negPart_def, neg_sub] using h
        obtain ⟨y, hy1, hy2⟩ := (hae_lt.and ((ae_nonpos_of_integral_max_eq_zero hneg_int hneg0).mono
          fun _ hy ↦ sub_nonpos.mp hy)).exists
        exact hy1.not_ge hy2
      · set den := 1 - q * (1 - η); have hden_pos : 0 < den := by nlinarith
        set γ := (1 - q) * (1 - η) / den
        have hγ_pos : 0 < γ := div_pos (mul_pos (by linarith) h1η_pos) hden_pos
        have hγ_lt : γ < 1 - η := by
          rw [div_lt_iff₀ hden_pos]; nlinarith [mul_pos (mul_pos hq_pos hη_pos) h1η_pos]
        have hq_eq : 1 - (γ / (1 - γ)) * (η / (1 - η)) = q := by
          have h1γ : 1 - γ = η / den := by
            rw [eq_div_iff hden_pos.ne', sub_mul, one_mul]
            dsimp only [γ]; rw [div_mul_cancel₀ _ hden_pos.ne']; dsimp only [den]; ring
          rw [h1γ]; dsimp only [γ]
          field_simp [hden_pos.ne', h1η_pos.ne', hη_pos.ne', sub_ne_zero.mpr hq_lt1.ne']; ring
        have hru := rockafellarUryasevObj_eq_expectedShortfall_of_mem hμ ⟨hq_pos, hq_lt1⟩ le_rfl
          (by rw [cdf_eq_real]
              exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Iio_subset_Iic_self))
        rw [rockafellarUryasevObj_apply] at hru
        refine ⟨γ, ⟨hγ_pos.le, hγ_lt.le⟩, ?_⟩; rw [hq_eq, ← hru]
        have hcoeff : γ * (1 - q)⁻¹ = (1 - γ) * ((1 - η) / η) := by
          rw [← hq_eq, sub_sub_cancel]
          field_simp [(sub_pos.mpr hγ_lt).ne', h1η_pos.ne', hη_pos.ne', hγ_pos.ne']
        calc (1 - γ) * (∫ y, y ∂μ) + γ * (x + (1 - q)⁻¹ * ∫ y, max (y - x) 0 ∂μ)
            = x + (1 - γ) * ((∫ y, y ∂μ) - x) + (γ * (1 - q)⁻¹) * ∫ y, max (y - x) 0 ∂μ := by ring
          _ = x := by rw [hcoeff, measureExpectile_mean_sub_eq_ratio hα hμ]; ring

/-- **Bellini–Klar–Müller–Rosazza Gianin Kusuoka representation** (`IsGreatest`) of
`measureExpectile μ α` for $\alpha \in [1/2, 1)$. -/
theorem isGreatest_kusuoka_expectile {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    let η := (1 - α) / α
    IsGreatest ((fun γ ↦ (1 - γ) * (∫ y, y ∂μ) +
        γ * expectedShortfall μ (1 - (γ / (1 - γ)) * (η / (1 - η)))) '' Icc 0 (1 - η))
      (measureExpectile μ α) := by
  intro η; obtain ⟨γ, hγ, heq⟩ := exists_kusuoka_expectile_eq hα hμ
  exact ⟨⟨γ, hγ, heq⟩, by rintro _ ⟨γ', hγ', rfl⟩; exact kusuoka_expectile_le hα hμ hγ'⟩

/-- **Bellini–Klar–Müller–Rosazza Gianin Kusuoka representation**: for $\alpha \in [1/2, 1)$,
$\eta = (1 - \alpha)/\alpha$, `[IsProbabilityMeasure μ]`, and `Integrable id μ`,
`measureExpectile μ α` equals the supremum over $\gamma \in [0, 1 - \eta]$ of
`(1 - γ) * (∫ y, y ∂μ) + γ * expectedShortfall μ (1 - (γ / (1 - γ)) * (η / (1 - η)))`. -/
theorem measureExpectile_eq_sSup_kusuoka {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    let η := (1 - α) / α
    measureExpectile μ α = sSup ((fun γ ↦ (1 - γ) * (∫ y, y ∂μ) +
        γ * expectedShortfall μ (1 - (γ / (1 - γ)) * (η / (1 - η)))) '' Icc 0 (1 - η)) :=
  (isGreatest_kusuoka_expectile hα hμ).csSup_eq.symm

private lemma spectralRiskMeasure_kusuoka_eq {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {γ : ℝ} (hγ : γ ∈ Icc 0 (1 - (1 - α) / α)) :
    let η := (1 - α) / α
    spectralRiskMeasure (meanCVaRSpectrum (1 - (γ / (1 - γ)) * (η / (1 - η))) γ) μ =
      (1 - γ) * (∫ y, y ∂μ) + γ * expectedShortfall μ (1 - (γ / (1 - γ)) * (η / (1 - η))) := by
  intro η; rcases hγ.1.eq_or_lt with rfl | hγ_pos
  · have hspec : meanCVaRSpectrum (1 - 0 / (1 - 0) * (η / (1 - η))) 0 = fun _ ↦ 1 := by
      ext t; simp [meanCVaRSpectrum_apply]
    rw [hspec, spectralRiskMeasure_apply]; simp [Measure.setIntegral_quantile_eq_integral]
  · have hα_gt : 1 / 2 < α := lt_of_le_of_ne hα.1 fun heq ↦ by
      have hη1 : η = 1 := by simp only [η, ← heq]; norm_num
      linarith [hγ.2]
    exact spectralRiskMeasure_meanCVaRSpectrum (kusuoka_q_mem_Ico ⟨hα_gt, hα.2⟩ ⟨hγ_pos, hγ.2⟩) γ hμ

/-- Spectral risk measure formulation of the Kusuoka representation via
`ProbabilityTheory.meanCVaRSpectrum`. -/
theorem measureExpectile_eq_sSup_spectralRiskMeasure {α : ℝ} (hα : α ∈ Ico (1 / 2) 1)
    {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    let η := (1 - α) / α
    measureExpectile μ α = sSup ((fun γ ↦
        spectralRiskMeasure (meanCVaRSpectrum (1 - (γ / (1 - γ)) * (η / (1 - η))) γ) μ) ''
      Icc 0 (1 - η)) := by
  intro η; rw [measureExpectile_eq_sSup_kusuoka hα hμ]; congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨γ, hγ, heq⟩ ↦ ⟨γ, hγ, by rw [spectralRiskMeasure_kusuoka_eq hα hμ hγ, heq]⟩,
    fun ⟨γ, hγ, heq⟩ ↦ ⟨γ, hγ, by rw [← spectralRiskMeasure_kusuoka_eq hα hμ hγ, heq]⟩⟩

end KusuokaRepresentation

/-! ### Dual expectile norm on `Lp ℝ ⊤ P` -/

section DualNorm

variable {Ω : Type*} [MeasurableSpace Ω]

private def expectileDualNormSet (P : Measure Ω) (α : ℝ) (Z : Lp ℝ ⊤ P) : Set ℝ :=
  { ∫ ω, Y ω * Z ω ∂P | (Y : Lp ℝ 1 P) (_ : l1Expectile P α |Y| ≤ 1) }

/-- The **dual expectile norm** on `Lp ℝ ⊤ P` associated with `l1Expectile P α`:
$\|Z\|_\alpha^* = \sup \{ \int Y Z\,dP : Y \in L^1(P),\ e_\alpha(|Y|) \le 1 \}$. -/
noncomputable def expectileDualNorm (P : Measure Ω) (α : ℝ) (Z : Lp ℝ ⊤ P) : ℝ :=
  sSup (expectileDualNormSet P α Z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.expectileDualNorm`. -/
lemma expectileDualNorm_def (P : Measure Ω) (α : ℝ) (Z : Lp ℝ ⊤ P) :
    expectileDualNorm P α Z =
      sSup { ∫ ω, Y ω * Z ω ∂P | (Y : Lp ℝ 1 P) (_ : l1Expectile P α |Y| ≤ 1) } := (rfl)

private lemma isProb_map_of_int {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) : IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance

private lemma int_id_map_of_int {P : Measure Ω} {X : Ω → ℝ} (hX : Integrable X P) :
    Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma ae_abs_le_norm_Lp_top {P : Measure Ω} (Z : Lp ℝ ⊤ P) : ∀ᵐ ω ∂P, |Z ω| ≤ ‖Z‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup (⇑Z) P] with ω hω
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable Z), Real.eNorm_eq_ofReal_abs] at hω
  rw [Lp.norm_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Z)]
  exact hω

private lemma integrable_bdd_mul_Lp_top {P : Measure Ω} {g : Ω → ℝ} (hg : Integrable g P)
    (Z : Lp ℝ ⊤ P) : Integrable (fun ω ↦ g ω * Z ω) P :=
  (hg.bdd_mul (Lp.aestronglyMeasurable Z) ((ae_abs_le_norm_Lp_top Z).mono fun _ hω ↦ by
    simpa [Real.norm_eq_abs] using hω)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integrable_abs_Lp_top {P : Measure Ω} [IsFiniteMeasure P] (Z : Lp ℝ ⊤ P) :
    Integrable (⇑|Z|) P := memLp_one_iff_integrable.mp ((Lp.memLp |Z|).mono_exponent le_top)

private lemma integrable_bdd_mul_of_bounds {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ M) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω * g ω) P := hg.bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2)

private lemma abs_integral_mul_Lp_top_le {P : Measure Ω} (Y : Lp ℝ 1 P) (Z : Lp ℝ ⊤ P) :
    |∫ ω, Y ω * Z ω ∂P| ≤ ‖Y‖ * ‖Z‖ := by
  have hmono := integral_mono_ae (integrable_bdd_mul_Lp_top (L1.integrable_coeFn Y) Z).abs
    ((L1.integrable_coeFn Y).norm.const_mul ‖Z‖) ((ae_abs_le_norm_Lp_top Z).mono fun ω hω ↦ by
      dsimp only; rw [abs_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hω (abs_nonneg _))
  rw [integral_const_mul, ← L1.norm_eq_integral_norm, mul_comm] at hmono
  exact abs_integral_le_integral_abs.trans hmono

private lemma nonempty_expectileDualNormSet {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) : (expectileDualNormSet P α Z).Nonempty :=
  ⟨0, ⟨0, (by rw [(l1Expectile_abs_eq_zero_iff hα 0).mpr rfl]; exact zero_le_one), by simp⟩⟩

private lemma mem_expectileDualNormSet_le_norm {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) {r : ℝ} (hr : r ∈ expectileDualNormSet P α Z) :
    r ≤ ‖Z‖ := by
  rcases hr with ⟨Y, hY, rfl⟩
  exact (le_abs_self _).trans ((abs_integral_mul_Lp_top_le Y Z).trans
    (mul_le_of_le_one_left (norm_nonneg Z) ((norm_le_l1Expectile_abs hα Y).trans hY)))

private lemma bddAbove_expectileDualNormSet {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) : BddAbove (expectileDualNormSet P α Z) :=
  ⟨‖Z‖, fun _ hr ↦ mem_expectileDualNormSet_le_norm hα Z hr⟩

/-- Nonnegativity of `expectileDualNorm P α Z` for $\alpha \in [1/2, 1)$. -/
theorem expectileDualNorm_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) : 0 ≤ expectileDualNorm P α Z :=
  le_csSup (bddAbove_expectileDualNormSet hα Z)
    ⟨0, (by rw [(l1Expectile_abs_eq_zero_iff hα 0).mpr rfl]; exact zero_le_one), by simp⟩

/-- `expectileDualNorm P α Z ≤ ‖Z‖` for $\alpha \in [1/2, 1)$. -/
theorem expectileDualNorm_le_norm {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) : expectileDualNorm P α Z ≤ ‖Z‖ :=
  csSup_le (nonempty_expectileDualNormSet hα Z) fun _ hr ↦ mem_expectileDualNormSet_le_norm hα Z hr

/-- At `0 : Lp ℝ ⊤ P`, `expectileDualNorm P α 0 = 0` for $\alpha \in [1/2, 1)$. -/
theorem expectileDualNorm_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) : expectileDualNorm P α 0 = 0 :=
  le_antisymm ((expectileDualNorm_le_norm hα 0).trans (by simp)) (expectileDualNorm_nonneg hα 0)

/-- Invariance of `expectileDualNorm P α` under negation. -/
@[simp] theorem expectileDualNorm_neg {P : Measure Ω} (α : ℝ)
    (Z : Lp ℝ ⊤ P) : expectileDualNorm P α (-Z) = expectileDualNorm P α Z := by
  have hneg : ∀ (Y : Lp ℝ 1 P) (W : Lp ℝ ⊤ P), ∫ ω, (-Y) ω * (-W) ω ∂P = ∫ ω, Y ω * W ω ∂P :=
    fun Y W ↦ integral_congr_ae ((Lp.coeFn_neg Y).and (Lp.coeFn_neg W) |>.mono fun ω ⟨h1, h2⟩ ↦ by
      dsimp only; rw [h1, h2, Pi.neg_apply, Pi.neg_apply]; ring)
  unfold expectileDualNorm; congr 1; ext r; simp only [expectileDualNormSet, mem_ofPred_eq]
  exact ⟨fun ⟨Y, hY, heq⟩ ↦ ⟨-Y, by simpa using hY, by
      have h1 := hneg Y (-Z); simp only [neg_neg] at h1; exact h1.trans heq⟩,
    fun ⟨Y, hY, heq⟩ ↦ ⟨-Y, by simpa using hY, (hneg Y Z).trans heq⟩⟩

/-- Absolute homogeneity of `expectileDualNorm P α` for $\alpha \in [1/2, 1)$. -/
theorem expectileDualNorm_smul {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (c : ℝ) (Z : Lp ℝ ⊤ P) :
    expectileDualNorm P α (c • Z) = |c| * expectileDualNorm P α Z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [expectileDualNorm_zero hα]
  · set sc : ℝ := if 0 ≤ c then 1 else -1
    have hsc_abs : |sc| = 1 := by dsimp only [sc]; split_ifs <;> norm_num
    have hsc2 : sc * sc = 1 := by dsimp only [sc]; split_ifs <;> norm_num
    have hsc_mul : sc * c = |c| := by
      dsimp only [sc]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, not_le.mp, h]
    have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
    have hint_sc : ∀ Y : Lp ℝ 1 P, |c| * ∫ ω, (sc • Y) ω * Z ω ∂P = ∫ ω, Y ω * (c • Z) ω ∂P :=
      fun Y ↦ by
        rw [← integral_const_mul]; refine integral_congr_ae ((Lp.coeFn_smul sc Y).and
          (Lp.coeFn_smul c Z) |>.mono fun ω ⟨h1, h2⟩ ↦ ?_)
        simp only [h1, h2, Pi.smul_apply, smul_eq_mul]
        calc |c| * (sc * Y ω * Z ω) = (sc * sc) * c * Y ω * Z ω := by rw [← hsc_mul]; ring
          _ = Y ω * (c * Z ω) := by rw [hsc2]; ring
    rw [expectileDualNorm, expectileDualNorm, ← smul_eq_mul,
      ← Real.sSup_smul_of_nonneg (abs_nonneg c)]; congr 1; ext r
    simp only [expectileDualNormSet, Set.mem_smul_set, smul_eq_mul, mem_ofPred_eq]
    refine ⟨fun ⟨Y, hY, heq⟩ ↦ ⟨_, ⟨sc • Y, by rwa [l1Expectile_abs_smul hα_oo, hsc_abs, one_mul],
        rfl⟩, heq ▸ hint_sc Y⟩, fun ⟨_, ⟨Y, hY, rfl⟩, heq⟩ ↦
      ⟨sc • Y, by rwa [l1Expectile_abs_smul hα_oo, hsc_abs, one_mul], ?_⟩⟩
    rw [← heq, ← hint_sc (sc • Y), smul_smul, hsc2, one_smul]

/-- Triangle inequality (subadditivity) of `expectileDualNorm P α` for $\alpha \in [1/2, 1)$. -/
theorem expectileDualNorm_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z₁ Z₂ : Lp ℝ ⊤ P) :
    expectileDualNorm P α (Z₁ + Z₂) ≤ expectileDualNorm P α Z₁ + expectileDualNorm P α Z₂ := by
  refine csSup_le (nonempty_expectileDualNormSet hα _) ?_; rintro _ ⟨Y, hY, rfl⟩
  have hae : (fun ω ↦ Y ω * (Z₁ + Z₂) ω) =ᵐ[P] fun ω ↦ Y ω * Z₁ ω + Y ω * Z₂ ω :=
    (Lp.coeFn_add Z₁ Z₂).mono fun ω hω ↦ by dsimp only; rw [hω, Pi.add_apply, mul_add]
  rw [integral_congr_ae hae, integral_add (integrable_bdd_mul_Lp_top (L1.integrable_coeFn Y) Z₁)
      (integrable_bdd_mul_Lp_top (L1.integrable_coeFn Y) Z₂)]
  exact add_le_add (le_csSup (bddAbove_expectileDualNormSet hα Z₁) ⟨Y, hY, rfl⟩)
    (le_csSup (bddAbove_expectileDualNormSet hα Z₂) ⟨Y, hY, rfl⟩)

private noncomputable def dualNormObj (P : Measure Ω) (α : ℝ) (Z : Lp ℝ ⊤ P) (β : ℝ) : ℝ :=
  (1 - β) * rvExpectedShortfall P β ⇑|Z| + β * ((1 - α) / α) * ‖Z‖

private lemma rvExpectedShortfall_abs_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Lp ℝ ⊤ P) {γ : ℝ} (hγ : γ ∈ Ioo 0 1) : 0 ≤ rvExpectedShortfall P γ ⇑|Z| := by
  have hZ_int := integrable_abs_Lp_top Z; let _ := isProb_map_of_int hZ_int
  rw [rvExpectedShortfall_apply]
  refine (show (0 : ℝ) ≤ ∫ x, id x ∂P.map ⇑|Z| by
      rw [integral_map (Lp.aestronglyMeasurable |Z|).aemeasurable aestronglyMeasurable_id]
      exact integral_nonneg_of_ae ((Lp.coeFn_abs Z).mono fun ω hω ↦ by simp [hω])).trans
    (integral_le_expectedShortfall (int_id_map_of_int hZ_int) ⟨hγ.1.le, hγ.2⟩)

private lemma bddAbove_dualNormObj {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) : BddAbove (dualNormObj P α Z '' Ioo 0 1) := by
  refine ⟨‖Z‖, ?_⟩; rintro _ ⟨β, hβ, rfl⟩
  have hη : (1 - α) / α ≤ 1 := (div_le_one (by linarith [hα.1])).mpr (by linarith [hα.1])
  have hes : rvExpectedShortfall P β ⇑|Z| ≤ ‖Z‖ :=
    (rvExpectedShortfall_mono_ae hβ (integrable_abs_Lp_top Z) (integrable_const _)
      ((Lp.coeFn_abs Z).and (ae_abs_le_norm_Lp_top Z) |>.mono fun _ ⟨h1, h2⟩ ↦ by
        simpa [h1] using h2)).trans_eq (rvExpectedShortfall_const hβ ‖Z‖)
  dsimp only [dualNormObj]; linarith [mul_le_mul_of_nonneg_left hes (sub_pos.mpr hβ.2).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη hβ.1.le) (norm_nonneg Z)]

private lemma tendsto_one_sub_inv_mul (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * c) atTop (𝓝 c) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).mul (tendsto_const_nhds (x := c))

private lemma integral_one_sub_mul_sub_const {P : Measure Ω} [IsProbabilityMeasure P]
    {U f : Ω → ℝ} (hU : Integrable U P) (hUf : Integrable (fun ω ↦ (1 - U ω) * f ω) P) (t : ℝ) :
    ∫ ω, (1 - U ω) * (f ω - t) ∂P = (∫ ω, (1 - U ω) * f ω ∂P) - (1 - ∫ ω, U ω ∂P) * t := by
  have hsub : Integrable (fun ω ↦ (1 - U ω) * t) P := ((integrable_const 1).sub hU).mul_const t
  rw [show (fun ω ↦ (1 - U ω) * (f ω - t)) = fun ω ↦ (1 - U ω) * f ω - (1 - U ω) * t by
      ext ω; ring, integral_sub hUf hsub, integral_mul_const,
    integral_sub (integrable_const 1) hU, integral_const, probReal_univ, one_smul]

private lemma rvExpectedShortfall_eq_ru_of_var {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : Integrable W P) {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    let t := (P.map W).quantile β
    t + (1 - β)⁻¹ * ∫ ω, max (W ω - t) 0 ∂P = rvExpectedShortfall P β W := by
  let _ := isProb_map_of_int hW
  rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk (int_id_map_of_int hW) hβ,
    rockafellarUryasevObj_apply, valueAtRisk_apply,
    integral_map hW.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

private lemma le_sSup_dualNormObj_limits {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) :
    (∫ ω, (|Z| : Lp ℝ ⊤ P) ω ∂P) ≤ sSup (dualNormObj P α Z '' Ioo 0 1) ∧
      ((1 - α) / α) * ‖Z‖ ≤ sSup (dualNormObj P α Z '' Ioo 0 1) := by
  have hbdd := bddAbove_dualNormObj hα Z
  have hη_nn : 0 ≤ (1 - α) / α := div_nonneg (sub_pos.mpr hα.2).le (by linarith [hα.1])
  have hZ_int := integrable_abs_Lp_top Z; let _ := isProb_map_of_int hZ_int
  refine ⟨le_of_tendsto (tendsto_one_sub_inv_mul _) (Eventually.of_forall fun n ↦ ?_),
    le_of_tendsto (tendsto_one_sub_inv_mul _) (Eventually.of_forall fun n ↦ ?_)⟩
  · set γ := 1 / ((n : ℝ) + 2); have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hγ : γ ∈ Ioo 0 1 := ⟨one_div_pos.mpr hn, (div_lt_one hn).mpr (by linarith)⟩
    have hes := integral_le_expectedShortfall (int_id_map_of_int hZ_int) ⟨hγ.1.le, hγ.2⟩
    rw [show (∫ x, x ∂P.map ⇑|Z|) = ∫ ω, (|Z| : Lp ℝ ⊤ P) ω ∂P from
      integral_map (Lp.aestronglyMeasurable |Z|).aemeasurable aestronglyMeasurable_id,
      ← rvExpectedShortfall_apply] at hes
    refine (show (1 - γ) * ∫ ω, (|Z| : Lp ℝ ⊤ P) ω ∂P ≤ dualNormObj P α Z γ by
      dsimp only [dualNormObj]; linarith [mul_le_mul_of_nonneg_left hes (sub_pos.mpr hγ.2).le,
        mul_nonneg (mul_nonneg hγ.1.le hη_nn) (norm_nonneg Z)]).trans (le_csSup hbdd ⟨γ, hγ, rfl⟩)
  · set γ := 1 - 1 / ((n : ℝ) + 2); have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hγ : γ ∈ Ioo 0 1 :=
      ⟨sub_pos.mpr ((div_lt_one hn).mpr (by linarith)), by linarith [one_div_pos.mpr hn]⟩
    refine (show γ * (((1 - α) / α) * ‖Z‖) ≤ dualNormObj P α Z γ by
      dsimp only [dualNormObj]
      linarith [mul_nonneg (sub_pos.mpr hγ.2).le (rvExpectedShortfall_abs_nonneg Z hγ)]).trans
      (le_csSup hbdd ⟨γ, hγ, rfl⟩)

private lemma ae_zero_of_integral_nonpos {P : Measure Ω} {f : Ω → ℝ}
    (hf0 : ∀ᵐ ω ∂P, 0 ≤ f ω) (hf : Integrable f P) (hint : ∫ ω, f ω ∂P ≤ 0) : f =ᵐ[P] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hf0 hf).mp (le_antisymm hint (integral_nonneg_of_ae hf0))

private lemma expectileDualNorm_le_sSup {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) :
    expectileDualNorm P α Z ≤ sSup (dualNormObj P α Z '' Ioo 0 1) := by
  set η := (1 - α) / α; have hbdd := bddAbove_dualNormObj hα Z
  have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨hlim0, hlim1⟩ := le_sSup_dualNormObj_limits hα Z
  refine csSup_le (nonempty_expectileDualNormSet hα Z) ?_; rintro _ ⟨Y, hY, rfl⟩
  set W : Ω → ℝ := fun ω ↦ (|Y| : Lp ℝ 1 P) ω
  have hW_int : Integrable W P := L1.integrable_coeFn |Y|
  have hW_nn : ∀ᵐ ω ∂P, 0 ≤ W ω := (Lp.coeFn_abs Y).mono fun ω hω ↦ by simp [W, hω]
  set U : Ω → ℝ := fun ω ↦ max (1 - W ω) 0; set V : Ω → ℝ := fun ω ↦ max (W ω - 1) 0
  have hU_int : Integrable U P := by
    simpa only [U, posPart_def, Pi.sub_def] using ((integrable_const 1).sub hW_int).pos_part
  have hV_int : Integrable V P := by
    simpa only [V, posPart_def, Pi.sub_def] using (hW_int.sub (integrable_const 1)).pos_part
  have hUV_le : ∫ ω, V ω ∂P ≤ η * ∫ ω, U ω ∂P := by
    rw [l1Expectile_apply, expectile_le_iff_nonpos_expectileScore hW_int hα_oo 1,
      expectileScore_apply] at hY
    have hpos : (fun ω ↦ (W ω - 1)⁺) = V := funext fun ω ↦ posPart_def (W ω - 1)
    have hneg : (fun ω ↦ (W ω - 1)⁻) = U := funext fun ω ↦ by
      rw [negPart_def, neg_sub]
    rw [hpos, hneg] at hY
    calc ∫ ω, V ω ∂P = (α * ∫ ω, V ω ∂P) / α := by field_simp [hα_oo.1.ne']
      _ ≤ ((1 - α) * ∫ ω, U ω ∂P) / α := div_le_div_of_nonneg_right (by linarith) hα_oo.1.le
      _ = η * ∫ ω, U ω ∂P := by simp only [η]; ring
  set β := ∫ ω, U ω ∂P
  have hU_ae : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ U ω ≤ 1 :=
    hW_nn.mono fun ω hω ↦ ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩
  have hβ0 : 0 ≤ β := integral_nonneg_of_ae (hU_ae.mono fun _ h ↦ h.1)
  have hβ1 : β ≤ 1 :=
    (integral_mono_ae hU_int (integrable_const 1) (hU_ae.mono fun _ h ↦ h.2)).trans_eq (by simp)
  have hZ_int := integrable_abs_Lp_top Z
  have h1UZ_int : Integrable (fun ω ↦ (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω) P :=
    integrable_bdd_mul_Lp_top ((integrable_const 1).sub hU_int) |Z|
  have hVZ_int : Integrable (fun ω ↦ V ω * (|Z| : Lp ℝ ⊤ P) ω) P :=
    integrable_bdd_mul_Lp_top hV_int |Z|
  have hYZ_le : ∫ ω, Y ω * Z ω ∂P ≤
      (∫ ω, (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω ∂P) + ∫ ω, V ω * (|Z| : Lp ℝ ⊤ P) ω ∂P := by
    have h1 := integral_mono_ae (integrable_bdd_mul_Lp_top (L1.integrable_coeFn Y) Z)
      (integrable_bdd_mul_Lp_top hW_int |Z|) ((Lp.coeFn_abs Y).and (Lp.coeFn_abs Z) |>.mono
        fun ω ⟨hY', hZ'⟩ ↦ by simpa only [W, hY', hZ'] using
          (le_abs_self (Y ω * Z ω)).trans_eq (abs_mul (Y ω) (Z ω)))
    rw [show (fun ω ↦ W ω * (|Z| : Lp ℝ ⊤ P) ω) = fun ω ↦
        (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω + V ω * (|Z| : Lp ℝ ⊤ P) ω by
      ext ω; dsimp only [U, V]; rcases le_or_gt (W ω) 1 with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]; ring,
      integral_add h1UZ_int hVZ_int] at h1; exact h1
  have hVZ_le : ∫ ω, V ω * (|Z| : Lp ℝ ⊤ P) ω ∂P ≤ β * η * ‖Z‖ := by
    have h1 := integral_mono_ae hVZ_int (hV_int.mul_const ‖Z‖)
      ((Lp.coeFn_abs Z).and (ae_abs_le_norm_Lp_top Z) |>.mono fun ω ⟨hZ', hN⟩ ↦
        mul_le_mul_of_nonneg_left (by simpa [hZ'] using hN) (le_max_right _ _))
    rw [integral_mul_const] at h1; rw [mul_comm β η]
    exact h1.trans (mul_le_mul_of_nonneg_right hUV_le (norm_nonneg Z))
  rcases hβ0.eq_or_lt with hβ_zero | hβ_pos
  · have hU0 : (fun ω ↦ (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω) =ᵐ[P] fun ω ↦ (|Z| : Lp ℝ ⊤ P) ω :=
      (ae_zero_of_integral_nonpos (hU_ae.mono fun _ h ↦ h.1) hU_int (by linarith)).mono
        fun ω hω ↦ by dsimp only; change U ω = 0 at hω; rw [hω, sub_zero, one_mul]
    have hV0 : (fun ω ↦ V ω * (|Z| : Lp ℝ ⊤ P) ω) =ᵐ[P] 0 :=
      (ae_zero_of_integral_nonpos (ae_of_all _ fun _ ↦ le_max_right _ _) hV_int
        (by have := hUV_le; rwa [← hβ_zero, mul_zero] at this)).mono
        fun ω hω ↦ by dsimp only [Pi.zero_apply]; change V ω = 0 at hω; rw [hω, zero_mul]
    rw [integral_congr_ae hU0, integral_eq_zero_of_ae hV0, add_zero] at hYZ_le; linarith
  · rcases hβ1.eq_or_lt with hβ_one | hβ_lt1
    · have h1U0 : (fun ω ↦ (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω) =ᵐ[P] 0 :=
        (ae_zero_of_integral_nonpos (hU_ae.mono fun _ h ↦ sub_nonneg.mpr h.2)
          ((integrable_const 1).sub hU_int) (by
            rw [integral_sub (integrable_const 1) hU_int, integral_const, probReal_univ,
              one_smul]; linarith)).mono
          fun ω hω ↦ by dsimp only [Pi.zero_apply]; change 1 - U ω = 0 at hω; rw [hω, zero_mul]
      rw [integral_eq_zero_of_ae h1U0, zero_add] at hYZ_le; rw [hβ_one, one_mul] at hVZ_le; linarith
    · have hβ : β ∈ Ioo 0 1 := ⟨hβ_pos, hβ_lt1⟩; set t := (P.map ⇑|Z|).quantile β
      have h1UZ_le : ∫ ω, (1 - U ω) * ((|Z| : Lp ℝ ⊤ P) ω - t) ∂P ≤
          ∫ ω, max ((|Z| : Lp ℝ ⊤ P) ω - t) 0 ∂P := by
        refine integral_mono_ae
          ((h1UZ_int.sub (((integrable_const 1).sub hU_int).mul_const t)).congr
            (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring))
          (by simpa only [posPart_def, Pi.sub_def] using
            (hZ_int.sub (integrable_const t)).pos_part) (hU_ae.mono fun ω ⟨_, h1⟩ ↦ ?_)
        dsimp only; rcases le_or_gt ((|Z| : Lp ℝ ⊤ P) ω - t) 0 with hle | hgt
        · rw [max_eq_right hle]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hle
        · rw [max_eq_left hgt.le]; exact mul_le_of_le_one_left hgt.le (by linarith)
      have hsplit := integral_one_sub_mul_sub_const hU_int h1UZ_int t
      have hru := rvExpectedShortfall_eq_ru_of_var hZ_int hβ
      change t + (1 - β)⁻¹ * ∫ ω, max ((|Z| : Lp ℝ ⊤ P) ω - t) 0 ∂P =
        rvExpectedShortfall P β ⇑|Z| at hru; rw [hsplit] at h1UZ_le
      have h1UZ_es : ∫ ω, (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω ∂P ≤
          (1 - β) * rvExpectedShortfall P β ⇑|Z| := by
        rw [← hru, mul_add, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hβ.2).ne', one_mul]
        change ∫ ω, (1 - U ω) * (|Z| : Lp ℝ ⊤ P) ω ∂P - (1 - β) * t ≤
          ∫ ω, max ((|Z| : Lp ℝ ⊤ P) ω - t) 0 ∂P at h1UZ_le; linarith
      exact (hYZ_le.trans (add_le_add h1UZ_es hVZ_le)).trans (le_csSup hbdd ⟨β, hβ, rfl⟩)

private lemma exists_quantile_weight_partition {P : Measure Ω} [IsProbabilityMeasure P]
    {Wabs : Ω → ℝ} (hW_meas : Measurable Wabs) (hW_int : Integrable Wabs P)
    {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    ∃ U : Ω → ℝ, Measurable U ∧ (∀ ω, U ω ∈ Icc (0 : ℝ) 1) ∧ ∫ ω, U ω ∂P = β ∧
      ∫ ω, (1 - U ω) * Wabs ω ∂P = (1 - β) * rvExpectedShortfall P β Wabs := by
  set μW := P.map Wabs; let _ : IsProbabilityMeasure μW := isProb_map_of_int hW_int
  set t := μW.quantile β; have hIio := μW.measureReal_Iio_quantile_le hβ.1
  have hIic : β ≤ μW.real (Iic t) := by have h := μW.le_cdf_quantile hβ.2; rwa [cdf_eq_real] at h
  have hIic_add : μW.real (Iic t) = μW.real (Iio t) + μW.real {t} := by
    rw [show Iic t = Iio t ∪ {t} by ext x; simp [le_iff_eq_or_lt],
      measureReal_union (by simp) (measurableSet_singleton t)]
  set θ := if μW.real {t} = 0 then 0 else (β - μW.real (Iio t)) / μW.real {t}
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [θ]; split_ifs with ht0
    · exact ⟨le_rfl, zero_le_one⟩
    · have ht_pos : 0 < μW.real {t} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ht0)
      exact ⟨div_nonneg (sub_nonneg.mpr hIio) ht_pos.le,
        (div_le_one ht_pos).mpr (by linarith [hIic, hIic_add])⟩
  have hθ_eq : μW.real (Iio t) + θ * μW.real {t} = β := by
    dsimp only [θ]; split_ifs with ht0; · linarith [hIic, hIic_add]
    · rw [div_mul_cancel₀ _ ht0]; ring
  set U : Ω → ℝ := fun ω ↦ if Wabs ω < t then 1 else if Wabs ω = t then θ else 0
  have hU_meas : Measurable U :=
    Measurable.ite (measurableSet_lt hW_meas measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun hW_meas measurable_const) measurable_const
        measurable_const)
  have hU_mem : ∀ ω, U ω ∈ Icc (0 : ℝ) 1 := fun ω ↦ by
    dsimp only [U]; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, hθ_mem, ⟨le_rfl, zero_le_one⟩]
  have hU_integral : ∫ ω, U ω ∂P = β := by
    have hm1 : MeasurableSet (Wabs ⁻¹' Iio t) := hW_meas measurableSet_Iio
    have hm2 : MeasurableSet (Wabs ⁻¹' {t}) := hW_meas (measurableSet_singleton t)
    rw [show U = (Wabs ⁻¹' Iio t).indicator (fun _ ↦ (1 : ℝ)) +
        θ • (Wabs ⁻¹' {t}).indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; dsimp only [U, Pi.add_apply, Pi.smul_apply]; rw [smul_eq_mul]
      rcases lt_trichotomy (Wabs ω) t with hlt | heq | hgt
      · simp [hlt, hlt.ne]
      · simp [heq]
      · simp [not_lt.mpr hgt.le, hgt.ne']]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add
        ((integrable_indicator_iff hm1).2 (integrableOn_const (hs := measure_ne_top P _)))
        (((integrable_indicator_iff hm2).2
          (integrableOn_const (hs := measure_ne_top P _))).const_mul θ),
      integral_const_mul, integral_indicator_const (1 : ℝ) hm1,
      integral_indicator_const (1 : ℝ) hm2, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← map_measureReal_apply hW_meas measurableSet_Iio,
      ← map_measureReal_apply hW_meas (measurableSet_singleton t)]; exact hθ_eq
  refine ⟨U, hU_meas, hU_mem, hU_integral, ?_⟩
  have h1 := integral_one_sub_mul_sub_const
    (Integrable.of_bound hU_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hU_mem ω).1]; exact (hU_mem ω).2))
    (integrable_bdd_mul_of_bounds (M := 1) (measurable_const.sub hU_meas)
      (fun ω ↦ ⟨sub_nonneg.mpr (hU_mem ω).2, by linarith [(hU_mem ω).1]⟩) hW_int) t
  rw [hU_integral, show ∫ ω, (1 - U ω) * (Wabs ω - t) ∂P = ∫ ω, max (Wabs ω - t) 0 ∂P by
    congr 1 with ω; dsimp only [U]; rcases lt_trichotomy (Wabs ω) t with hlt | heq | hgt
    · simp [hlt, hlt.le]
    · simp [heq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', sub_zero, one_mul,
        max_eq_left (sub_nonneg.mpr hgt.le)]] at h1
  rw [← rvExpectedShortfall_eq_ru_of_var hW_int hβ, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (sub_pos.mpr hβ.2).ne', one_mul]; linarith

private lemma exists_bdd_spike {P : Measure Ω} [IsProbabilityMeasure P] (Z : Lp ℝ ⊤ P)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ V : Ω → ℝ, Measurable V ∧ (∃ M : ℝ, ∀ ω, 0 ≤ V ω ∧ V ω ≤ M) ∧
      ∫ ω, V ω ∂P ≤ c ∧ c * ‖Z‖ - ε / 2 ≤ ∫ ω, V ω * |Z ω| ∂P := by
  have hZ_meas : Measurable (⇑Z : Ω → ℝ) := (Lp.stronglyMeasurable Z).measurable
  have hW_int : Integrable (fun ω ↦ |Z ω|) P := (integrable_abs_Lp_top Z).congr (Lp.coeFn_abs Z)
  rcases (norm_nonneg Z).eq_or_lt with hZ0 | hZ_pos
  · refine ⟨0, measurable_zero, ⟨0, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, by simp [hc], ?_⟩
    rw [← hZ0]; simp; linarith
  · set δ := min (‖Z‖ / 2) (ε / (4 * (c + 1)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    set Eδ := {ω : Ω | ‖Z‖ - δ < |Z ω|}
    have hEδ_meas : MeasurableSet Eδ :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ_meas)
    have hEδ_pos : 0 < P.real Eδ := by
      by_contra hle; have h0 : P.real Eδ = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at h0
      have hae_le : ∀ᵐ ω ∂P, ‖(⇑Z : Ω → ℝ) ω‖ ≤ ‖Z‖ - δ := by
        rw [ae_iff]; convert h0 using 2; ext ω; simp [Eδ]
      have hge := ENNReal.toReal_le_of_le_ofReal
        (by linarith [min_le_left (‖Z‖ / 2) (ε / (4 * (c + 1)))])
        (eLpNormEssSup_le_of_ae_bound hae_le)
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable Z), ← Lp.norm_def] at hge; linarith
    set cV := c / P.real Eδ; have hcV_nn : 0 ≤ cV := div_nonneg hc hEδ_pos.le
    refine ⟨Eδ.indicator (fun _ ↦ cV), measurable_const.indicator hEδ_meas,
      ⟨cV, fun ω ↦ by by_cases hω : ω ∈ Eδ <;> simp [hω, hcV_nn]⟩, ?_, ?_⟩
    · rw [integral_indicator_const _ hEδ_meas, smul_eq_mul, mul_comm]
      simp only [cV, div_mul_cancel₀ _ hEδ_pos.ne']; exact le_rfl
    · have hint := integral_mono (((integrable_const cV).indicator hEδ_meas).const_mul (‖Z‖ - δ))
        (integrable_bdd_mul_of_bounds (M := cV) ((measurable_const (a := cV)).indicator hEδ_meas)
          (fun ω ↦ by by_cases hω : ω ∈ Eδ <;> simp [hω, hcV_nn]) hW_int) fun ω ↦ by
        by_cases hω : ω ∈ Eδ
        · rw [indicator_of_mem hω, mul_comm cV]; exact mul_le_mul_of_nonneg_right hω.le hcV_nn
        · simp [hω]
      rw [integral_const_mul, integral_indicator_const _ hEδ_meas, smul_eq_mul,
        show P.real Eδ * cV = c by simp only [cV]; field_simp [hEδ_pos.ne']] at hint
      have hδ_bound : δ * c ≤ ε / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hc).trans
        (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith)
      linarith

private lemma le_expectileDualNorm_of_mem_Ioo {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    dualNormObj P α Z β ≤ expectileDualNorm P α Z := by
  set η := (1 - α) / α; have hα_oo : α ∈ Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hα.2) hα_oo.1
  have hη_le : η ≤ 1 := (div_le_one hα_oo.1).mpr (by linarith [hα.1])
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  suffices h : ∃ Y : Lp ℝ 1 P, l1Expectile P α |Y| ≤ 1 ∧
      dualNormObj P α Z β - ε / 2 ≤ ∫ ω, Y ω * Z ω ∂P by
    obtain ⟨Y, hY, hle⟩ := h
    have hsup : ∫ ω, Y ω * Z ω ∂P ≤ expectileDualNorm P α Z :=
      le_csSup (bddAbove_expectileDualNormSet hα Z) ⟨Y, hY, rfl⟩
    linarith
  have hZ_meas : Measurable (⇑Z : Ω → ℝ) := (Lp.stronglyMeasurable Z).measurable
  set Wabs : Ω → ℝ := fun ω ↦ |Z ω|; have hW_ae_abs : Wabs =ᵐ[P] ⇑|Z| := (Lp.coeFn_abs Z).symm
  have hW_int : Integrable Wabs P := (integrable_abs_Lp_top Z).congr hW_ae_abs.symm
  obtain ⟨U, hU_meas, hU_mem, hU_integral, hU_es⟩ :=
    exists_quantile_weight_partition (continuous_abs.measurable.comp hZ_meas) hW_int hβ
  obtain ⟨V, hV_meas, ⟨M, hV_bdd⟩, hV_int_le, hVW_ge⟩ :=
    exists_bdd_spike Z (mul_nonneg hη_pos.le hβ.1.le) hε
  set s : Ω → ℝ := fun ω ↦ if 0 ≤ Z ω then 1 else -1
  have hs_abs : ∀ ω, |s ω| = 1 := fun ω ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : ∀ ω, s ω * Z ω = Wabs ω := fun ω ↦ by
    dsimp only [s, Wabs]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, not_le.mp, h]
  set Yfun : Ω → ℝ := fun ω ↦ s ω * (1 - U ω + V ω)
  have hYfun_int : Integrable Yfun P := Integrable.of_bound
    ((Measurable.ite (measurableSet_le measurable_const hZ_meas) measurable_const
      measurable_const).mul ((measurable_const.sub hU_meas).add hV_meas)).aestronglyMeasurable
    (1 + M) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
        abs_of_nonneg (by linarith [(hU_mem ω).2, (hV_bdd ω).1])]
      linarith [(hU_mem ω).1, (hV_bdd ω).2])
  set Y : Lp ℝ 1 P := hYfun_int.toL1 Yfun; refine ⟨Y, ?_, ?_⟩
  · have hU_int : Integrable U P := Integrable.of_bound hU_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hU_mem ω).1]; exact (hU_mem ω).2)
    have hV_int : Integrable V P := Integrable.of_bound hV_meas.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hV_bdd ω).1]; exact (hV_bdd ω).2)
    set W1 : Ω → ℝ := fun ω ↦ 1 - U ω + V ω
    have hW1_int : Integrable W1 P := ((integrable_const 1).sub hU_int).add hV_int
    have hae_absY : (⇑|Y| : Ω → ℝ) =ᵐ[P] W1 := by
      filter_upwards [Lp.coeFn_abs Y, hYfun_int.coeFn_toL1] with ω h1 h2
      rw [h1, h2]; dsimp only [Yfun, W1]
      rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (by linarith [(hU_mem ω).2, (hV_bdd ω).1])]
    rw [l1Expectile_apply, expectile_congr_ae (L1.integrable_coeFn |Y|) hα_oo hae_absY,
      expectile_le_iff_nonpos_expectileScore hW1_int hα_oo 1, expectileScore_apply]
    have hpos_int : Integrable (fun ω ↦ (W1 ω - 1)⁺) P := by
      simpa only [posPart_def, Pi.sub_def] using (hW1_int.sub (integrable_const 1)).pos_part
    have hneg_int : Integrable (fun ω ↦ (W1 ω - 1)⁻) P := by
      simpa only [negPart_def, Pi.sub_def] using (hW1_int.sub (integrable_const 1)).neg_part
    have hpos_le : ∫ ω, (W1 ω - 1)⁺ ∂P ≤ ∫ ω, V ω ∂P :=
      integral_mono hpos_int hV_int fun ω ↦ by
        rw [show W1 ω - 1 = V ω - U ω by simp only [W1]; ring, posPart_def]
        exact max_le (by linarith [(hU_mem ω).1]) (hV_bdd ω).1
    have hdiff : (∫ ω, (W1 ω - 1)⁺ ∂P) - ∫ ω, (W1 ω - 1)⁻ ∂P = (∫ ω, V ω ∂P) - ∫ ω, U ω ∂P := by
      rw [← integral_sub hpos_int hneg_int, ← integral_sub hV_int hU_int]
      congr 1; ext ω; rw [posPart_sub_negPart]; simp only [W1]; ring
    have hae : α * η = 1 - α := by simp only [η]; field_simp [hα_oo.1.ne']
    have hVa : α * ∫ ω, V ω ∂P ≤ (1 - α) * ∫ ω, U ω ∂P := by
      have h1 := mul_le_mul_of_nonneg_left (hU_integral.symm ▸ hV_int_le) hα_oo.1.le
      rwa [← mul_assoc, hae] at h1
    calc α * ∫ ω, (W1 ω - 1)⁺ ∂P - (1 - α) * ∫ ω, (W1 ω - 1)⁻ ∂P
        = (2 * α - 1) * ∫ ω, (W1 ω - 1)⁺ ∂P +
            (1 - α) * ((∫ ω, V ω ∂P) - ∫ ω, U ω ∂P) := by linear_combination (1 - α) * hdiff
      _ ≤ (2 * α - 1) * ∫ ω, V ω ∂P + (1 - α) * ((∫ ω, V ω ∂P) - ∫ ω, U ω ∂P) := by
            gcongr; linarith [hα.1]
      _ = α * ∫ ω, V ω ∂P - (1 - α) * ∫ ω, U ω ∂P := by ring
      _ ≤ 0 := by linarith [hVa]
  · change ∫ ω, (1 - U ω) * Wabs ω ∂P = (1 - β) * rvExpectedShortfall P β Wabs at hU_es
    have hae_YZ : (fun ω ↦ Y ω * Z ω) =ᵐ[P] fun ω ↦ (1 - U ω) * Wabs ω + V ω * Wabs ω :=
      hYfun_int.coeFn_toL1.mono fun ω hω ↦ by
        dsimp only; rw [show Y ω = Yfun ω from hω]; dsimp only [Yfun]
        calc s ω * (1 - U ω + V ω) * Z ω = (1 - U ω + V ω) * (s ω * Z ω) := by ring
          _ = (1 - U ω) * Wabs ω + V ω * Wabs ω := by rw [hs_mul, add_mul]
    have h1UW_int : Integrable (fun ω ↦ (1 - U ω) * Wabs ω) P :=
      integrable_bdd_mul_of_bounds (M := 1) (measurable_const.sub hU_meas)
        (fun ω ↦ ⟨sub_nonneg.mpr (hU_mem ω).2, by
          have := (hU_mem ω).1; change 1 - U ω ≤ 1; linarith⟩) hW_int
    rw [integral_congr_ae hae_YZ,
      integral_add h1UW_int (integrable_bdd_mul_of_bounds hV_meas hV_bdd hW_int), hU_es,
      rvExpectedShortfall_congr_ae hW_ae_abs]; dsimp only [dualNormObj, η]; linarith

/-- **Dual Expectile Norm Representation**: for `[IsProbabilityMeasure P]`,
$\alpha \in [1/2, 1)$, and $Z \in L^\infty(P)$,
`expectileDualNorm P α Z` equals the supremum over $\beta \in (0, 1)$ of
`(1 - β) * rvExpectedShortfall P β |Z| + β * ((1 - α) / α) * ‖Z‖`. -/
theorem expectileDualNorm_eq_sSup {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) :
    expectileDualNorm P α Z = sSup ((fun β ↦ (1 - β) * rvExpectedShortfall P β ⇑|Z| +
        β * ((1 - α) / α) * ‖Z‖) '' Ioo 0 1) := by
  change expectileDualNorm P α Z = sSup (dualNormObj P α Z '' Ioo 0 1)
  refine le_antisymm (expectileDualNorm_le_sSup hα Z)
    (csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_)
  rintro _ ⟨β, hβ, rfl⟩; exact le_expectileDualNorm_of_mem_Ioo hα Z hβ

/-- Definiteness of `expectileDualNorm P α` on `Lp ℝ ⊤ P` for $\alpha \in [1/2, 1)$. -/
theorem expectileDualNorm_eq_zero_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (1 / 2) 1) (Z : Lp ℝ ⊤ P) : expectileDualNorm P α Z = 0 ↔ Z = 0 := by
  refine ⟨fun h0 ↦ (Lp.norm_eq_zero_iff (by simp)).mp (le_antisymm ?_ (norm_nonneg Z)),
    fun h0 ↦ h0 ▸ expectileDualNorm_zero hα⟩
  have h12 : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hle : dualNormObj P α Z (1 / 2) ≤ 0 := h0 ▸ le_expectileDualNorm_of_mem_Ioo hα Z h12
  dsimp only [dualNormObj] at hle
  have h1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (rvExpectedShortfall_abs_nonneg Z h12)
  exact nonpos_of_mul_nonpos_right (by linarith : (1 / 2) * ((1 - α) / α) * ‖Z‖ ≤ 0)
    (mul_pos (by norm_num) (div_pos (sub_pos.mpr hα.2) (by linarith [hα.1])))

end DualNorm

/-! ### Positive and negative witnesses on Rademacher and `Fin 2` -/

section Witnesses

local instance instIsProbUniformOnFin2 :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
  isProbabilityMeasure_uniformOn Set.univ.toFinite Set.univ_nonempty

/-- Closed-form expectile on the symmetric Rademacher distribution: for $\alpha \in (0, 1)$,
`measureExpectile rademacherMeasure α = 2 * α - 1`. -/
theorem measureExpectile_rademacherMeasure {α : ℝ} (hα : α ∈ Ioo 0 1) :
    measureExpectile _root_.TauCeti.Probability.rademacherMeasure α = 2 * α - 1 := by
  rw [measureExpectile_def]
  refine expectile_eq_of_isExpectile
    (_root_.TauCeti.Probability.integrable_rademacherMeasure id) hα ?_
  rw [isExpectile_iff, _root_.TauCeti.Probability.integral_rademacherMeasure,
    _root_.TauCeti.Probability.integral_rademacherMeasure]
  simp only [id_eq, smul_eq_mul,
    posPart_eq_zero.mpr (by linarith [hα.1] : (-1 : ℝ) - (2 * α - 1) ≤ 0),
    posPart_eq_self.mpr (by linarith [hα.2] : (0 : ℝ) ≤ 1 - (2 * α - 1)),
    negPart_eq_neg.mpr (by linarith [hα.1] : (-1 : ℝ) - (2 * α - 1) ≤ 0),
    negPart_eq_zero.mpr (by linarith [hα.2] : (0 : ℝ) ≤ 1 - (2 * α - 1))]
  ring

/-- At $\alpha = 1/2$, the Rademacher expectile equals `0`. -/
theorem measureExpectile_half_rademacherMeasure :
    measureExpectile _root_.TauCeti.Probability.rademacherMeasure (1 / 2) = 0 := by
  rw [measureExpectile_rademacherMeasure ⟨by norm_num, by norm_num⟩]; norm_num

private noncomputable def toLpFin2 (p : ℝ≥0∞) (f : Fin 2 → ℝ) :
    Lp ℝ p (uniformOn (Set.univ : Set (Fin 2))) := MemLp.of_discrete.toLp f

private lemma coeFn_toLpFin2 (p : ℝ≥0∞) (f : Fin 2 → ℝ) :
    (⇑(toLpFin2 p f) : Fin 2 → ℝ) =ᵐ[uniformOn (Set.univ : Set (Fin 2))] f :=
  MemLp.of_discrete.coeFn_toLp

private lemma coeFn_abs_toLpFin2 (p : ℝ≥0∞) (f : Fin 2 → ℝ) :
    (⇑|toLpFin2 p f| : Fin 2 → ℝ) =ᵐ[uniformOn (Set.univ : Set (Fin 2))] fun i ↦ |f i| :=
  (Lp.coeFn_abs (toLpFin2 p f)).and (coeFn_toLpFin2 p f) |>.mono fun _ ⟨h1, h2⟩ ↦ by
    rw [h1]; dsimp only; rw [h2]

private lemma integral_uniformOn_fin2 (f : Fin 2 → ℝ) :
    ∫ i, f i ∂uniformOn (Set.univ : Set (Fin 2)) = (1 / 2 : ℝ) * (f 0 + f 1) := by
  rw [_root_.TauCeti.Probability.integral_uniformOn_univ, Fin.sum_univ_two,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]; ring

private lemma l1Expectile_fin2_rademacher {α : ℝ} (hα : α ∈ Ioo 0 1) {X : Fin 2 → ℝ}
    (h : (X 0 = 1 ∧ X 1 = -1) ∨ (X 0 = -1 ∧ X 1 = 1)) :
    l1Expectile (uniformOn (Set.univ : Set (Fin 2))) α (toLpFin2 1 X) = 2 * α - 1 := by
  have hmap : (uniformOn (Set.univ : Set (Fin 2))).map X =
      _root_.TauCeti.Probability.rademacherMeasure := by
    rw [_root_.TauCeti.Probability.rademacherMeasure_eq]; refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_of_finite X) hs, ← Finset.coe_univ,
      Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply,
      Finset.card_filter, Fin.sum_univ_two]
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      (by_cases hA : (1 : ℝ) ∈ s <;> by_cases hB : (-1 : ℝ) ∈ s <;>
        simp [h0, h1, hA, hB, ENNReal.inv_two_add_inv_two, ENNReal.div_self])
  rw [l1Expectile_apply,
    expectile_congr_ae (L1.integrable_coeFn (toLpFin2 1 X)) hα (coeFn_toLpFin2 1 X),
    expectile_eq_measureExpectile_map (by simp) hα,
    hmap, measureExpectile_rademacherMeasure hα]

/-- Positive witness: `l1Expectile (uniformOn Set.univ) (3 / 4)` is a coherent risk measure on
`Lp ℝ 1 (uniformOn (Set.univ : Set (Fin 2)))`. -/
theorem isCoherentRiskMeasure_l1Expectile_fin2 : let P : Measure (Fin 2) := uniformOn Set.univ
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1Expectile P (3 / 4)) :=
  isCoherentRiskMeasure_l1Expectile ⟨by norm_num, by norm_num⟩

/-- **Sharpness of $\alpha \ge 1/2$**: at level $\alpha = 1/4$ on `Fin 2`, `l1Expectile` fails
subadditivity on `![1, -1]` and `![-1, 1]`. -/
theorem l1Expectile_quarter_fin2_add_gt : let P : Measure (Fin 2) := uniformOn Set.univ
    let X : Lp ℝ 1 P := (MemLp.of_discrete (p := 1) (μ := P) (f := ![1, -1])).toLp ![1, -1]
    let Y : Lp ℝ 1 P := (MemLp.of_discrete (p := 1) (μ := P) (f := ![-1, 1])).toLp ![-1, 1]
    l1Expectile P (1 / 4) X + l1Expectile P (1 / 4) Y < l1Expectile P (1 / 4) (X + Y) := by
  have h14 : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsum : toLpFin2 1 ![1, -1] + toLpFin2 1 ![-1, 1] = 0 := Lp.ext (by
    filter_upwards [Lp.coeFn_add (toLpFin2 1 ![1, -1]) (toLpFin2 1 ![-1, 1]),
      coeFn_toLpFin2 1 ![1, -1], coeFn_toLpFin2 1 ![-1, 1],
      Lp.coeFn_zero ℝ 1 (uniformOn (Set.univ : Set (Fin 2)))] with j hj h1 h2 h0
    rw [hj, Pi.add_apply, h1, h2, h0, Pi.zero_apply]; fin_cases j <;> norm_num)
  dsimp only; rw [show (MemLp.of_discrete.toLp ![1, -1] : Lp ℝ 1 _) = toLpFin2 1 ![1, -1] from rfl,
    show (MemLp.of_discrete.toLp ![-1, 1] : Lp ℝ 1 _) = toLpFin2 1 ![-1, 1] from rfl,
    l1Expectile_fin2_rademacher h14 (Or.inl ⟨rfl, rfl⟩),
    l1Expectile_fin2_rademacher h14 (Or.inr ⟨rfl, rfl⟩), hsum, l1Expectile_apply,
    expectile_congr_ae (L1.integrable_coeFn (0 : Lp ℝ 1 (uniformOn (Set.univ : Set (Fin 2))))) h14
      (Lp.coeFn_zero ℝ 1 (uniformOn (Set.univ : Set (Fin 2)))),
    expectile_zero _ h14]; norm_num

/-- At $\alpha = 1/4$ on `Fin 2`, `l1Expectile` is not a coherent risk measure. -/
theorem not_isCoherentRiskMeasure_l1Expectile_quarter_fin2 :
    let P : Measure (Fin 2) := uniformOn Set.univ
    ¬ IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1Expectile P (1 / 4)) := fun h ↦
  not_le_of_gt l1Expectile_quarter_fin2_add_gt
    (h.map_add_le (toLpFin2 1 ![1, -1]) (toLpFin2 1 ![-1, 1]))

/-- At $\alpha = 1/4$ on `Fin 2`, `l1Expectile` is not a convex risk measure. -/
theorem not_isConvexRiskMeasure_l1Expectile_quarter_fin2 :
    let P : Measure (Fin 2) := uniformOn Set.univ
    ¬ IsConvexRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1Expectile P (1 / 4)) := fun h ↦
  not_le_of_gt l1Expectile_quarter_fin2_add_gt ((subadditive_iff_convexOn_of_posHom fun c hc f ↦ by
    rw [l1Expectile_apply, l1Expectile_apply,
      expectile_congr_ae (L1.integrable_coeFn (c • f)) ⟨by norm_num, by norm_num⟩
        (Lp.coeFn_smul c f),
      expectile_const_smul_of_nonneg (L1.integrable_coeFn f) ⟨by norm_num, by norm_num⟩ hc]).mpr
    h.convexOn (toLpFin2 1 ![1, -1]) (toLpFin2 1 ![-1, 1]))

/-- Exact dual norm evaluation on an asymmetric `Fin 2` random variable: for `Z = ![1, 0]` under
`uniformOn (Set.univ : Set (Fin 2))` and $\alpha = 3/4$, `expectileDualNorm P (3 / 4) Z = 2 / 3`. -/
theorem expectileDualNorm_fin2_indicator : let P : Measure (Fin 2) := uniformOn Set.univ
    let Z : Lp ℝ ⊤ P := (MemLp.of_discrete (p := ⊤) (μ := P) (f := ![1, 0])).toLp ![1, 0]
    expectileDualNorm P (3 / 4) Z = 2 / 3 := by
  set P : Measure (Fin 2) := uniformOn Set.univ; set Z : Lp ℝ ⊤ P := toLpFin2 ⊤ ![1, 0]
  change expectileDualNorm P (3 / 4) Z = 2 / 3
  have haeZ : (⇑Z : Fin 2 → ℝ) =ᵐ[P] ![1, 0] := coeFn_toLpFin2 ⊤ ![1, 0]
  have haeAbsZ : (⇑|Z| : Fin 2 → ℝ) =ᵐ[P] ![1, 0] := (coeFn_abs_toLpFin2 ⊤ ![1, 0]).trans
    (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num)
  have hZ_norm : ‖Z‖ = 1 := le_antisymm
    (by rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable Z)]
        refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
        filter_upwards [haeZ] with i hi; rw [hi, Real.norm_eq_abs]; fin_cases i <;> norm_num)
    (by by_contra hlt
        have h0 : P {0} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr fun h ↦ by
          rw [h.2, Matrix.cons_val_zero, abs_one] at h; linarith [not_le.mp hlt])
          (ae_iff.mp ((ae_abs_le_norm_Lp_top Z).and haeZ))
        rw [show P = uniformOn (Finset.univ : Finset (Fin 2)) by simp [P],
          Finset.uniformOn_coe_finset_apply_singleton] at h0; norm_num at h0)
  have h34 : (3 / 4 : ℝ) ∈ Ico (1 / 2) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm ?_ ?_
  · rw [expectileDualNorm_eq_sSup h34 Z]
    refine csSup_le ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_; rintro _ ⟨β, hβ, rfl⟩
    have hint10 : Integrable (![1, 0] : Fin 2 → ℝ) P := by simp [P]
    let _ := isProb_map_of_int hint10; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    have hES : ∀ t : ℝ, (1 - β) * rvExpectedShortfall P β ⇑|Z| ≤
        (1 - β) * t + (1 / 2 : ℝ) * (max (1 - t) 0 + max (0 - t) 0) := fun t ↦ by
      rw [rvExpectedShortfall_congr_ae haeAbsZ, rvExpectedShortfall_apply]
      have hm := mul_le_mul_of_nonneg_left
        (expectedShortfall_le_rockafellarUryasevObj (int_id_map_of_int hint10) hβ t) h1β.le
      rw [rockafellarUryasevObj_apply, integral_map (measurable_of_finite _).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)), integral_uniformOn_fin2] at hm
      simpa only [expectedShortfall_apply, ← mul_assoc, mul_inv_cancel₀ h1β.ne', one_mul,
        mul_add, Matrix.cons_val_zero, Matrix.cons_val_one] using hm
    have h0 : (1 - β) * rvExpectedShortfall P β ⇑|Z| ≤ 1 / 2 := (hES 0).trans_eq (by simp)
    have h1 : (1 - β) * rvExpectedShortfall P β ⇑|Z| ≤ 1 - β := (hES 1).trans_eq (by simp)
    dsimp only; rw [hZ_norm, mul_one, show (1 - (3 / 4 : ℝ)) / (3 / 4) = 1 / 3 by norm_num]
    rcases le_total β (1 / 2) with hle | hge <;> linarith
  · set Y := toLpFin2 1 (![4 / 3, 0] : Fin 2 → ℝ)
    have hae_YZ : (fun i ↦ Y i * Z i) =ᵐ[P]
        fun i ↦ (![4 / 3, 0] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) i :=
      (coeFn_toLpFin2 1 ![4 / 3, 0]).and haeZ |>.mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]
    rw [expectileDualNorm_def, show (2 / 3 : ℝ) = ∫ i, Y i * Z i ∂P by
      rw [integral_congr_ae hae_YZ, integral_uniformOn_fin2]; norm_num]
    refine le_csSup (bddAbove_expectileDualNormSet h34 Z) ⟨Y, ?_, rfl⟩
    have hint43 : Integrable (![4 / 3, 0] : Fin 2 → ℝ) P := by simp [P]
    have hae_absY : (⇑|Y| : Fin 2 → ℝ) =ᵐ[P] ![4 / 3, 0] := (coeFn_abs_toLpFin2 1 ![4 / 3, 0]).trans
      (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num)
    rw [l1Expectile_apply,
      expectile_congr_ae (L1.integrable_coeFn |Y|) ⟨by norm_num, by norm_num⟩ hae_absY,
      expectile_le_iff_nonpos_expectileScore hint43 ⟨by norm_num, by norm_num⟩ 1,
      expectileScore_apply, integral_uniformOn_fin2, integral_uniformOn_fin2]
    norm_num [posPart_def, negPart_def]

end Witnesses

end PaperLib.ProbabilityTheory
